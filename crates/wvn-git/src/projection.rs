//! Only the landed graph reachable from branch tips in one authenticated cut.
use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, bail, ensure};
use wvn_cas::MemberKind;
use wvn_core::{Digest, HashAlg, cbor_decode, simple_casefold_u17};
use wvn_kernel::{
    JournalReplayState, MemberStore, PackCut, ReplayRevision,
    content::{FlatEntry, resolve_flat_file_bytes, resolve_member_checked},
};

use crate::git::{Git, tree_entry};

struct Trees<'a> {
    git: &'a Git,
    repo: &'a str,
    alg: HashAlg,
    members: &'a dyn MemberStore,
    redacted: Option<&'a BTreeSet<Vec<u8>>>,
    ordinal: u64,
    cut: PackCut<'a>,
    trees: BTreeMap<Digest, String>,
    files: BTreeMap<Digest, String>,
}

impl Trees<'_> {
    fn leaf(&mut self, entry: &FlatEntry) -> Result<(&'static str, String)> {
        Ok(match entry {
            FlatEntry::File(file) => {
                let mode = if file.executable { "100755" } else { "100644" };
                if let Some(oid) = self.files.get(&file.blob_id) {
                    return Ok((mode, oid.clone()));
                }
                ensure!(
                    file.size_bytes <= 50 * 1024 * 1024,
                    "blob requires LFS or an explicit skip policy"
                );
                let bytes = resolve_flat_file_bytes(
                    self.members,
                    self.redacted,
                    self.repo,
                    self.alg,
                    Some(entry),
                    self.ordinal,
                    &self.cut,
                    false,
                    false,
                    true,
                )?
                .context("missing file at the selected cut")?;
                ensure!(bytes.len() as u64 == file.size_bytes, "file length changed");
                let oid = self.git.blob(&bytes)?;
                self.files.insert(file.blob_id.clone(), oid.clone());
                (mode, oid)
            }
            FlatEntry::Symlink(target) => ("120000", self.git.blob(target)?),
            FlatEntry::Submodule(tag, raw) => ("160000", self.git.format.gitlink(*tag, raw)?),
            FlatEntry::Conflict(_) => bail!("unresolved conflict in landed tree"),
        })
    }

    // Walk the verified directory entries as well as the replayed leaf index.
    // The index alone cannot distinguish an empty subdirectory from no directory.
    fn tree(&mut self, revision: &ReplayRevision, id: &Digest, prefix: &str) -> Result<String> {
        if let Some(oid) = self.trees.get(id) {
            return Ok(oid.clone());
        }
        let raw = resolve_member_checked(
            self.members,
            self.redacted,
            self.repo,
            self.alg,
            id,
            MemberKind::Tree,
            self.ordinal,
            &self.cut,
            false,
            false,
        )?
        .context("missing tree at the selected cut")?;
        let tree = cbor_decode(&raw)?;
        let [_, _, _, entries] = tree.as_array()? else {
            bail!("invalid tree")
        };
        let mut input = Vec::new();
        for entry in entries.as_array()? {
            let [name, value] = entry.as_array()? else {
                bail!("invalid tree entry")
            };
            let name = name.as_text()?;
            let path = format!("{prefix}{name}");
            let [tag, body] = value.as_array()? else {
                bail!("invalid tree value")
            };
            let (mode, oid) = if tag.as_u64()? == 2 {
                let [child, _, _] = body.as_array()? else {
                    bail!("invalid directory")
                };
                let child = Digest::from_cbor(child)?;
                ("040000", self.tree(revision, &child, &format!("{path}/"))?)
            } else {
                let leaf = revision
                    .flat_files
                    .get(&path)
                    .context("missing verified leaf")?;
                self.leaf(leaf)
                    .with_context(|| format!("project {path:?}"))?
            };
            tree_entry(&mut input, name, mode, &oid)?;
        }
        let oid = self.git.tree(&input)?;
        self.trees.insert(id.clone(), oid.clone());
        Ok(oid)
    }
}

// Native parent_revisions can include superseded versions of the same
// Change. Those are private until landed. Keep the landed base first.
fn parents<'a>(
    base: Option<&'a Digest>,
    prior: &'a [Digest],
    landed: &BTreeSet<Digest>,
) -> Result<Vec<&'a Digest>> {
    let mut ids = Vec::new();
    if let Some(base) = base {
        ensure!(landed.contains(base), "unlanded branch base");
        ids.push(base);
    }
    for parent in prior {
        if landed.contains(parent) && !ids.contains(&parent) {
            ids.push(parent);
        }
    }
    ensure!(
        ids.len() <= 64,
        "NON_CANONICAL_GIT_COMMIT: too many parents"
    );
    Ok(ids)
}

pub fn project(
    git: &Git,
    state: &JournalReplayState,
    members: &dyn MemberStore,
    repo: &str,
) -> Result<usize> {
    let alg = *state
        .repo_hash_algs
        .get(repo)
        .context("unknown repository")?;
    let tips: BTreeMap<_, _> = state
        .branch_tips
        .iter()
        .filter(|((scope, _), _)| scope == repo)
        .map(|((_, name), id)| (name, id))
        .collect();
    let first = *tips
        .keys()
        .next()
        .context("repository has no landed branches")?;
    let primary = state
        .repo_primary_branch
        .get(repo)
        .filter(|b| tips.contains_key(b))
        .unwrap_or(first);
    let landed = state
        .all_landed_in_repo
        .get(repo)
        .context("missing landed revisions")?;
    let mut todo: Vec<_> = tips.values().copied().collect();
    let mut seen = BTreeSet::new();
    let mut history = Vec::new();
    while let Some(id) = todo.pop() {
        if !seen.insert(id) {
            continue;
        }
        ensure!(landed.contains(id), "unlanded branch tip");
        let revision = state
            .revisions
            .get(&(repo.to_owned(), id.clone()))
            .context("missing landed revision")?;
        ensure!(!revision.has_conflicts, "landed revision has conflicts");
        let parent_ids = parents(
            revision.base_revision.as_ref(),
            &revision.parent_revisions,
            landed,
        )?;
        todo.extend(parent_ids.iter().copied());
        history.push((revision, parent_ids));
    }
    // Replay requires all parents to exist strictly before publication.
    history.sort_by_key(|(r, _)| r.published_ordinal);
    let mut trees = Trees {
        git,
        repo,
        alg,
        members,
        ordinal: state.journal_len(),
        cut: PackCut::from_active_map(state.active_packs.get(repo)),
        redacted: state.live_redacted_by_repo.get(repo),
        trees: BTreeMap::new(),
        files: BTreeMap::new(),
    };
    let mut commits = BTreeMap::new();
    for (revision, ids) in history {
        let parents = ids
            .into_iter()
            .map(|id| commits.get(id).cloned().context("missing earlier parent"))
            .collect::<Result<Vec<String>>>()?;
        let tree = trees.tree(revision, &revision.tree_id, "")?;
        let oid = git.commit(
            &tree,
            &parents,
            &revision.revision_id,
            revision.created_at_ms,
        )?;
        commits.insert(revision.revision_id.clone(), oid);
    }
    let mut names = BTreeSet::new();
    for (name, id) in tips {
        ensure!(
            names.insert(simple_casefold_u17(name)),
            "case-folded branch name collision"
        );
        git.branch(
            name,
            commits.get(id).context("missing branch commit")?,
            name == primary,
        )?;
    }
    Ok(commits.len())
}

#[cfg(test)]
mod tests {
    use super::*;
    use wvn_core::digest_bytes;

    #[test]
    fn only_landed_parents_survive_in_base_first_order() -> Result<()> {
        let ids: Vec<_> = (0..65)
            .map(|i| digest_bytes(HashAlg::Blake3_256, &[i]))
            .collect();
        let mut landed = BTreeSet::from([ids[0].clone(), ids[2].clone(), ids[3].clone()]);
        let prior = [
            ids[3].clone(),
            ids[1].clone(),
            ids[0].clone(),
            ids[2].clone(),
        ];
        assert_eq!(
            parents(Some(&ids[0]), &prior, &landed)?,
            [&ids[0], &ids[3], &ids[2]]
        );
        assert!(parents(Some(&ids[1]), &prior, &landed).is_err());
        landed.extend(ids.iter().cloned());
        assert_eq!(parents(None, &ids[..64], &landed)?.len(), 64);
        assert!(parents(Some(&ids[0]), &ids[1..], &landed).is_err());
        Ok(())
    }
}
