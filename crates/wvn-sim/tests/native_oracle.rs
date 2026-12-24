//! Compare Rust with the v0.34 Python cases and the compiled Lean oracle in one session.
//! Run from the workspace root with the toolchain described in `formal/README.md`.
//!
//! ```sh
//! oracle=$(mktemp -d)/wvn-spec-oracle
//! python3 -B formal/check.py --build-oracle "$oracle"
//! WVN_SPEC_ORACLE="$oracle" WVN_REQUIRE_PQC=1 cargo test --locked --release -p wvn-sim -- --include-ignored
//! ```

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

use wvn_cas::{ChunkManifest, MemberKind, PackKind, parse_pack_frame_envelope};
use wvn_core::{
    BoundedSqlInt, CborValue as V, Digest, FixedUlid, HashAlg, PositiveSqlInt, Signature,
    VerifyingKey, cbor_decode, clean_auto_restack_3way, clean_auto_restack_3way_budgeted,
    extract_markdown_code_fences, is_prose_guard_path,
};
use wvn_kernel::{
    CoLandGroupSpec, ReadFreshness, ReadLeaseState, coland_group_commit_preimage,
    coland_member_tag_preimage,
};
use wvn_sim::{OracleClient, OracleReply};

fn coland_preimages_from_enqueue(raw_entry: &[u8], raw_tags: &[V]) -> Option<V> {
    let entry = cbor_decode(raw_entry).ok()?;
    let [V::Text(repo), V::Uint(16), V::Array(body)] = entry.as_array().ok()? else {
        return None;
    };
    let [V::Array(op), ..] = body.as_slice() else {
        return None;
    };
    let [V::Uint(0), V::Array(fields)] = op.as_slice() else {
        return None;
    };
    let [
        _qadm,
        V::Text(branch),
        V::Text(change),
        expected_rev,
        _dep,
        V::Array(grp),
    ] = fields.as_slice()
    else {
        return None;
    };
    let rev = Digest::from_cbor(expected_rev).ok()?;
    let [
        V::Text(gid_str),
        V::Bytes(nonce_bytes),
        V::Uint(count),
        commit_val,
    ] = grp.as_slice()
    else {
        return None;
    };
    let group_id = FixedUlid::parse(gid_str).ok()?;
    let member_nonce: [u8; 32] = nonce_bytes.as_slice().try_into().ok()?;
    let expected_repos = u8::try_from(*count).ok()?;
    let group_commit = Digest::from_cbor(commit_val).ok()?;
    let spec = CoLandGroupSpec {
        group_id,
        member_nonce,
        expected_repos,
        group_commit,
    };
    spec.validate().ok()?;
    if spec.group_commit.alg() != rev.alg() {
        return None;
    }

    let mut tags = Vec::with_capacity(raw_tags.len());
    for raw_tag in raw_tags {
        tags.push(Digest::from_cbor(raw_tag).ok()?);
    }
    let member_pre = coland_member_tag_preimage(&spec.member_nonce, repo, branch, change).ok()?;
    let group_pre = coland_group_commit_preimage(&spec.group_id, &tags).ok()?;
    Some(V::Array(vec![V::Bytes(member_pre), V::Bytes(group_pre)]))
}

fn rust_decision(op: u64, fields: &[V]) -> V {
    match (op, fields) {
        (203, [V::Uint(0), V::Bytes(raw)]) => V::Bool(cbor_decode(raw).is_ok()),
        (203, [V::Uint(1), V::Bytes(raw)]) => {
            V::Bool(cbor_decode(raw).and_then(|v| Digest::from_cbor(&v)).is_ok())
        }
        (203, [V::Uint(2), V::Bytes(raw)]) => V::Bool(
            cbor_decode(raw)
                .and_then(|v| VerifyingKey::from_cbor(&v))
                .is_ok(),
        ),
        (203, [V::Uint(3), V::Bytes(raw)]) => V::Bool(
            cbor_decode(raw)
                .and_then(|v| Signature::from_cbor(&v))
                .is_ok(),
        ),
        (
            207,
            [
                V::Uint(start),
                V::Uint(cursor),
                V::Uint(epoch),
                V::Bool(halted),
                V::Uint(now),
                V::Uint(floor),
                V::Uint(tip),
                V::Uint(active),
            ],
        ) => {
            let mut lease = ReadLeaseState::new(
                BoundedSqlInt::new(*cursor).unwrap(),
                PositiveSqlInt::new(*epoch).unwrap(),
                *start,
                BoundedSqlInt::ZERO,
                None,
            );
            if *halted {
                lease.halt_fenced();
            }
            let read = ReadFreshness::Ordinary {
                min_seen_ordinal: floor.checked_sub(1),
            };
            let eligible = lease.validate_post_refresh_read(read, *now).is_ok();
            let current = eligible
                && lease
                    .record_head_not_found_at(
                        BoundedSqlInt::new(*tip).unwrap(),
                        PositiveSqlInt::new(*active).unwrap(),
                        *start,
                    )
                    .is_ok();
            V::Array(vec![V::Bool(eligible), V::Bool(current)])
        }
        (
            211,
            [
                V::Uint(cat),
                V::Uint(alg),
                V::Uint(kind),
                V::Uint(plain),
                V::Bytes(input),
            ],
        ) => {
            let parsed = (|| {
                let pack_kind = PackKind::from_u8(u8::try_from(*cat).ok()?).ok()?;
                let hash_alg = HashAlg::from_u8(u8::try_from(*alg).ok()?).ok()?;
                let member_kind = MemberKind::from_u8(u8::try_from(*kind).ok()?).ok()?;
                let ulen = u32::try_from(*plain).ok()?;
                let env = parse_pack_frame_envelope(pack_kind, hash_alg, member_kind, ulen, input)
                    .ok()?;
                Some(V::Array(vec![
                    V::Uint(u64::from(env.flags)),
                    V::Uint(env.dict_id.map_or(0, |d| d.len() as u64)),
                    V::Uint(env.data.len() as u64),
                ]))
            })();
            parsed.unwrap_or(V::Null)
        }
        (213, [V::Bytes(raw)]) => V::Bool(ChunkManifest::from_cbor_bytes(raw).is_ok()),
        (215, [V::Bytes(key), V::Bytes(sig)]) => {
            let matched = (|| {
                let vk = VerifyingKey::from_cbor(&cbor_decode(key).ok()?).ok()?;
                let sg = Signature::from_cbor(&cbor_decode(sig).ok()?).ok()?;
                Some(vk.alg() == sg.alg())
            })()
            .unwrap_or(false);
            V::Bool(matched)
        }
        (353, [V::Bytes(raw)]) => V::Array(
            extract_markdown_code_fences(raw)
                .into_iter()
                .map(V::Bytes)
                .collect(),
        ),
        (
            353,
            [
                V::Bytes(name),
                V::Bool(driver),
                V::Bytes(left),
                V::Bytes(right),
            ],
        ) => {
            let path = std::str::from_utf8(name).unwrap();
            let mut drivers = BTreeSet::new();
            if *driver {
                drivers.insert(path.to_owned());
            }
            V::Bool(
                is_prose_guard_path(path, false, &drivers)
                    && extract_markdown_code_fences(left) == extract_markdown_code_fences(right),
            )
        }
        (354, [V::Bytes(base), V::Bytes(left), V::Bytes(right)]) => {
            clean_auto_restack_3way(base, left, right).map_or(V::Null, V::Bytes)
        }
        (
            374,
            [
                V::Bytes(base),
                V::Bytes(left),
                V::Bytes(right),
                V::Uint(limit),
            ],
        ) => {
            let limit = usize::try_from(*limit).unwrap();
            clean_auto_restack_3way_budgeted(base, left, right, Some(limit)).map_or(
                V::Null,
                |(result, remaining)| {
                    V::Array(vec![V::Uint(remaining.unwrap() as u64), V::Bytes(result)])
                },
            )
        }
        (391, [V::Bytes(raw_entry), V::Array(raw_tags)]) => {
            coland_preimages_from_enqueue(raw_entry, raw_tags).unwrap_or(V::Null)
        }
        _ => panic!("unexpected case for oracle operation {op}"),
    }
}

#[test]
#[ignore = "requires Python and WVN_SPEC_ORACLE pointing at the built Lean executable"]
fn rust_matches_native_oracle() {
    let binary = std::env::var_os("WVN_SPEC_ORACLE").expect("set WVN_SPEC_ORACLE");
    let output = Command::new("python3")
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
        .args(["-B", "-c", include_str!("oracle_cases.py")])
        .output()
        .expect("run the v0.34 case generator");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let rows = cbor_decode(&output.stdout).unwrap();
    let mut decisions = Vec::with_capacity(rows.as_array().unwrap().len());
    let mut counts = BTreeMap::new();
    for (i, row) in rows.as_array().unwrap().iter().enumerate() {
        let [V::Uint(op), V::Array(args), expected] = row.as_array().unwrap() else {
            panic!("bad oracle case {i}");
        };
        let rust = rust_decision(*op, args);
        assert_eq!(&rust, expected, "Python disagreement at case {i}, op {op}");
        decisions.push((*op, args, rust));
        *counts.entry(*op).or_insert(0) += 1;
    }
    let mut oracle = OracleClient::spawn(Path::new(&binary)).unwrap();
    for (i, (op, args, rust)) in decisions.into_iter().enumerate() {
        let reply = oracle.call(op, args).unwrap();
        assert_eq!(
            reply,
            OracleReply::Decision(rust),
            "Lean disagreement at case {i}, op {op}"
        );
    }
    // Detect a missing or silently reduced input family.
    assert_eq!(
        counts,
        BTreeMap::from([
            (203, 47),
            (207, 336),
            (211, 144),
            (213, 8),
            (215, 4),
            (353, 847),
            (354, 3651),
            (374, 5006),
            (391, 328),
        ])
    );
}
