//! `PS-WIRE-JF-01` `SignedJournalFrame`, `FrameHeader`, `ScopeTag`/`BodyDigest` Merkle trees,
//! single-repository filtered bundle verification, and `PS-CORE-03` anti-poisoning clock bounds.

use std::collections::BTreeMap;

use wvn_cas::cbor_uint_hdr_len;
use wvn_core::bounds::{
    BoundedSqlInt, MAX_AUTONOMOUS_CLOCK_STEP_MS, MAX_CONSECUTIVE_CLOCK_JUMP_MS,
    MAX_JOURNAL_CLOCK_MS, MAX_JOURNAL_FRAME_BYTES, MAX_JOURNAL_ORDINAL, MAX_LOG_FRAME_ENTRIES,
    MAX_SINGLE_FRAME_CLOCK_JUMP_MS, PositiveSqlInt, WRITER_READ_LEASE_MS,
};
use wvn_core::cbor::{CborValue, decode as cbor_decode, encode as cbor_encode, encode_nested};
use wvn_core::crypto::{
    Digest, HashAlg, PqcVerifier, Signature, VerifyingKey, domain_digest, domain_digest_parts,
    domains,
};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{SegmentId, validate_segment_id};

/// Maximum valid Ring 0 `LogEntry` tag (`0..=21`; unknown tags `>= 22` fail closed).
pub const MAX_LOG_ENTRY_TAG: u8 = 21;

/// Maximum encoded byte length of `FrameHeader` CBOR (`PS-WIRE-JF-01`).
pub const MAX_FRAME_HEADER_BYTES: usize = 4_096;

/// Canonical `FrameHeader = [1, ordinal, prev_frame_digest, writer_epoch, writer_node_id, journal_clock_ms, entry_count, entries_root]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FrameHeader {
    pub ordinal: BoundedSqlInt,
    pub prev_frame_digest: Option<Digest>,
    pub writer_epoch: PositiveSqlInt,
    pub writer_node_id: SegmentId,
    pub journal_clock_ms: BoundedSqlInt,
    pub entry_count: u16,
    pub entries_root: Digest,
}

impl FrameHeader {
    /// Validate structural `PS-WIRE-JF-01` & `PS-CORE-03` invariants.
    pub fn validate(&self) -> Result<()> {
        if self.ordinal.get() > MAX_JOURNAL_ORDINAL {
            return Err(CoreError::LogCapacityExhausted(
                "frame ordinal exceeds MAX_JOURNAL_ORDINAL (M - 3)",
            ));
        }
        if self.journal_clock_ms.get() > MAX_JOURNAL_CLOCK_MS {
            return Err(CoreError::LogCapacityExhausted(
                "frame journal_clock_ms exceeds MAX_JOURNAL_CLOCK_MS",
            ));
        }
        if self.ordinal.get() == 0 && self.prev_frame_digest.is_some() {
            return Err(CoreError::InvalidFrame(
                "ordinal 0 must have null prev_frame_digest".into(),
            ));
        }
        if self.ordinal.get() > 0 && self.prev_frame_digest.is_none() {
            return Err(CoreError::InvalidFrame(
                "ordinal > 0 must carry non-null prev_frame_digest".into(),
            ));
        }
        if !(1..=MAX_LOG_FRAME_ENTRIES as u16).contains(&self.entry_count) {
            return Err(CoreError::InvalidFrame(format!(
                "entry_count {} outside 1..={MAX_LOG_FRAME_ENTRIES}",
                self.entry_count
            )));
        }
        Ok(())
    }

    #[must_use]
    pub const fn frame_alg(&self) -> HashAlg {
        self.entries_root.alg()
    }

    #[must_use]
    pub fn to_cbor(&self) -> CborValue {
        CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Uint(self.ordinal.get()),
            match &self.prev_frame_digest {
                Some(d) => d.to_cbor(),
                None => CborValue::Null,
            },
            CborValue::Uint(self.writer_epoch.get()),
            CborValue::Text(self.writer_node_id.as_str().to_owned()),
            CborValue::Uint(self.journal_clock_ms.get()),
            CborValue::Uint(u64::from(self.entry_count)),
            self.entries_root.to_cbor(),
        ])
    }

    pub fn from_cbor(v: &CborValue) -> Result<Self> {
        let arr = v.as_array()?;
        if arr.len() != 8 {
            return Err(CoreError::InvalidFrame(format!(
                "FrameHeader expects 8 elements, got {}",
                arr.len()
            )));
        }
        if arr[0].as_u64()? != 1 {
            return Err(CoreError::InvalidFrame(
                "unsupported FrameHeader version".into(),
            ));
        }
        let ordinal = BoundedSqlInt::new(arr[1].as_u64()?)?;
        let prev_frame_digest = if arr[2].is_null() {
            None
        } else {
            Some(Digest::from_cbor(&arr[2])?)
        };
        let writer_epoch = PositiveSqlInt::new(arr[3].as_u64()?)?;
        let writer_node_id = SegmentId::parse(arr[4].as_text()?)?;
        let journal_clock_ms = BoundedSqlInt::new(arr[5].as_u64()?)?;
        let entry_count = u16::try_from(arr[6].as_u64()?)
            .map_err(|_| CoreError::InvalidFrame("entry_count overflows u16".into()))?;
        let entries_root = Digest::from_cbor(&arr[7])?;
        let hdr = Self {
            ordinal,
            prev_frame_digest,
            writer_epoch,
            writer_node_id,
            journal_clock_ms,
            entry_count,
            entries_root,
        };
        hdr.validate()?;
        Ok(hdr)
    }

    pub fn encode_canonical(&self) -> Result<Vec<u8>> {
        self.validate()?;
        let bytes = cbor_encode(&self.to_cbor())?;
        if bytes.is_empty() || bytes.len() > MAX_FRAME_HEADER_BYTES {
            return Err(CoreError::InvalidFrame(format!(
                "FrameHeader CBOR length {} outside 1..={MAX_FRAME_HEADER_BYTES}",
                bytes.len()
            )));
        }
        Ok(bytes)
    }

    pub fn decode_canonical(raw: &[u8]) -> Result<Self> {
        if raw.is_empty() || raw.len() > MAX_FRAME_HEADER_BYTES {
            return Err(CoreError::InvalidFrame(format!(
                "FrameHeader CBOR length {} outside 1..={MAX_FRAME_HEADER_BYTES}",
                raw.len()
            )));
        }
        let val = cbor_decode(raw)?;
        Self::from_cbor(&val)
    }

    /// Compute `FrameDigest = Digest(frame_alg, "wvn-jframe-v1\0" || header_cbor)`.
    pub fn frame_digest(&self) -> Result<Digest> {
        let header_cbor = self.encode_canonical()?;
        Ok(frame_digest_from_header_bytes(
            self.frame_alg(),
            &header_cbor,
        ))
    }
}

/// Compute `FrameDigest` directly from canonical `header_cbor` bytes.
#[must_use]
pub fn frame_digest_from_header_bytes(alg: HashAlg, header_cbor: &[u8]) -> Digest {
    domain_digest(alg, domains::JFRAME, header_cbor)
}

/// Construct the `"wvn-jframe-sig-v1\0" || header_cbor` writer signature preimage.
#[must_use]
pub fn frame_signature_preimage(header_cbor: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(domains::JFRAME_SIG.len() + header_cbor.len());
    out.extend_from_slice(domains::JFRAME_SIG);
    out.extend_from_slice(header_cbor);
    out
}

/// Compute `ScopeTag_i` for a global (`scope_repo == null`) log entry (`PS-WIRE-JF-01`).
#[must_use]
pub fn scope_tag_global(alg: HashAlg, ordinal: u64, slot_idx: u16) -> Digest {
    domain_digest_parts(
        alg,
        domains::JSCOPE_GLOBAL,
        &[&ordinal.to_be_bytes(), &slot_idx.to_be_bytes()],
    )
}

/// Compute keyed-PRF `ScopeTag_i` for a repository-scoped log entry (`PS-WIRE-JF-01`).
pub fn scope_tag_repo(
    alg: HashAlg,
    repo_scope_seed: &[u8; 32],
    ordinal: u64,
    slot_idx: u16,
    repo_id: &str,
) -> Result<Digest> {
    validate_segment_id(repo_id)?;
    let repo_cbor = cbor_encode(&CborValue::Text(repo_id.to_owned()))?;
    Ok(domain_digest_parts(
        alg,
        domains::JSCOPE_REPO,
        &[
            repo_scope_seed,
            &ordinal.to_be_bytes(),
            &slot_idx.to_be_bytes(),
            &repo_cbor,
        ],
    ))
}

/// Compute salted `BodyDigest_i` for an entry (`PS-WIRE-JF-01`).
#[must_use]
pub fn body_digest(
    alg: HashAlg,
    repo_scope_seed: Option<&[u8; 32]>,
    ordinal: u64,
    slot_idx: u16,
    entry_cbor: &[u8],
) -> Digest {
    let ord_b = ordinal.to_be_bytes();
    let idx_b = slot_idx.to_be_bytes();
    match repo_scope_seed {
        None => domain_digest_parts(alg, domains::JBODY, &[&ord_b, &idx_b, entry_cbor]),
        Some(seed) => domain_digest_parts(alg, domains::JBODY, &[seed, &ord_b, &idx_b, entry_cbor]),
    }
}

/// Compute `EntryLeaf_i = Digest(alg, "wvn-jentry-v1\0" || u16_be(i) || encode([ScopeTag_i, BodyDigest_i]))`.
pub fn entry_leaf(
    alg: HashAlg,
    slot_idx: u16,
    scope_tag: &Digest,
    body_digest: &Digest,
) -> Result<Digest> {
    let pair = cbor_encode(&CborValue::Array(vec![
        scope_tag.to_cbor(),
        body_digest.to_cbor(),
    ]))?;
    Ok(domain_digest_parts(
        alg,
        domains::JENTRY,
        &[&slot_idx.to_be_bytes(), &pair],
    ))
}

/// Compute binary Merkle `entries_root` over `1..=64` `EntryLeaf`s (odd trailing node promoted).
pub fn compute_entries_root(alg: HashAlg, leaves: &[Digest]) -> Result<Digest> {
    if leaves.is_empty() || leaves.len() > MAX_LOG_FRAME_ENTRIES {
        return Err(CoreError::InvalidFrame(format!(
            "entries_root requires 1..={MAX_LOG_FRAME_ENTRIES} leaves, got {}",
            leaves.len()
        )));
    }
    let mut level: Vec<Digest> = leaves.to_vec();
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len().div_ceil(2));
        let mut i = 0;
        while i < level.len() {
            if i + 1 < level.len() {
                let pair = cbor_encode(&CborValue::Array(vec![
                    level[i].to_cbor(),
                    level[i + 1].to_cbor(),
                ]))?;
                next.push(domain_digest(alg, domains::JMERKLE, &pair));
            } else {
                next.push(level[i].clone());
            }
            i += 2;
        }
        level = next;
    }
    Ok(level.remove(0))
}

/// Extract `(scope_repo, tag, body)` from a canonical `LogEntry = [scope_repo: ?SegmentId, tag: u8(0..21), body]`.
pub fn parse_log_entry_envelope(entry: &CborValue) -> Result<(Option<&str>, u8, &CborValue)> {
    let arr = entry.as_array()?;
    if arr.len() != 3 {
        return Err(CoreError::InvalidFrame(format!(
            "LogEntry must be 3-element array, got {}",
            arr.len()
        )));
    }
    let scope_repo = if arr[0].is_null() {
        None
    } else {
        let r = arr[0].as_text()?;
        validate_segment_id(r)?;
        Some(r)
    };
    let tag_u = arr[1].as_u64()?;
    let tag = u8::try_from(tag_u)
        .map_err(|_| CoreError::InvalidFrame(format!("LogEntry tag {tag_u} overflows u8")))?;
    if tag > MAX_LOG_ENTRY_TAG {
        return Err(CoreError::InvalidFrame(format!(
            "unknown LogEntry tag {tag} > {MAX_LOG_ENTRY_TAG} (fail-closed)"
        )));
    }
    Ok((scope_repo, tag, &arr[2]))
}

/// Returns `true` iff a `LogEntry` requires a singleton frame (`entry_count == 1`).
pub fn is_singleton_entry(tag: u8, body: &CborValue) -> Result<bool> {
    match tag {
        0 | 1 | 20 => Ok(true),
        9 => {
            let fields = body.as_array()?;
            if fields.len() != 6 {
                return Err(CoreError::InvalidFrame(
                    "PublishCheckpoint (tag 9) body must have 6 fields".into(),
                ));
            }
            let votes = fields[5].as_array()?;
            Ok(!votes.is_empty())
        }
        _ => Ok(false),
    }
}

/// PS-WIRE-JF-01. In the full projection every entry has a two-byte
/// [0, entry] wrapper, so it also bounds the bare frame. The all-foreign
/// projection replaces all scoped entries with stubs. A repository filter
/// then replaces only that repository's stubs with its disclosed entries.
#[derive(Debug)]
pub struct ProjectionBudget {
    full: usize,
    other: usize,
    stub: usize,
    // Sum of disclosed and withheld widths for each scope.
    by_repo: BTreeMap<String, (usize, usize)>,
}

impl ProjectionBudget {
    /// Plan a batch without constructing the payload. The fixed prefix includes
    /// the frame and entries array headers. Entry widths exclude the slot wrapper.
    pub fn from_widths(
        fixed: usize,
        alg: HashAlg,
        slots: &[(Option<&str>, usize)],
    ) -> Result<Self> {
        if slots.len() > wvn_core::bounds::MAX_LOG_FRAME_ENTRIES {
            return Err(CoreError::InvalidFrame("too many projection slots".into()));
        }
        let mut budget = Self::new(fixed, alg);
        for &(repo, width) in slots {
            budget.accumulate(repo, width)?;
        }
        Ok(budget)
    }

    #[must_use]
    pub fn full_size(&self) -> usize {
        self.full
    }

    #[must_use]
    pub fn other_size(&self) -> usize {
        self.other
    }

    pub fn filtered_size(&self, repo: &str) -> Result<usize> {
        let (open, hidden) = self.by_repo.get(repo).copied().unwrap_or_default();
        (self.other - hidden)
            .checked_add(open)
            .ok_or_else(Self::overflow)
    }

    fn overflow() -> CoreError {
        CoreError::InvalidFrame("projection width overflow".into())
    }

    fn new(fixed: usize, alg: HashAlg) -> Self {
        Self {
            full: fixed,
            other: fixed,
            // [1, [[alg, bstr], [alg, bstr]]] for 32, 48 or 64 byte digests.
            stub: 11 + 2 * alg.width(),
            by_repo: BTreeMap::new(),
        }
    }

    fn for_frame(header: &FrameHeader, raw: &[u8], key: &Digest, sig: &Signature) -> Result<Self> {
        let fixed = 1
            + cbor_uint_hdr_len(raw.len())
            + raw.len()
            + cbor_encode(&key.to_cbor())?.len()
            + cbor_encode(&sig.to_cbor())?.len()
            + cbor_uint_hdr_len(usize::from(header.entry_count));
        Ok(Self::new(fixed, header.frame_alg()))
    }

    fn accumulate(&mut self, repo: Option<&str>, width: usize) -> Result<()> {
        let disclosed = width.checked_add(2).ok_or_else(Self::overflow)?;
        self.full = self
            .full
            .checked_add(disclosed)
            .ok_or_else(Self::overflow)?;
        if let Some(repo) = repo {
            self.other = self
                .other
                .checked_add(self.stub)
                .ok_or_else(Self::overflow)?;
            // These counters are bounded by full and other respectively.
            let (open, hidden) = self.by_repo.entry(repo.to_owned()).or_default();
            *open += disclosed;
            *hidden += self.stub;
        } else {
            self.other = self
                .other
                .checked_add(disclosed)
                .ok_or_else(Self::overflow)?;
        }
        Ok(())
    }

    fn record(&mut self, repo: Option<&str>, width: usize) -> Result<()> {
        self.accumulate(repo, width)?;
        Self::check(self.full.max(self.other))
    }

    /// Apply the wire limit to every possible projection, even if the
    /// caller requested the size of only one repository.
    pub fn finish(&self) -> Result<()> {
        Self::check(self.full.max(self.other))?;
        for &(disclosed, withheld) in self.by_repo.values() {
            Self::check(
                (self.other - withheld)
                    .checked_add(disclosed)
                    .ok_or_else(Self::overflow)?,
            )?;
        }
        Ok(())
    }

    fn check(size: usize) -> Result<()> {
        if size > MAX_JOURNAL_FRAME_BYTES {
            return Err(CoreError::protocol(
                "ERR_JOURNAL_FRAME_TOO_LARGE",
                format!("projected bundle frame {size} B > 16 MiB"),
            ));
        }
        Ok(())
    }
}

/// Compute `EntryLeaf` and `(scope_tag, body_digest)` for one disclosed `LogEntry`.
pub fn compute_disclosed_entry_commitments(
    alg: HashAlg,
    ordinal: u64,
    slot_idx: u16,
    entry: &CborValue,
    repo_seeds: &BTreeMap<String, [u8; 32]>,
) -> Result<(Digest, Digest, Digest)> {
    disclosed_commitments(alg, ordinal, slot_idx, entry, repo_seeds, None)
}

fn disclosed_commitments(
    alg: HashAlg,
    ordinal: u64,
    slot_idx: u16,
    entry: &CborValue,
    repo_seeds: &BTreeMap<String, [u8; 32]>,
    budget: Option<&mut ProjectionBudget>,
) -> Result<(Digest, Digest, Digest)> {
    let (scope_repo, _, _) = parse_log_entry_envelope(entry)?;
    let entry_cbor = if let Some(budget) = budget {
        // The frame, slot list, and disclosure wrapper are all containers.
        let bytes = encode_nested(entry, 3)?;
        budget.record(scope_repo, bytes.len())?;
        bytes
    } else {
        cbor_encode(entry)?
    };
    let (stag, bdig) = match scope_repo {
        None => (
            scope_tag_global(alg, ordinal, slot_idx),
            body_digest(alg, None, ordinal, slot_idx, &entry_cbor),
        ),
        Some(r) => {
            let seed = repo_seeds.get(r).ok_or_else(|| {
                CoreError::InvalidFrame(format!("missing repo_scope_seed for repo {r:?}"))
            })?;
            (
                scope_tag_repo(alg, seed, ordinal, slot_idx, r)?,
                body_digest(alg, Some(seed), ordinal, slot_idx, &entry_cbor),
            )
        }
    };
    let leaf = entry_leaf(alg, slot_idx, &stag, &bdig)?;
    Ok((stag, bdig, leaf))
}

/// Decoded on-disk `SignedJournalFrame = [header_cbor, writer_key_id, writer_sig, entries]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedJournalFrame {
    pub header_cbor: Vec<u8>,
    pub header: FrameHeader,
    pub writer_key_id: Digest,
    pub writer_sig: Signature,
    pub entries: Vec<CborValue>,
}

/// Common signed header and opaque item list. A store carries LogEntry
/// values here and a projected bundle carries BundleFrameSlot values.
pub(crate) struct FrameEnvelope {
    pub header_cbor: Vec<u8>,
    pub header: FrameHeader,
    pub writer_key_id: Digest,
    pub writer_sig: Signature,
}

fn take_fields<const N: usize>(value: CborValue, label: &str) -> Result<[CborValue; N]> {
    let CborValue::Array(fields) = value else {
        return Err(CoreError::InvalidFrame(format!("{label} must be an array")));
    };
    fields
        .try_into()
        .map_err(|_| CoreError::InvalidFrame(format!("{label} expects {N} elements")))
}

impl FrameEnvelope {
    pub fn decode(raw: &[u8]) -> Result<(Self, Vec<CborValue>)> {
        if raw.len() > MAX_JOURNAL_FRAME_BYTES {
            return Err(CoreError::protocol(
                "ERR_JOURNAL_FRAME_TOO_LARGE",
                format!("frame {} B > {MAX_JOURNAL_FRAME_BYTES}", raw.len()),
            ));
        }
        let [header, key, sig, items] = take_fields(cbor_decode(raw)?, "journal frame")?;
        let (CborValue::Bytes(header_cbor), CborValue::Array(items)) = (header, items) else {
            return Err(CoreError::InvalidFrame(
                "invalid frame header or item list".into(),
            ));
        };
        let header = FrameHeader::decode_canonical(&header_cbor)?;
        if items.len() != usize::from(header.entry_count) {
            return Err(CoreError::InvalidFrame("frame entry count mismatch".into()));
        }
        Ok((
            Self {
                header_cbor,
                header,
                writer_key_id: Digest::from_cbor(&key)?,
                writer_sig: Signature::from_cbor(&sig)?,
            },
            items,
        ))
    }
}

impl SignedJournalFrame {
    /// Decode and structurally validate an on-disk `SignedJournalFrame`.
    pub fn decode_on_disk(raw: &[u8]) -> Result<Self> {
        let (
            FrameEnvelope {
                header_cbor,
                header,
                writer_key_id,
                writer_sig,
            },
            entries,
        ) = FrameEnvelope::decode(raw)?;
        for entry in &entries {
            let (_scope, tag, body) = parse_log_entry_envelope(entry)?;
            if is_singleton_entry(tag, body)? && entries.len() != 1 {
                return Err(CoreError::InvalidFrame(format!(
                    "singleton tag {tag} cannot share frame with {} entries",
                    entries.len()
                )));
            }
        }
        Ok(Self {
            header_cbor,
            header,
            writer_key_id,
            writer_sig,
            entries,
        })
    }

    #[must_use]
    pub fn frame_digest(&self) -> Digest {
        frame_digest_from_header_bytes(self.header.frame_alg(), &self.header_cbor)
    }

    /// Recompute `entries_root` over all disclosed entries and compare with `header.entries_root`.
    pub fn verify_entries_root(&self, repo_seeds: &BTreeMap<String, [u8; 32]>) -> Result<()> {
        self.verify_root(repo_seeds, None)
    }

    pub(crate) fn verify_root_and_budget(
        &self,
        repo_seeds: &BTreeMap<String, [u8; 32]>,
    ) -> Result<()> {
        let mut budget = self.projection_budget()?;
        self.verify_root(repo_seeds, Some(&mut budget))?;
        budget.finish()
    }

    fn verify_root(
        &self,
        repo_seeds: &BTreeMap<String, [u8; 32]>,
        mut budget: Option<&mut ProjectionBudget>,
    ) -> Result<()> {
        let alg = self.header.frame_alg();
        let ord = self.header.ordinal.get();
        let mut leaves = Vec::with_capacity(self.entries.len());
        for (i, entry) in self.entries.iter().enumerate() {
            let (_st, _bd, leaf) = disclosed_commitments(
                alg,
                ord,
                i as u16,
                entry,
                repo_seeds,
                budget.as_deref_mut(),
            )?;
            leaves.push(leaf);
        }
        let root = compute_entries_root(alg, &leaves)?;
        if root != self.header.entries_root {
            return Err(CoreError::InvalidFrame(
                "recomputed entries_root does not match FrameHeader.entries_root".into(),
            ));
        }
        Ok(())
    }

    /// Verify `header.writer_node_id == expected_owner` and the PQC `writer_sig` over `"wvn-jframe-sig-v1\0" || header_cbor`.
    pub fn verify_writer_signature(
        &self,
        expected_owner: &str,
        active_node_keys: &BTreeMap<Digest, VerifyingKey>,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        if self.header.writer_node_id.as_str() != expected_owner {
            return Err(CoreError::InvalidFrame(format!(
                "writer_node_id {:?} != epoch owner {expected_owner:?}",
                self.header.writer_node_id.as_str()
            )));
        }
        let vk = active_node_keys.get(&self.writer_key_id).ok_or_else(|| {
            CoreError::InvalidSignature(format!(
                "writer_key_id {} is not an active key of {expected_owner}",
                self.writer_key_id.to_hex()
            ))
        })?;
        verifier.verify(vk, domains::JFRAME_SIG, &self.header_cbor, &self.writer_sig)
    }

    fn projection_budget(&self) -> Result<ProjectionBudget> {
        if self.entries.len() != usize::from(self.header.entry_count) {
            return Err(CoreError::InvalidFrame("frame entry count mismatch".into()));
        }
        ProjectionBudget::for_frame(
            &self.header,
            &self.header_cbor,
            &self.writer_key_id,
            &self.writer_sig,
        )
    }

    /// Enforce `ProjectionBudget.allFit` for the bare, full, all-foreign and
    /// individual repository projections without constructing those frames.
    pub fn verify_projection_size_budget(
        &self,
        repo_seeds: &BTreeMap<String, [u8; 32]>,
    ) -> Result<()> {
        let mut budget = self.projection_budget()?;
        for entry in &self.entries {
            let (scope, _, _) = parse_log_entry_envelope(entry)?;
            if let Some(repo) = scope {
                if !repo_seeds.contains_key(repo) {
                    return Err(CoreError::InvalidFrame(format!(
                        "missing repo_scope_seed for repo {repo:?}"
                    )));
                }
            }
            budget.record(scope, encode_nested(entry, 3)?.len())?;
        }
        budget.finish()
    }
}

/// One slot in a `WVNBNDL1` streamed bundle frame (`PS-WIRE-REL-01`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BundleSlot {
    Disclosed(CborValue),
    Withheld {
        scope_tag: Digest,
        body_digest: Digest,
    },
}

/// Verify a streamed `WVNBNDL1` projected frame (`Filter::Full` if `filter_repo == None`,
/// else `Filter::Repo(r)`), enforcing singleton tags, `ScopeTag` non-omission and exact `entries_root`.
///
/// `repo_seeds` must already hold the seed of every disclosed repository. Collect them from the bundle's
/// disclosed `CreateRepository` entries first: a slot withheld before `filter_repo` was created can only
/// be shown to belong to another repository once `filter_repo`'s own seed is known.
pub fn verify_projected_bundle_frame(
    raw: &[u8],
    filter_repo: Option<&str>,
    repo_seeds: &BTreeMap<String, [u8; 32]>,
) -> Result<(FrameHeader, Digest, Signature, Vec<BundleSlot>)> {
    let (frame, raw_slots) = FrameEnvelope::decode(raw)?;
    let slots = verify_projected_slots(&frame, raw_slots, filter_repo, repo_seeds)?;
    Ok((frame.header, frame.writer_key_id, frame.writer_sig, slots))
}

pub(crate) fn verify_projected_slots(
    frame: &FrameEnvelope,
    raw_slots: Vec<CborValue>,
    filter_repo: Option<&str>,
    repo_seeds: &BTreeMap<String, [u8; 32]>,
) -> Result<Vec<BundleSlot>> {
    let header = &frame.header;
    let alg = header.frame_alg();
    let ord = header.ordinal.get();
    let mut leaves = Vec::with_capacity(raw_slots.len());
    let mut slots = Vec::with_capacity(raw_slots.len());
    // Only the full view can reconstruct every other projection.
    let mut budget = if filter_repo.is_none() {
        Some(ProjectionBudget::for_frame(
            header,
            &frame.header_cbor,
            &frame.writer_key_id,
            &frame.writer_sig,
        )?)
    } else {
        None
    };

    let count = raw_slots.len();
    for (i, slot_val) in raw_slots.into_iter().enumerate() {
        let [kind, value] = take_fields(slot_val, "BundleFrameSlot")?;
        let slot_idx = i as u16;
        match kind.as_u64()? {
            0 => {
                let (scope_repo, tag, body) = parse_log_entry_envelope(&value)?;
                if is_singleton_entry(tag, body)? && count != 1 {
                    return Err(CoreError::InvalidFrame(format!(
                        "singleton tag {tag} cannot share frame with {count} entries"
                    )));
                }
                if let (Some(target), Some(sr)) = (filter_repo, scope_repo) {
                    if sr != target {
                        return Err(CoreError::InvalidBundle(format!(
                            "foreign repo {sr:?} disclosed in {target:?} bundle"
                        )));
                    }
                }
                let (_st, _bd, leaf) =
                    disclosed_commitments(alg, ord, slot_idx, &value, repo_seeds, budget.as_mut())?;
                leaves.push(leaf);
                slots.push(BundleSlot::Disclosed(value));
            }
            1 => {
                let Some(target) = filter_repo else {
                    return Err(CoreError::InvalidBundle(
                        "full bundle cannot contain withheld slots".into(),
                    ));
                };
                let pair = value.as_array()?;
                if pair.len() != 2 {
                    return Err(CoreError::InvalidFrame(
                        "withheld stub expects [ScopeTag, BodyDigest]".into(),
                    ));
                }
                let stag = Digest::from_cbor(&pair[0])?;
                let bdig = Digest::from_cbor(&pair[1])?;
                if stag.alg() != alg || bdig.alg() != alg {
                    return Err(CoreError::InvalidBundle(
                        "withheld stub HashAlg disagrees with frame entries_root".into(),
                    ));
                }
                // Prove non-omission of global (`null`) entries.
                let forbidden_global = scope_tag_global(alg, ord, slot_idx);
                if stag == forbidden_global {
                    return Err(CoreError::InvalidBundle(
                        "withheld slot illegitimately hid a global (scope_repo=null) entry".into(),
                    ));
                }
                // Prove non-omission of `filter_repo` entries.
                let seed = repo_seeds.get(target).ok_or_else(|| {
                    CoreError::InvalidBundle(format!(
                        "missing repo_scope_seed for filter_repo {target:?}: cannot prove non-omission"
                    ))
                })?;
                if stag == scope_tag_repo(alg, seed, ord, slot_idx, target)? {
                    return Err(CoreError::InvalidBundle(format!(
                        "withheld slot illegitimately hid an entry for filter_repo {target:?}"
                    )));
                }
                let leaf = entry_leaf(alg, slot_idx, &stag, &bdig)?;
                leaves.push(leaf);
                slots.push(BundleSlot::Withheld {
                    scope_tag: stag,
                    body_digest: bdig,
                });
            }
            kind => {
                return Err(CoreError::InvalidFrame(format!(
                    "unknown BundleFrameSlot tag {kind}"
                )));
            }
        }
    }

    let root = compute_entries_root(alg, &leaves)?;
    if root != header.entries_root {
        return Err(CoreError::InvalidFrame(
            "bundle frame entries_root mismatch".into(),
        ));
    }
    if let Some(budget) = budget {
        budget.finish()?;
    }
    Ok(slots)
}

/// Classification of a frame for `PS-CORE-03` anti-poisoning clock jump bounds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameClockClass {
    /// Writer-autonomous-only frame (`<= 1 h` step).
    WriterAutonomousOnly,
    /// `ClaimWriterEpoch` (`>= 10 s` and `<= 1 h` step).
    ClaimWriterEpoch,
    /// Client/admin-signed frame without `AdvanceClock` (`<= 24 h` step).
    ClientOrAdminSigned {
        /// `true` iff the frame carries a verified live `GlobalAdmin` `SignedRootOperatorCommand`.
        has_live_global_admin_cmd: bool,
    },
    /// Singleton `PublishCheckpoint` (`tag = 9`) carrying verified `GlobalAdmin`-quorum `AdvanceClock` votes.
    AdminAdvanceClockQuorum,
}

/// Clock-step validator state persisted across consecutive log frames (`PS-CORE-03`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ClockChainState {
    pub prev_clock_ms: BoundedSqlInt,
    pub prev_jump_ms: u64,
    pub prev_withheld_count: usize,
}

impl ClockChainState {
    #[must_use]
    pub const fn from_genesis(genesis_clock_ms: BoundedSqlInt) -> Self {
        Self {
            prev_clock_ms: genesis_clock_ms,
            prev_jump_ms: 0,
            prev_withheld_count: 0,
        }
    }

    /// Validate and advance the log clock by one frame (`PS-CORE-03`).
    pub fn validate_and_advance(
        &mut self,
        next_clock_ms: BoundedSqlInt,
        class: FrameClockClass,
        withheld_count: usize,
    ) -> Result<()> {
        if next_clock_ms.get() > MAX_JOURNAL_CLOCK_MS {
            return Err(CoreError::LogCapacityExhausted(
                "journal_clock_ms reached MAX_JOURNAL_CLOCK_MS",
            ));
        }
        if next_clock_ms.get() < self.prev_clock_ms.get() {
            return Err(CoreError::protocol(
                "ERR_NON_MONOTONIC_CLOCK",
                format!(
                    "clock {} regressed below {}",
                    next_clock_ms.get(),
                    self.prev_clock_ms.get()
                ),
            ));
        }
        let delta = next_clock_ms.get() - self.prev_clock_ms.get();

        match class {
            FrameClockClass::AdminAdvanceClockQuorum => {}
            FrameClockClass::ClaimWriterEpoch => {
                if delta < WRITER_READ_LEASE_MS {
                    return Err(CoreError::protocol(
                        "ERR_TAKEOVER_CLOCK_TOO_SMALL",
                        format!(
                            "ClaimWriterEpoch clock step {delta} ms < {WRITER_READ_LEASE_MS} ms"
                        ),
                    ));
                }
                if delta > MAX_AUTONOMOUS_CLOCK_STEP_MS {
                    return Err(CoreError::protocol(
                        "ERR_AUTONOMOUS_CLOCK_JUMP_TOO_LARGE",
                        format!(
                            "ClaimWriterEpoch clock step {delta} ms > {MAX_AUTONOMOUS_CLOCK_STEP_MS} ms"
                        ),
                    ));
                }
            }
            FrameClockClass::WriterAutonomousOnly => {
                if delta > MAX_AUTONOMOUS_CLOCK_STEP_MS {
                    return Err(CoreError::protocol(
                        "ERR_AUTONOMOUS_CLOCK_JUMP_TOO_LARGE",
                        format!(
                            "autonomous clock step {delta} ms > {MAX_AUTONOMOUS_CLOCK_STEP_MS} ms"
                        ),
                    ));
                }
            }
            FrameClockClass::ClientOrAdminSigned {
                has_live_global_admin_cmd,
            } => {
                if delta > MAX_SINGLE_FRAME_CLOCK_JUMP_MS {
                    return Err(CoreError::protocol(
                        "ERR_CLOCK_JUMP_TOO_LARGE",
                        format!(
                            "signed frame clock jump {delta} ms > {MAX_SINGLE_FRAME_CLOCK_JUMP_MS} ms"
                        ),
                    ));
                }
                if self.prev_withheld_count == 0
                    && withheld_count == 0
                    && self.prev_jump_ms > MAX_CONSECUTIVE_CLOCK_JUMP_MS
                    && delta > MAX_CONSECUTIVE_CLOCK_JUMP_MS
                    && !has_live_global_admin_cmd
                {
                    return Err(CoreError::protocol(
                        "ERR_CONSECUTIVE_CLOCK_JUMP",
                        format!(
                            "two consecutive > 12h jumps ({} ms then {delta} ms) require a GlobalAdmin command",
                            self.prev_jump_ms
                        ),
                    ));
                }
            }
        }

        self.prev_clock_ms = next_clock_ms;
        self.prev_jump_ms = delta;
        self.prev_withheld_count = withheld_count;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use wvn_core::bounds::MAX_CBOR_DEPTH;
    use wvn_core::crypto::digest_bytes;

    #[test]
    fn projection_planning_rejects_width_overflow_and_excess_slots() {
        let alg = HashAlg::Blake3_256;
        assert!(ProjectionBudget::from_widths(1, alg, &[(None, usize::MAX)]).is_err());
        assert!(ProjectionBudget::from_widths(usize::MAX, alg, &[(Some("r"), 1)]).is_err());
        assert!(ProjectionBudget::from_widths(0, alg, &[(None, 1); 65]).is_err());
        let plan = ProjectionBudget::from_widths(120, alg, &[(None, 3), (Some("a"), 4)]).unwrap();
        assert_eq!(plan.filtered_size("a").unwrap(), plan.full_size());
        assert_eq!(plan.filtered_size("unknown").unwrap(), plan.other_size());
    }

    #[test]
    fn a_single_repo_projection_can_be_larger_than_full_and_other() {
        use CborValue::{Array, Uint};
        for alg in [HashAlg::Blake3_256, HashAlg::Sha384, HashAlg::Sha512] {
            let d = digest_bytes(alg, b"stub").to_cbor();
            let withheld = Array(vec![Uint(1), Array(vec![d.clone(), d])]);
            let stub = cbor_encode(&withheld).unwrap().len();
            for over in 0..=1 {
                let mut budget = ProjectionBudget::new(140, alg);
                assert_eq!(budget.stub, stub);
                // For acme the global entry and both acme entries stay open,
                // while the small web entry expands to one full stub.
                budget.record(None, 50).unwrap();
                budget.record(Some("acme"), 20).unwrap();
                budget.record(Some("web"), 40).unwrap();
                budget
                    .record(
                        Some("acme"),
                        MAX_JOURNAL_FRAME_BYTES - 140 - 52 - 22 - stub - 2 + over,
                    )
                    .unwrap();
                assert_eq!(budget.finish().is_ok(), over == 0);
            }
        }
    }

    #[test]
    fn disclosing_an_entry_also_charges_the_wrapper_depth() {
        use CborValue::{Array, Null, Uint};
        let body = (0..MAX_CBOR_DEPTH - 4).fold(Null, |v, _| Array(vec![v]));
        let entry = Array(vec![Null, Uint(21), body]);
        assert!(encode_nested(&entry, 2).is_ok());
        let mut budget = ProjectionBudget::new(140, HashAlg::Blake3_256);
        assert!(
            disclosed_commitments(
                HashAlg::Blake3_256,
                1,
                0,
                &entry,
                &BTreeMap::new(),
                Some(&mut budget)
            )
            .is_err()
        );
    }
}
