//! Streamed `WVNBNDL1` `PortableBundle` framing, greedy column-order `BundleMetaPage` planner,
//! and bounded-memory `std::io::Read` streaming bundle reader (`PS-WIRE-REL-01`).

use std::collections::{BTreeMap, BTreeSet};
use std::io::{Cursor, Read};

use wvn_core::bounds::{
    BoundedSqlInt, MAX_BUNDLE_META_PAGE_BYTES, MAX_BUNDLE_META_PAGE_ROWS, MAX_BUNDLE_META_PAGES,
    MAX_JOURNAL_FRAME_BYTES, MAX_JOURNAL_ORDINAL, MAX_PACK_ENTRIES, MAX_PACK_PAYLOAD_BYTES,
    PositiveSqlInt,
};
use wvn_core::cbor::{CborValue, decode, encode};
use wvn_core::crypto::{Blake3Hasher, Digest, HashAlg, Signature, domain_digest, domains};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{FixedUlid, SegmentId};

use crate::pack::{
    MAX_PACK_TOTAL_BYTES, PackFooter, PackKind, WIDX_FANOUT_BYTES, WIDX_RECORD_BYTES,
    WVNPACK_FOOTER_LEN, parse_pack_physical_key, parse_pack_physical_key_any_digest,
    parse_raw_widx_directory,
};

pub const BUNDLE_MAGIC: &[u8; 8] = b"WVNBNDL1";

/// Maximum rows across all 65,536 pages for any single `BundleMetaPage` column (`65,536 * 65,536`).
pub const MAX_BUNDLE_META_CAPACITY: u64 =
    (MAX_BUNDLE_META_PAGES as u64) * (MAX_BUNDLE_META_PAGE_ROWS as u64);

/// Maximum UTF-8 byte length of a pack `physical_key` inside a `WVNBNDL1` stream.
pub const MAX_BUNDLE_PACK_KEY_BYTES: usize = 512;

/// Streaming chunk size (`64 KiB`) used when hashing pack payloads incrementally.
const STREAM_HASH_CHUNK_BYTES: usize = 65_536;

/// Exact CBOR unsigned integer header length in bytes (`1`, `2`, `3`, `5`, or `9`).
#[must_use]
pub const fn cbor_uint_hdr_len(n: usize) -> usize {
    if n < 24 {
        1
    } else if n < 256 {
        2
    } else if n < 65_536 {
        3
    } else if n <= u32::MAX as usize {
        5
    } else {
        9
    }
}

/// 10-field `CatalogedPackMeta` binding `pack_digest`, `widx_digest`, geometry, and `physical_key`
/// (`PS-WIRE-PACK-02`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogedPackMeta {
    pub physical_key: String,
    pub repo_id: SegmentId,
    pub pack_digest: Digest,
    pub widx_digest: Digest,
    pub pack_kind: PackKind,
    pub hash_alg: HashAlg,
    pub pack_size_bytes: u64,
    pub entry_count: u32,
    pub index_offset: u64,
    pub index_len: u64,
}

impl CatalogedPackMeta {
    pub fn from_cbor(v: &CborValue) -> Result<Self> {
        let arr = v.as_array()?;
        if arr.len() != 10 {
            return Err(CoreError::InvalidPack(format!(
                "CatalogedPackMeta expects 10 fields, got {}",
                arr.len()
            )));
        }
        let physical_key = arr[0].as_text()?.to_owned();
        if physical_key.is_empty() || physical_key.len() > MAX_BUNDLE_PACK_KEY_BYTES {
            return Err(CoreError::InvalidPack(
                "CatalogedPackMeta physical_key length out of bounds".into(),
            ));
        }
        let repo_id = SegmentId::parse(arr[1].as_text()?)?;
        let pack_digest = Digest::from_cbor(&arr[2])?;
        if pack_digest.alg() != HashAlg::Blake3_256 {
            return Err(CoreError::InvalidPack(
                "CatalogedPackMeta pack_digest must use BLAKE3-256".into(),
            ));
        }
        let widx_digest = Digest::from_cbor(&arr[3])?;
        let pack_kind = PackKind::from_u8(
            u8::try_from(arr[4].as_u64()?)
                .map_err(|_| CoreError::InvalidPack("pack_kind out of u8 range".into()))?,
        )?;
        let hash_alg = HashAlg::from_u8(
            u8::try_from(arr[5].as_u64()?)
                .map_err(|_| CoreError::InvalidPack("hash_alg out of u8 range".into()))?,
        )?;
        if widx_digest.alg() != hash_alg {
            return Err(CoreError::InvalidPack(
                "CatalogedPackMeta widx_digest algorithm disagrees with hash_alg".into(),
            ));
        }
        let pack_size_bytes = arr[6].as_u64()?;
        let entry_count = u32::try_from(arr[7].as_u64()?)
            .map_err(|_| CoreError::InvalidPack("entry_count overflows u32".into()))?;
        let index_offset = arr[8].as_u64()?;
        let index_len = arr[9].as_u64()?;

        if !(1..=MAX_PACK_ENTRIES as u32).contains(&entry_count) {
            return Err(CoreError::InvalidPack(
                "CatalogedPackMeta entry_count out of bounds".into(),
            ));
        }
        if index_offset > MAX_PACK_PAYLOAD_BYTES as u64 {
            return Err(CoreError::InvalidPack(
                "CatalogedPackMeta index_offset exceeds 128 MiB".into(),
            ));
        }
        let expected_idx_len = WIDX_FANOUT_BYTES as u64
            + (hash_alg.width() + WIDX_RECORD_BYTES) as u64 * u64::from(entry_count);
        if index_len != expected_idx_len {
            return Err(CoreError::InvalidPack(
                "CatalogedPackMeta index_len disagrees with entry_count and hash_alg".into(),
            ));
        }
        let expected_size = index_offset
            .checked_add(index_len)
            .and_then(|s| s.checked_add(WVNPACK_FOOTER_LEN as u64))
            .ok_or_else(|| CoreError::InvalidPack("pack_size_bytes overflow".into()))?;
        if pack_size_bytes != expected_size || pack_size_bytes > MAX_PACK_TOTAL_BYTES {
            return Err(CoreError::InvalidPack(
                "CatalogedPackMeta pack_size_bytes disagrees with index geometry".into(),
            ));
        }
        let mut p_b3 = [0u8; 32];
        p_b3.copy_from_slice(pack_digest.bytes());
        parse_pack_physical_key(&physical_key, repo_id.as_str(), pack_kind, &p_b3)?;

        Ok(Self {
            physical_key,
            repo_id,
            pack_digest,
            widx_digest,
            pack_kind,
            hash_alg,
            pack_size_bytes,
            entry_count,
            index_offset,
            index_len,
        })
    }

    #[must_use]
    pub fn to_cbor(&self) -> CborValue {
        CborValue::Array(vec![
            CborValue::Text(self.physical_key.clone()),
            CborValue::Text(self.repo_id.as_str().to_owned()),
            self.pack_digest.to_cbor(),
            self.widx_digest.to_cbor(),
            CborValue::Uint(self.pack_kind as u64),
            CborValue::Uint(self.hash_alg as u64),
            CborValue::Uint(self.pack_size_bytes),
            CborValue::Uint(u64::from(self.entry_count)),
            CborValue::Uint(self.index_offset),
            CborValue::Uint(self.index_len),
        ])
    }
}

/// 5-field `RetiredPackRef = [repo_id, physical_key, pack_kind, hash_alg, widx_digest]` (`PS-WIRE-PACK-02`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetiredPackRef {
    pub repo_id: SegmentId,
    pub physical_key: String,
    pub pack_kind: PackKind,
    pub hash_alg: HashAlg,
    pub widx_digest: Digest,
}

impl RetiredPackRef {
    pub fn from_cbor(v: &CborValue) -> Result<Self> {
        let arr = v.as_array()?;
        if arr.len() != 5 {
            return Err(CoreError::InvalidPack(format!(
                "RetiredPackRef expects 5 fields, got {}",
                arr.len()
            )));
        }
        let repo_id = SegmentId::parse(arr[0].as_text()?)?;
        let physical_key = arr[1].as_text()?.to_owned();
        if physical_key.is_empty() || physical_key.len() > MAX_BUNDLE_PACK_KEY_BYTES {
            return Err(CoreError::InvalidPack(
                "RetiredPackRef physical_key length out of bounds".into(),
            ));
        }
        let pack_kind = PackKind::from_u8(
            u8::try_from(arr[2].as_u64()?)
                .map_err(|_| CoreError::InvalidPack("RetiredPackRef pack_kind invalid".into()))?,
        )?;
        let hash_alg = HashAlg::from_u8(
            u8::try_from(arr[3].as_u64()?)
                .map_err(|_| CoreError::InvalidPack("RetiredPackRef hash_alg invalid".into()))?,
        )?;
        let widx_digest = Digest::from_cbor(&arr[4])?;
        if widx_digest.alg() != hash_alg {
            return Err(CoreError::InvalidPack(
                "RetiredPackRef widx_digest algorithm disagrees with hash_alg".into(),
            ));
        }
        parse_pack_physical_key_any_digest(&physical_key, repo_id.as_str(), pack_kind)?;
        Ok(Self {
            repo_id,
            physical_key,
            pack_kind,
            hash_alg,
            widx_digest,
        })
    }

    #[must_use]
    pub fn to_cbor(&self) -> CborValue {
        CborValue::Array(vec![
            CborValue::Text(self.repo_id.as_str().to_owned()),
            CborValue::Text(self.physical_key.clone()),
            CborValue::Uint(self.pack_kind as u64),
            CborValue::Uint(self.hash_alg as u64),
            self.widx_digest.to_cbor(),
        ])
    }
}

/// 3-field `redacted_digests` row `[repo_id, digest, redacted_at_ordinal]` (`PS-WIRE-REL-01`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RedactedDigestEntry {
    pub repo_id: SegmentId,
    pub digest: Digest,
    pub redacted_at_ordinal: BoundedSqlInt,
}

impl RedactedDigestEntry {
    pub fn from_cbor(v: &CborValue) -> Result<Self> {
        let arr = v.as_array()?;
        if arr.len() != 3 {
            return Err(CoreError::InvalidBundle(
                "BundleMetaPage redacted_digests row must have 3 fields".into(),
            ));
        }
        Ok(Self {
            repo_id: SegmentId::parse(arr[0].as_text()?)?,
            digest: Digest::from_cbor(&arr[1])?,
            redacted_at_ordinal: BoundedSqlInt::new(arr[2].as_u64()?)?,
        })
    }

    #[must_use]
    pub fn to_cbor(&self) -> CborValue {
        CborValue::Array(vec![
            CborValue::Text(self.repo_id.as_str().to_owned()),
            self.digest.to_cbor(),
            CborValue::Uint(self.redacted_at_ordinal.get()),
        ])
    }
}

/// Decoded `BundleMetaPage` (`PS-WIRE-REL-01`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BundleMetaPage {
    pub page_idx: u32,
    pub packs: Vec<CatalogedPackMeta>,
    pub redacted_digests: Vec<RedactedDigestEntry>,
    pub retired_refs: Vec<RetiredPackRef>,
}

/// Decoded 10-field `PortableBundleManifest` (`PS-WIRE-REL-01`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PortableBundleManifest {
    pub bundle_id: FixedUlid,
    pub filter_repo: Option<SegmentId>,
    pub exported_at_ms: BoundedSqlInt,
    pub journal_len: PositiveSqlInt,
    pub tip_frame_digest: Digest,
    pub total_packs: BoundedSqlInt,
    pub total_redactions: BoundedSqlInt,
    pub total_retired_refs: BoundedSqlInt,
    pub meta_page_digests: Vec<Digest>,
}

impl PortableBundleManifest {
    pub fn from_cbor(v: &CborValue) -> Result<Self> {
        let arr = v.as_array()?;
        if arr.len() != 10 || arr[0].as_u64()? != 1 {
            return Err(CoreError::InvalidBundle(
                "PortableBundleManifest must be 10-field v1 array".into(),
            ));
        }
        let bundle_id = FixedUlid::parse(arr[1].as_text()?)?;
        let filter_repo = if arr[2].is_null() {
            None
        } else {
            Some(SegmentId::parse(arr[2].as_text()?)?)
        };
        let exported_at_ms = BoundedSqlInt::new(arr[3].as_u64()?)?;
        let journal_len = PositiveSqlInt::new(arr[4].as_u64()?)?;
        if journal_len.get() > MAX_JOURNAL_ORDINAL + 1 {
            return Err(CoreError::InvalidBundle(
                "PortableBundleManifest journal_len exceeds MAX_ORDINAL_EXCLUSIVE".into(),
            ));
        }
        let tip_frame_digest = Digest::from_cbor(&arr[5])?;
        let total_packs = BoundedSqlInt::new(arr[6].as_u64()?)?;
        let total_redactions = BoundedSqlInt::new(arr[7].as_u64()?)?;
        let total_retired_refs = BoundedSqlInt::new(arr[8].as_u64()?)?;
        if total_packs.get() > MAX_BUNDLE_META_CAPACITY
            || total_redactions.get() > MAX_BUNDLE_META_CAPACITY
            || total_retired_refs.get() > MAX_BUNDLE_META_CAPACITY
        {
            return Err(CoreError::InvalidBundle(
                "PortableBundleManifest inventory totals exceed MAX_BUNDLE_META_CAPACITY".into(),
            ));
        }
        let raw_digs = arr[9].as_array()?;
        if raw_digs.is_empty() || raw_digs.len() > MAX_BUNDLE_META_PAGES {
            return Err(CoreError::InvalidBundle(
                "meta_page_digests count out of bounds (1..=65,536)".into(),
            ));
        }
        let mut meta_page_digests = Vec::with_capacity(raw_digs.len());
        for d in raw_digs {
            meta_page_digests.push(Digest::from_cbor(d)?);
        }
        Ok(Self {
            bundle_id,
            filter_repo,
            exported_at_ms,
            journal_len,
            tip_frame_digest,
            total_packs,
            total_redactions,
            total_retired_refs,
            meta_page_digests,
        })
    }
}

/// Decoded `SignedPortableBundleManifest = [manifest_cbor, signer_key_id, sig]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedPortableBundleManifest {
    pub manifest_cbor: Vec<u8>,
    pub manifest: PortableBundleManifest,
    pub signer_key_id: Digest,
    pub sig: Signature,
}

impl SignedPortableBundleManifest {
    pub fn decode_canonical(raw: &[u8]) -> Result<Self> {
        let sm = decode(raw)?;
        let sm_arr = sm.as_array()?;
        if sm_arr.len() != 3 {
            return Err(CoreError::InvalidBundle(
                "SignedPortableBundleManifest must have 3 fields".into(),
            ));
        }
        let manifest_cbor = sm_arr[0].as_bytes()?.to_vec();
        let manifest_val = decode(&manifest_cbor)?;
        let manifest = PortableBundleManifest::from_cbor(&manifest_val)?;
        let signer_key_id = Digest::from_cbor(&sm_arr[1])?;
        let sig = Signature::from_cbor(&sm_arr[2])?;
        Ok(Self {
            manifest_cbor,
            manifest,
            signer_key_id,
            sig,
        })
    }
}

#[derive(Debug)]
struct MetaPage {
    rows: [usize; 3],
    bytes: usize,
}

impl MetaPage {
    fn empty(index: usize) -> Self {
        // [1, index, [], [], []] includes three one-byte column headers.
        Self {
            rows: [0; 3],
            bytes: 5 + cbor_uint_hdr_len(index),
        }
    }
}

/// Greedily plan complete columns in priority order (packs, erasures,
/// retirements). Each new column starts at page zero and fills the room
/// left by the preceding columns. Only page counters are retained.
#[derive(Debug)]
struct MetaPlan {
    pages: Vec<MetaPage>,
    cursor: [usize; 3],
}

impl Default for MetaPlan {
    fn default() -> Self {
        Self {
            pages: vec![MetaPage::empty(0)],
            cursor: [0; 3],
        }
    }
}

impl MetaPlan {
    fn push(&mut self, column: usize, width: usize) -> Result<()> {
        let index = &mut self.cursor[column];
        loop {
            let page = &mut self.pages[*index];
            let count = page.rows[column];
            let growth = cbor_uint_hdr_len(count + 1) - cbor_uint_hdr_len(count);
            let size = page.bytes.saturating_add(width).saturating_add(growth);
            if count < MAX_BUNDLE_META_PAGE_ROWS && size <= MAX_BUNDLE_META_PAGE_BYTES {
                page.bytes = size;
                page.rows[column] += 1;
                return Ok(());
            }
            if page.rows == [0; 3] {
                return Err(capacity_error(
                    "single row exceeds the BundleMetaPage byte limit",
                ));
            }
            *index += 1;
            if *index >= MAX_BUNDLE_META_PAGES {
                return Err(capacity_error("inventory exceeds 65,536 BundleMetaPages"));
            }
            if *index == self.pages.len() {
                self.pages.push(MetaPage::empty(*index));
            }
        }
    }
}

fn capacity_error(message: &str) -> CoreError {
    CoreError::protocol("ERR_BUNDLE_META_CAPACITY_EXCEEDED", message)
}

#[derive(Default)]
struct InventoryPlans<'a> {
    full: MetaPlan,
    filtered: BTreeMap<&'a str, MetaPlan>,
}

impl<'a> InventoryPlans<'a> {
    // None means we are already replaying a single projected view.
    fn push(&mut self, repo: Option<&'a str>, column: usize, width: usize) -> Result<()> {
        self.full.push(column, width)?;
        if let Some(repo) = repo {
            self.filtered.entry(repo).or_default().push(column, width)?;
        }
        Ok(())
    }
}

/// Every validated row fits within 1024 bytes: at most one 512-byte key,
/// one 128-byte repo ID, two 64-byte digests and six scalar fields, plus
/// CBOR headers. At most six headers of up to nine bytes frame a page.
/// A non-final greedy page either filled a column or could not fit one
/// more row. This gives a sufficient bound for *every* projection without
/// assuming greedy page counts decrease when rows are removed.
const GUARANTEED_ROWS_PER_PAGE: usize = (MAX_BUNDLE_META_PAGE_BYTES - 54) / 1024;
const _: () = assert!(GUARANTEED_ROWS_PER_PAGE <= MAX_BUNDLE_META_PAGE_ROWS);

/// PS-CORE-03 pre-append check over the prospective, validated catalog.
/// A filtered replay can check only the inventory disclosed for its repo.
/// Unchanged catalogs need no second check on the following frame.
pub fn verify_inventory_capacity(
    active: &BTreeMap<String, BTreeMap<String, CatalogedPackMeta>>,
    redacted: &[RedactedDigestEntry],
    retired: &[RetiredPackRef],
    filter_repo: Option<&str>,
) -> Result<()> {
    let visible = |repo: &str| filter_repo.is_none_or(|target| repo == target);
    let groups = active
        .iter()
        .filter(|(repo, _)| visible(repo))
        .map(|(_, rows)| rows);
    let packs = groups
        .clone()
        .fold(0usize, |n, rows| n.saturating_add(rows.len()));
    if packs
        .saturating_add(redacted.len())
        .saturating_add(retired.len())
        <= GUARANTEED_ROWS_PER_PAGE * MAX_BUNDLE_META_PAGES
    {
        return Ok(());
    }
    if packs as u64 > MAX_BUNDLE_META_CAPACITY
        || (filter_repo.is_none()
            && (redacted.len() as u64 > MAX_BUNDLE_META_CAPACITY
                || retired.len() as u64 > MAX_BUNDLE_META_CAPACITY))
    {
        return Err(capacity_error("inventory column exceeds 2^32 rows"));
    }

    // Sort nonempty groups by their first physical key. Each has a disjoint
    // packs/<repo>/ prefix; repo name order alone differs for "a" and "a-".
    let mut groups: Vec<_> = groups.filter(|rows| !rows.is_empty()).collect();
    groups.sort_unstable_by_key(|rows| rows.keys().next());
    let mut plans = InventoryPlans::default();
    let mut add = |repo, column, value: CborValue| -> Result<()> {
        plans.push(
            filter_repo.is_none().then_some(repo),
            column,
            encode(&value)?.len(),
        )
    };
    for pack in groups.into_iter().flat_map(|group| group.values()) {
        add(pack.repo_id.as_str(), 0, pack.to_cbor())?;
    }
    for row in redacted.iter().filter(|row| visible(row.repo_id.as_str())) {
        add(row.repo_id.as_str(), 1, row.to_cbor())?;
    }
    for row in retired.iter().filter(|row| visible(row.repo_id.as_str())) {
        add(row.repo_id.as_str(), 2, row.to_cbor())?;
    }
    Ok(())
}

/// Greedy column-order BundleMetaPage partitioner (PS-WIRE-REL-01). Supply
/// packs in physical key order and both logs in chronological order.
pub fn partition_bundle_meta_pages(
    packs: &[CborValue],
    redacted: &[CborValue],
    retired_refs: &[CborValue],
    hash_alg: HashAlg,
) -> Result<Vec<(Vec<u8>, Digest)>> {
    let mut pages = Vec::new();
    visit_bundle_meta_pages(
        packs.iter().cloned(),
        redacted.iter().cloned(),
        retired_refs.iter().cloned(),
        hash_alg,
        |bytes, digest| {
            pages.push((bytes, digest));
            Ok(())
        },
    )?;
    Ok(pages)
}

/// Stream one canonical inventory page at a time. Iterators must be repeatable
/// and in physical-key order for packs or journal order for the two logs.
pub fn visit_bundle_meta_pages(
    mut packs: impl Iterator<Item = CborValue> + Clone,
    mut redacted: impl Iterator<Item = CborValue> + Clone,
    mut retired: impl Iterator<Item = CborValue> + Clone,
    hash_alg: HashAlg,
    mut visit: impl FnMut(Vec<u8>, Digest) -> Result<()>,
) -> Result<()> {
    let mut plan = MetaPlan::default();
    for row in packs.clone() {
        plan.push(0, encode(&row)?.len())?;
    }
    for row in redacted.clone() {
        plan.push(1, encode(&row)?.len())?;
    }
    for row in retired.clone() {
        plan.push(2, encode(&row)?.len())?;
    }
    for (index, page) in plan.pages.into_iter().enumerate() {
        let [p, r, t] = page.rows;
        let bytes = encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Uint(index as u64),
            CborValue::Array(packs.by_ref().take(p).collect()),
            CborValue::Array(redacted.by_ref().take(r).collect()),
            CborValue::Array(retired.by_ref().take(t).collect()),
        ]))?;
        if bytes.len() != page.bytes || bytes.len() > MAX_BUNDLE_META_PAGE_BYTES {
            return Err(capacity_error(
                "encoded BundleMetaPage size disagrees with plan",
            ));
        }
        let digest = domain_digest(hash_alg, domains::BUNDLE_PAGE, &bytes);
        visit(bytes, digest)?;
    }
    Ok(())
}

/// Compare the observed pages to the same greedy plan used by the exporter.
pub fn verify_bundle_meta_page_schedule(
    observed_page_counts: &[(usize, usize, usize)],
    p_lens: &[usize],
    r_lens: &[usize],
    t_lens: &[usize],
) -> Result<()> {
    let mut plan = MetaPlan::default();
    for (column, lengths) in [p_lens, r_lens, t_lens].into_iter().enumerate() {
        for &width in lengths {
            plan.push(column, width)?;
        }
    }
    if !plan
        .pages
        .iter()
        .map(|p| p.rows)
        .eq(observed_page_counts.iter().map(|&(p, r, t)| [p, r, t]))
    {
        return Err(CoreError::InvalidBundle(
            "BundleMetaPage layout violates canonical greedy column-order partition".into(),
        ));
    }
    Ok(())
}

/// Bounded-memory streaming reader over any `std::io::Read` `WVNBNDL1` `PortableBundle`
/// (`PS-WIRE-REL-01`).
///
/// Consumes sections strictly in wire order:
/// 1. `open(reader)` reads the 8-byte magic and signed manifest (`<= 16 MiB`).
/// 2. `next_meta_page()` / `next_meta_page_raw()` streams one `BundleMetaPage` (`<= 16 MiB`) at a time,
///    verifying every page digest.
/// 3. `next_frame()` streams one `SignedJournalFrame` (`<= 16 MiB`) at a time.
/// 4. `next_pack_into(&mut buf)` or `stream_verify_next_pack(&expected)` streams one pack at a time
///    (at most `64 KiB + .widx` RAM when verifying incrementally via `Blake3Hasher`).
/// 5. `finish()` verifies all declared sections were consumed and zero trailing bytes remain at EOF.
pub struct BundleStreamReader<R> {
    reader: R,
    signed_manifest_cbor: Vec<u8>,
    signed_manifest: SignedPortableBundleManifest,
    pages_read: usize,
    frames_read: u64,
    packs_read: u64,
    // Cross-page invariants tracked during typed `next_meta_page()` streaming:
    last_pack_key: Option<String>,
    seen_meta_keys: BTreeSet<String>,
    total_meta_packs_seen: u64,
    total_meta_reds_seen: u64,
    total_meta_rrefs_seen: u64,
    used_typed_pages: bool,
}

impl<R> core::fmt::Debug for BundleStreamReader<R> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("BundleStreamReader")
            .field("bundle_id", &self.signed_manifest.manifest.bundle_id)
            .field("filter_repo", &self.signed_manifest.manifest.filter_repo)
            .field("pages_read", &self.pages_read)
            .field("frames_read", &self.frames_read)
            .field("packs_read", &self.packs_read)
            .finish()
    }
}

impl<R: Read> BundleStreamReader<R> {
    /// Open a `WVNBNDL1` stream, reading and validating only the magic header and signed manifest.
    pub fn open(mut reader: R) -> Result<Self> {
        let mut magic = [0u8; 8];
        read_exact_bundle(&mut reader, &mut magic)?;
        if &magic != BUNDLE_MAGIC {
            return Err(CoreError::InvalidBundle("missing WVNBNDL1 magic".into()));
        }
        let manifest_len = read_u32_be_from(&mut reader)? as usize;
        if manifest_len == 0 || manifest_len > MAX_BUNDLE_META_PAGE_BYTES {
            return Err(CoreError::InvalidBundle(
                "invalid signed_manifest length".into(),
            ));
        }
        let mut signed_manifest_cbor = vec![0u8; manifest_len];
        read_exact_bundle(&mut reader, &mut signed_manifest_cbor)?;
        let signed_manifest =
            SignedPortableBundleManifest::decode_canonical(&signed_manifest_cbor)?;
        Ok(Self {
            reader,
            signed_manifest_cbor,
            signed_manifest,
            pages_read: 0,
            frames_read: 0,
            packs_read: 0,
            last_pack_key: None,
            seen_meta_keys: BTreeSet::new(),
            total_meta_packs_seen: 0,
            total_meta_reds_seen: 0,
            total_meta_rrefs_seen: 0,
            used_typed_pages: false,
        })
    }

    #[must_use]
    pub fn signed_manifest_cbor(&self) -> &[u8] {
        &self.signed_manifest_cbor
    }

    #[must_use]
    pub const fn signed_manifest(&self) -> &SignedPortableBundleManifest {
        &self.signed_manifest
    }

    #[must_use]
    pub const fn manifest(&self) -> &PortableBundleManifest {
        &self.signed_manifest.manifest
    }

    /// Stream the next raw `BundleMetaPage` CBOR bytes, verifying length (`<= 16 MiB`) and exact
    /// `"wvn-bundle-page-v1\0"` digest against `manifest.meta_page_digests[idx]`.
    pub fn next_meta_page_raw(&mut self) -> Result<Option<Vec<u8>>> {
        let total_pages = self.signed_manifest.manifest.meta_page_digests.len();
        if self.pages_read >= total_pages {
            return Ok(None);
        }
        let expected_dig = &self.signed_manifest.manifest.meta_page_digests[self.pages_read];
        let plen = read_u32_be_from(&mut self.reader)? as usize;
        if plen == 0 || plen > MAX_BUNDLE_META_PAGE_BYTES {
            return Err(CoreError::InvalidBundle(
                "BundleMetaPage length out of bounds".into(),
            ));
        }
        let mut page_bytes = vec![0u8; plen];
        read_exact_bundle(&mut self.reader, &mut page_bytes)?;
        let actual_dig = domain_digest(expected_dig.alg(), domains::BUNDLE_PAGE, &page_bytes);
        if &actual_dig != expected_dig {
            return Err(CoreError::InvalidBundle(
                "BundleMetaPage digest mismatch".into(),
            ));
        }
        self.pages_read += 1;
        Ok(Some(page_bytes))
    }

    /// Stream and strictly validate the next typed `BundleMetaPage`, enforcing `page_idx`,
    /// `65,536`-row caps, zero foreign-repo disclosure, strictly ascending `physical_key` order,
    /// zero active/retired key overlap, `redacted_at_ordinal < journal_len`, and exact manifest totals.
    pub fn next_meta_page(&mut self) -> Result<Option<(BundleMetaPage, Vec<u8>)>> {
        let expected_idx = self.pages_read as u32;
        let Some(raw) = self.next_meta_page_raw()? else {
            return Ok(None);
        };
        self.used_typed_pages = true;

        let pg_val = decode(&raw)?;
        let pg = pg_val.as_array()?;
        if pg.len() != 5 || pg[0].as_u64()? != 1 || pg[1].as_u64()? != u64::from(expected_idx) {
            return Err(CoreError::InvalidBundle(
                "BundleMetaPage header or page_idx mismatch".into(),
            ));
        }
        let raw_packs = pg[2].as_array()?;
        let raw_reds = pg[3].as_array()?;
        let raw_rrefs = pg[4].as_array()?;
        if raw_packs.len() > MAX_BUNDLE_META_PAGE_ROWS
            || raw_reds.len() > MAX_BUNDLE_META_PAGE_ROWS
            || raw_rrefs.len() > MAX_BUNDLE_META_PAGE_ROWS
        {
            return Err(CoreError::InvalidBundle(
                "BundleMetaPage column exceeds 65,536-row cap".into(),
            ));
        }

        let filter_repo = self
            .signed_manifest
            .manifest
            .filter_repo
            .as_ref()
            .map(SegmentId::as_str);
        let jlen = self.signed_manifest.manifest.journal_len.get();

        let mut packs = Vec::with_capacity(raw_packs.len());
        for item in raw_packs {
            let pm = CatalogedPackMeta::from_cbor(item)?;
            if let Some(target) = filter_repo {
                if pm.repo_id.as_str() != target {
                    return Err(CoreError::InvalidBundle(format!(
                        "BundleMetaPage active pack discloses foreign repo {:?}",
                        pm.repo_id.as_str()
                    )));
                }
            }
            if let Some(ref prev) = self.last_pack_key {
                if pm.physical_key <= *prev {
                    return Err(CoreError::InvalidBundle(
                        "BundleMetaPage active packs not strictly ascending by physical_key".into(),
                    ));
                }
            }
            if !self.seen_meta_keys.insert(pm.physical_key.clone()) {
                return Err(CoreError::InvalidBundle(
                    "duplicate or overlapping active pack key in BundleMetaPage".into(),
                ));
            }
            self.last_pack_key = Some(pm.physical_key.clone());
            packs.push(pm);
        }

        let mut redacted_digests = Vec::with_capacity(raw_reds.len());
        for item in raw_reds {
            let red = RedactedDigestEntry::from_cbor(item)?;
            if red.redacted_at_ordinal.get() >= jlen {
                return Err(CoreError::InvalidBundle(
                    "BundleMetaPage redacted_digests ordinal outside exported prefix".into(),
                ));
            }
            if let Some(target) = filter_repo {
                if red.repo_id.as_str() != target {
                    return Err(CoreError::InvalidBundle(format!(
                        "BundleMetaPage redaction discloses foreign repo {:?}",
                        red.repo_id.as_str()
                    )));
                }
            }
            redacted_digests.push(red);
        }

        let mut retired_refs = Vec::with_capacity(raw_rrefs.len());
        for item in raw_rrefs {
            let rr = RetiredPackRef::from_cbor(item)?;
            if let Some(target) = filter_repo {
                if rr.repo_id.as_str() != target {
                    return Err(CoreError::InvalidBundle(format!(
                        "BundleMetaPage RetiredPackRef discloses foreign repo {:?}",
                        rr.repo_id.as_str()
                    )));
                }
            }
            if !self.seen_meta_keys.insert(rr.physical_key.clone()) {
                return Err(CoreError::InvalidBundle(
                    "duplicate or overlapping RetiredPackRef key in BundleMetaPage".into(),
                ));
            }
            retired_refs.push(rr);
        }

        self.total_meta_packs_seen += packs.len() as u64;
        self.total_meta_reds_seen += redacted_digests.len() as u64;
        self.total_meta_rrefs_seen += retired_refs.len() as u64;

        let total_pages = self.signed_manifest.manifest.meta_page_digests.len();
        if self.pages_read == total_pages {
            let m = &self.signed_manifest.manifest;
            if self.total_meta_packs_seen != m.total_packs.get()
                || self.total_meta_reds_seen != m.total_redactions.get()
                || self.total_meta_rrefs_seen != m.total_retired_refs.get()
            {
                return Err(CoreError::InvalidBundle(
                    "BundleMetaPage row counts disagree with PortableBundleManifest totals".into(),
                ));
            }
        }

        Ok(Some((
            BundleMetaPage {
                page_idx: expected_idx,
                packs,
                redacted_digests,
                retired_refs,
            },
            raw,
        )))
    }

    /// Stream the next `SignedJournalFrame` CBOR bytes (`1..=16 MiB`).
    ///
    /// Fails closed if any `BundleMetaPage`s have not yet been consumed.
    pub fn next_frame(&mut self) -> Result<Option<Vec<u8>>> {
        let total_pages = self.signed_manifest.manifest.meta_page_digests.len();
        if self.pages_read < total_pages {
            return Err(CoreError::InvalidBundle(
                "must consume all BundleMetaPages before streaming frames".into(),
            ));
        }
        let jlen = self.signed_manifest.manifest.journal_len.get();
        if self.frames_read >= jlen {
            return Ok(None);
        }
        let flen = read_u32_be_from(&mut self.reader)? as usize;
        if flen == 0 || flen > MAX_JOURNAL_FRAME_BYTES {
            return Err(CoreError::InvalidBundle(
                "bundle frame length out of bounds (1..=16 MiB)".into(),
            ));
        }
        let mut frame = vec![0u8; flen];
        read_exact_bundle(&mut self.reader, &mut frame)?;
        self.frames_read += 1;
        Ok(Some(frame))
    }

    fn read_pack_header(&mut self) -> Result<Option<(String, u64)>> {
        let total_pages = self.signed_manifest.manifest.meta_page_digests.len();
        if self.pages_read < total_pages {
            return Err(CoreError::InvalidBundle(
                "must consume all BundleMetaPages before streaming packs".into(),
            ));
        }
        let jlen = self.signed_manifest.manifest.journal_len.get();
        if self.frames_read < jlen {
            return Err(CoreError::InvalidBundle(
                "must consume all journal frames before streaming packs".into(),
            ));
        }
        let total_packs = self.signed_manifest.manifest.total_packs.get();
        if self.packs_read >= total_packs {
            return Ok(None);
        }
        let klen = read_u32_be_from(&mut self.reader)? as usize;
        if !(1..=MAX_BUNDLE_PACK_KEY_BYTES).contains(&klen) {
            return Err(CoreError::InvalidBundle(
                "pack key length out of bounds".into(),
            ));
        }
        let mut key_bytes = vec![0u8; klen];
        read_exact_bundle(&mut self.reader, &mut key_bytes)?;
        let key = String::from_utf8(key_bytes)
            .map_err(|_| CoreError::InvalidBundle("pack key not valid UTF-8".into()))?;
        let plen = read_u64_be_from(&mut self.reader)?;
        if plen < WVNPACK_FOOTER_LEN as u64 || plen > MAX_PACK_TOTAL_BYTES {
            return Err(CoreError::InvalidBundle(format!(
                "bundle pack length {plen} outside {WVNPACK_FOOTER_LEN}..={MAX_PACK_TOTAL_BYTES}"
            )));
        }
        Ok(Some((key, plen)))
    }

    /// Stream the next pack into a caller-owned reusable `buf` (bounding RAM to at most 1 pack).
    pub fn next_pack_into(&mut self, buf: &mut Vec<u8>) -> Result<Option<String>> {
        let Some((key, plen)) = self.read_pack_header()? else {
            return Ok(None);
        };
        let plen_usize = usize::try_from(plen)
            .map_err(|_| CoreError::InvalidBundle("pack length exceeds usize".into()))?;
        buf.clear();
        buf.resize(plen_usize, 0);
        read_exact_bundle(&mut self.reader, buf)?;
        self.packs_read += 1;
        Ok(Some(key))
    }

    /// Stream the next pack in 64 KiB chunks directly into `dst` (O(64 KiB) RAM regardless of pack
    /// size up to 148 MiB), checking exact `physical_key` and `pack_size_bytes` against `expected`.
    pub fn stream_copy_next_pack<W: std::io::Write>(
        &mut self,
        expected: &CatalogedPackMeta,
        dst: &mut W,
    ) -> Result<Option<String>> {
        let Some((key, plen)) = self.read_pack_header()? else {
            return Ok(None);
        };
        if key != expected.physical_key {
            return Err(CoreError::InvalidBundle(format!(
                "streamed pack key {key:?} != expected {:?}",
                expected.physical_key
            )));
        }
        if plen != expected.pack_size_bytes {
            return Err(CoreError::InvalidBundle(format!(
                "streamed pack length {plen} != expected {}",
                expected.pack_size_bytes
            )));
        }
        let mut scratch = [0u8; STREAM_HASH_CHUNK_BYTES];
        let mut rem = plen;
        while rem > 0 {
            let step = usize::try_from(rem.min(STREAM_HASH_CHUNK_BYTES as u64)).expect("<= 64 KiB");
            read_exact_bundle(&mut self.reader, &mut scratch[..step])?;
            dst.write_all(&scratch[..step])
                .map_err(|e| CoreError::InvalidBundle(format!("write spooled pack failed: {e}")))?;
            rem -= step as u64;
        }
        self.packs_read += 1;
        Ok(Some(key))
    }

    /// Stream and cryptographically verify the next pack against its expected `CatalogedPackMeta`
    /// in **O(64 KiB + `.widx`) memory** without buffering the up-to-128 MiB pack payload in RAM.
    ///
    /// Verifies exact `physical_key`, exact byte length, incremental BLAKE3-256 footer checksum,
    /// `PackFooter` geometry, `"wvn-widx-v1\0"` `widx_digest`, and `.widx` binary directory structure.
    /// Returns `(physical_key, PackFooter, raw_widx_bytes)`.
    pub fn stream_verify_next_pack(
        &mut self,
        expected: &CatalogedPackMeta,
    ) -> Result<Option<(String, PackFooter, Vec<u8>)>> {
        let Some((key, plen)) = self.read_pack_header()? else {
            return Ok(None);
        };
        if key != expected.physical_key {
            return Err(CoreError::InvalidBundle(format!(
                "streamed pack key {key:?} != expected {:?}",
                expected.physical_key
            )));
        }
        if plen != expected.pack_size_bytes {
            return Err(CoreError::InvalidBundle(format!(
                "streamed pack length {plen} != expected {}",
                expected.pack_size_bytes
            )));
        }
        let mut hasher = Blake3Hasher::new();
        let mut scratch = vec![0u8; STREAM_HASH_CHUNK_BYTES];
        let mut rem = expected.index_offset;
        while rem > 0 {
            let step = usize::try_from(rem.min(STREAM_HASH_CHUNK_BYTES as u64)).expect("<= 64 KiB");
            read_exact_bundle(&mut self.reader, &mut scratch[..step])?;
            hasher.update(&scratch[..step]);
            rem -= step as u64;
        }
        let idx_len = usize::try_from(expected.index_len)
            .map_err(|_| CoreError::InvalidBundle("index_len exceeds usize".into()))?;
        let mut widx_bytes = vec![0u8; idx_len];
        read_exact_bundle(&mut self.reader, &mut widx_bytes)?;
        hasher.update(&widx_bytes);

        let mut footer_bytes = [0u8; WVNPACK_FOOTER_LEN];
        read_exact_bundle(&mut self.reader, &mut footer_bytes)?;
        let footer = PackFooter::parse(&footer_bytes)?;
        let actual_b3 = hasher.finalize();

        if actual_b3 != footer.pack_blake3_32
            || actual_b3.as_slice() != expected.pack_digest.bytes()
        {
            return Err(CoreError::InvalidPack(format!(
                "streaming BLAKE3-256 checksum mismatch for pack {key:?}"
            )));
        }
        if footer.pack_kind != expected.pack_kind
            || footer.hash_alg != expected.hash_alg
            || footer.entry_count != expected.entry_count
            || footer.index_offset != expected.index_offset
            || footer.index_len != expected.index_len
        {
            return Err(CoreError::InvalidPack(format!(
                "PackFooter fields disagree with CatalogedPackMeta for {key:?}"
            )));
        }
        let actual_widx = domain_digest(expected.hash_alg, domains::WIDX, &widx_bytes);
        if actual_widx != expected.widx_digest {
            return Err(CoreError::InvalidPack(format!(
                "streaming .widx digest mismatch for pack {key:?}"
            )));
        }
        let entries = parse_raw_widx_directory(
            &widx_bytes,
            footer.pack_kind,
            footer.hash_alg,
            Some(footer.entry_count),
        )?;
        let extent: u64 = entries.iter().map(|e| u64::from(e.compressed_len)).sum();
        if extent != footer.index_offset {
            return Err(CoreError::InvalidPack(format!(
                ".widx entries do not cover payload exactly for {key:?}"
            )));
        }
        self.packs_read += 1;
        Ok(Some((key, footer, widx_bytes)))
    }

    /// Assert every page, frame, and pack has been consumed and zero trailing bytes remain at EOF.
    pub fn finish(mut self) -> Result<()> {
        let m = &self.signed_manifest.manifest;
        if self.pages_read != m.meta_page_digests.len() {
            return Err(CoreError::InvalidBundle(
                "unconsumed BundleMetaPages remain in WVNBNDL1 stream".into(),
            ));
        }
        if self.frames_read != m.journal_len.get() {
            return Err(CoreError::InvalidBundle(
                "unconsumed journal frames remain in WVNBNDL1 stream".into(),
            ));
        }
        if self.packs_read != m.total_packs.get() {
            return Err(CoreError::InvalidBundle(
                "unconsumed packs remain in WVNBNDL1 stream".into(),
            ));
        }
        let _ = self.used_typed_pages;
        let mut trailing = [0u8; 1];
        match self.reader.read(&mut trailing) {
            Ok(0) => Ok(()),
            Ok(_) => Err(CoreError::InvalidBundle(
                "trailing bytes after WVNBNDL1 stream".into(),
            )),
            Err(e) => Err(CoreError::InvalidBundle(format!(
                "I/O error checking WVNBNDL1 EOF: {e}"
            ))),
        }
    }
}

/// Decoded `WVNBNDL1` stream sections (convenience in-memory representation for small test bundles;
/// production verification should stream via [`BundleStreamReader`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedBundleStream {
    pub signed_manifest_cbor: Vec<u8>,
    pub meta_pages_cbor: Vec<Vec<u8>>,
    pub frames_cbor: Vec<Vec<u8>>,
    pub packs: Vec<(String, Vec<u8>)>,
}

/// Parse a small `WVNBNDL1` single-file `PortableBundle` byte slice via [`BundleStreamReader`].
pub fn parse_portable_bundle_stream(stream: &[u8]) -> Result<ParsedBundleStream> {
    let mut reader = BundleStreamReader::open(Cursor::new(stream))?;
    let signed_manifest_cbor = reader.signed_manifest_cbor().to_vec();
    let mut meta_pages_cbor = Vec::new();
    while let Some(page) = reader.next_meta_page_raw()? {
        meta_pages_cbor.push(page);
    }
    let mut frames_cbor = Vec::new();
    while let Some(frame) = reader.next_frame()? {
        frames_cbor.push(frame);
    }
    let mut packs = Vec::new();
    let mut buf = Vec::new();
    while let Some(key) = reader.next_pack_into(&mut buf)? {
        packs.push((key, buf.clone()));
    }
    reader.finish()?;
    Ok(ParsedBundleStream {
        signed_manifest_cbor,
        meta_pages_cbor,
        frames_cbor,
        packs,
    })
}

fn read_exact_bundle<R: Read>(reader: &mut R, buf: &mut [u8]) -> Result<()> {
    reader.read_exact(buf).map_err(|e| {
        if e.kind() == std::io::ErrorKind::UnexpectedEof {
            CoreError::InvalidBundle("truncated WVNBNDL1 stream".into())
        } else {
            CoreError::InvalidBundle(format!("I/O error reading WVNBNDL1 stream: {e}"))
        }
    })
}

fn read_u32_be_from<R: Read>(reader: &mut R) -> Result<u32> {
    let mut b = [0u8; 4];
    read_exact_bundle(reader, &mut b)?;
    Ok(u32::from_be_bytes(b))
}

fn read_u64_be_from<R: Read>(reader: &mut R) -> Result<u64> {
    let mut b = [0u8; 8];
    read_exact_bundle(reader, &mut b)?;
    Ok(u64::from_be_bytes(b))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn streamed_inventory_preserves_row_order_and_digests_across_pages() {
        let rows = MAX_BUNDLE_META_PAGE_ROWS;
        let packs = (0..rows + 1).map(|i| CborValue::Uint(i as u64));
        let mut pages = Vec::new();
        visit_bundle_meta_pages(
            packs,
            std::iter::once(CborValue::Uint(9)),
            std::iter::empty(),
            HashAlg::Sha384,
            |bytes, digest| {
                assert_eq!(
                    digest,
                    domain_digest(HashAlg::Sha384, domains::BUNDLE_PAGE, &bytes)
                );
                let page = decode(&bytes)?;
                let columns = page.as_array()?;
                let pack_col = columns[2].as_array()?;
                pages.push((
                    columns[1].as_u64()?,
                    pack_col.len(),
                    pack_col[0].as_u64()?,
                    pack_col.last().unwrap().as_u64()?,
                    columns[3].as_array()?.len(),
                ));
                Ok(())
            },
        )
        .unwrap();
        assert_eq!(
            pages,
            [
                (0, rows, 0, rows as u64 - 1, 1),
                (1, 1, rows as u64, rows as u64, 0)
            ]
        );
    }

    #[test]
    fn greedy_schedule_includes_header_growth_and_fills_later_columns() {
        verify_bundle_meta_page_schedule(&[(0, 0, 0)], &[], &[], &[]).unwrap();
        assert!(verify_bundle_meta_page_schedule(&[], &[], &[], &[]).is_err());
        let mut lengths = vec![1; 24];
        // The 24th row adds one byte to the packs array header.
        lengths[0] = MAX_BUNDLE_META_PAGE_BYTES - 6 - 24;
        verify_bundle_meta_page_schedule(&[(24, 0, 0)], &lengths, &[], &[]).unwrap();
        lengths[0] += 1;
        verify_bundle_meta_page_schedule(&[(23, 0, 0), (1, 0, 0)], &lengths, &[], &[]).unwrap();
        assert!(verify_bundle_meta_page_schedule(&[(24, 0, 0)], &lengths, &[], &[]).is_err());
        let packs = [MAX_BUNDLE_META_PAGE_BYTES - 10, 5];
        verify_bundle_meta_page_schedule(&[(1, 1, 1), (1, 1, 0)], &packs, &[3, 2], &[1]).unwrap();
        assert!(verify_bundle_meta_page_schedule(&[(1, 0, 0)], &[usize::MAX], &[], &[]).is_err());
    }

    #[test]
    fn filtered_inventory_can_exhaust_pages_while_full_inventory_still_fits() {
        // First-page costs from formal/runner/scenario_vectors.py. Dropping
        // one small foreign pack moves a longer pack onto the first page.
        let mut plans = InventoryPlans::default();
        plans.push(Some("other"), 0, 198).unwrap();
        plans.push(Some("a"), 0, 206).unwrap();
        for _ in 1..MAX_BUNDLE_META_PAGE_ROWS {
            plans.push(Some("a"), 0, 209).unwrap();
        }
        for _ in 0..2 * MAX_BUNDLE_META_PAGE_ROWS {
            plans.push(Some("a"), 1, 47).unwrap();
        }
        assert_eq!(plans.full.pages[0].rows, [65_536, 65_536, 0]);
        assert_eq!(plans.filtered["a"].pages[0].rows, [65_536, 65_535, 0]);
        assert_eq!(plans.full.pages.len(), 2);
        assert_eq!(plans.filtered["a"].pages.len(), 3);

        // Synthetic single-page costs preserve that one-page difference up
        // to the real limit without allocating any payloads.
        let cost = MAX_BUNDLE_META_PAGE_BYTES - 8;
        for _ in 2..MAX_BUNDLE_META_PAGES - 1 {
            plans.push(Some("a"), 1, cost).unwrap();
        }
        let err = plans.push(Some("a"), 1, cost).unwrap_err();
        assert_eq!(err.code(), Some("ERR_BUNDLE_META_CAPACITY_EXCEEDED"));
        assert_eq!(plans.full.pages.len(), MAX_BUNDLE_META_PAGES);
    }
}
