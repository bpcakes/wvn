//! Streamed `WVNBNDL1` `PortableBundle` framing and greedy column-order `BundleMetaPage` planner (`PS-WIRE-REL-01`).

use wvn_core::bounds::{
    MAX_BUNDLE_META_PAGE_BYTES, MAX_BUNDLE_META_PAGE_ROWS, MAX_BUNDLE_META_PAGES,
    MAX_JOURNAL_FRAME_BYTES,
};
use wvn_core::cbor::{CborValue, decode, encode};
use wvn_core::crypto::{Digest, HashAlg, domain_digest, domains};
use wvn_core::error::{CoreError, Result};

pub const BUNDLE_MAGIC: &[u8; 8] = b"WVNBNDL1";

/// Exact CBOR unsigned integer header length in bytes (`1`, `2`, `3`, `5`, or `9`).
#[must_use]
pub const fn cbor_uint_hdr_len(n: usize) -> usize {
    if n < 24 {
        1
    } else if n < 256 {
        2
    } else if n < 65_536 {
        3
    } else if n < (1usize << 32) {
        5
    } else {
        9
    }
}

/// Greedy column-order `BundleMetaPage` partitioner (`InventoryPlan.measured`, `PS-WIRE-REL-01`).
///
/// Packs strictly ascending by `physical_key`, followed by `redacted_digests` and `retired_refs`
/// in chronological journal order; fills each page `0..P-1` up to `65,536` rows/column and
/// `MAX_BUNDLE_META_PAGE_BYTES = 16 MiB` CBOR/page across `1..=65,536` pages.
pub fn partition_bundle_meta_pages(
    packs: &[CborValue],
    redacted: &[CborValue],
    retired_refs: &[CborValue],
    hash_alg: HashAlg,
) -> Result<Vec<(Vec<u8>, Digest)>> {
    if packs.is_empty() && redacted.is_empty() && retired_refs.is_empty() {
        let page = CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Uint(0),
            CborValue::Array(Vec::new()),
            CborValue::Array(Vec::new()),
            CborValue::Array(Vec::new()),
        ]);
        let bytes = encode(&page)?;
        let dig = domain_digest(hash_alg, domains::BUNDLE_PAGE, &bytes);
        return Ok(vec![(bytes, dig)]);
    }

    let p_lens: Vec<usize> = packs
        .iter()
        .map(|x| Ok(encode(x)?.len()))
        .collect::<Result<_>>()?;
    let r_lens: Vec<usize> = redacted
        .iter()
        .map(|x| Ok(encode(x)?.len()))
        .collect::<Result<_>>()?;
    let t_lens: Vec<usize> = retired_refs
        .iter()
        .map(|x| Ok(encode(x)?.len()))
        .collect::<Result<_>>()?;

    let mut pi = 0usize;
    let mut ri = 0usize;
    let mut ti = 0usize;
    let mut pages = Vec::new();

    while pi < packs.len() || ri < redacted.len() || ti < retired_refs.len() {
        let page_idx = pages.len();
        if page_idx >= MAX_BUNDLE_META_PAGES {
            return Err(CoreError::protocol(
                "ERR_BUNDLE_META_CAPACITY_EXCEEDED",
                "BundleMetaPage schedule exceeds 65,536 pages",
            ));
        }
        // Page CBOR overhead: outer 5-item array header (1) + uint(1) (1) + page_idx uint header.
        let fixed_hdr = 2 + cbor_uint_hdr_len(page_idx);
        let mut p_cnt = 0usize;
        let mut p_bytes = 0usize;
        let mut r_cnt = 0usize;
        let mut r_bytes = 0usize;
        let mut t_cnt = 0usize;
        let mut t_bytes = 0usize;

        let total_size = |pc: usize, pb: usize, rc: usize, rb: usize, tc: usize, tb: usize| {
            fixed_hdr
                + cbor_uint_hdr_len(pc)
                + pb
                + cbor_uint_hdr_len(rc)
                + rb
                + cbor_uint_hdr_len(tc)
                + tb
        };

        while pi + p_cnt < packs.len() && p_cnt < MAX_BUNDLE_META_PAGE_ROWS {
            let next_sz = total_size(
                p_cnt + 1,
                p_bytes + p_lens[pi + p_cnt],
                r_cnt,
                r_bytes,
                t_cnt,
                t_bytes,
            );
            if next_sz > MAX_BUNDLE_META_PAGE_BYTES {
                break;
            }
            p_bytes += p_lens[pi + p_cnt];
            p_cnt += 1;
        }
        while ri + r_cnt < redacted.len() && r_cnt < MAX_BUNDLE_META_PAGE_ROWS {
            let next_sz = total_size(
                p_cnt,
                p_bytes,
                r_cnt + 1,
                r_bytes + r_lens[ri + r_cnt],
                t_cnt,
                t_bytes,
            );
            if next_sz > MAX_BUNDLE_META_PAGE_BYTES {
                break;
            }
            r_bytes += r_lens[ri + r_cnt];
            r_cnt += 1;
        }
        while ti + t_cnt < retired_refs.len() && t_cnt < MAX_BUNDLE_META_PAGE_ROWS {
            let next_sz = total_size(
                p_cnt,
                p_bytes,
                r_cnt,
                r_bytes,
                t_cnt + 1,
                t_bytes + t_lens[ti + t_cnt],
            );
            if next_sz > MAX_BUNDLE_META_PAGE_BYTES {
                break;
            }
            t_bytes += t_lens[ti + t_cnt];
            t_cnt += 1;
        }

        if p_cnt == 0 && r_cnt == 0 && t_cnt == 0 {
            return Err(CoreError::protocol(
                "ERR_BUNDLE_META_CAPACITY_EXCEEDED",
                "single BundleMetaPage row exceeds 16 MiB page cap",
            ));
        }

        let page_cbor = encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Uint(page_idx as u64),
            CborValue::Array(packs[pi..pi + p_cnt].to_vec()),
            CborValue::Array(redacted[ri..ri + r_cnt].to_vec()),
            CborValue::Array(retired_refs[ti..ti + t_cnt].to_vec()),
        ]))?;
        if page_cbor.len() > MAX_BUNDLE_META_PAGE_BYTES {
            return Err(CoreError::protocol(
                "ERR_BUNDLE_META_CAPACITY_EXCEEDED",
                "encoded BundleMetaPage exceeded 16 MiB cap",
            ));
        }
        let dig = domain_digest(hash_alg, domains::BUNDLE_PAGE, &page_cbor);
        pages.push((page_cbor, dig));
        pi += p_cnt;
        ri += r_cnt;
        ti += t_cnt;
    }

    Ok(pages)
}

/// Decoded `WVNBNDL1` stream sections (ready for `wvn-kernel` verification).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedBundleStream {
    pub signed_manifest_cbor: Vec<u8>,
    pub meta_pages_cbor: Vec<Vec<u8>>,
    pub frames_cbor: Vec<Vec<u8>>,
    pub packs: Vec<(String, Vec<u8>)>,
}

/// Parse a streamed `WVNBNDL1` single-file `PortableBundle` byte slice (`PS-WIRE-REL-01`).
pub fn parse_portable_bundle_stream(stream: &[u8]) -> Result<ParsedBundleStream> {
    if stream.len() < 12 || &stream[0..8] != BUNDLE_MAGIC {
        return Err(CoreError::InvalidBundle("missing WVNBNDL1 magic".into()));
    }
    let mut pos = 8usize;
    let manifest_len = read_u32_be(stream, &mut pos)? as usize;
    if manifest_len == 0 || manifest_len > MAX_BUNDLE_META_PAGE_BYTES {
        return Err(CoreError::InvalidBundle(
            "invalid signed_manifest length".into(),
        ));
    }
    let signed_manifest_cbor = read_slice(stream, &mut pos, manifest_len)?.to_vec();

    // Parse manifest counts (`journal_len`, `total_packs`, `meta_page_digests.len()`).
    let sm = decode(&signed_manifest_cbor)?;
    let sm_arr = sm.as_array()?;
    if sm_arr.len() != 3 {
        return Err(CoreError::InvalidBundle(
            "SignedPortableBundleManifest must have 3 fields".into(),
        ));
    }
    let m_val = decode(sm_arr[0].as_bytes()?)?;
    let m_arr = m_val.as_array()?;
    if m_arr.len() != 10 || m_arr[0].as_u64()? != 1 {
        return Err(CoreError::InvalidBundle(
            "PortableBundleManifest must be 10-field v1 array".into(),
        ));
    }
    let journal_len = usize::try_from(m_arr[4].as_u64()?)
        .map_err(|_| CoreError::InvalidBundle("journal_len exceeds usize".into()))?;
    let total_packs = usize::try_from(m_arr[6].as_u64()?)
        .map_err(|_| CoreError::InvalidBundle("total_packs exceeds usize".into()))?;
    let page_digests = m_arr[9].as_array()?;
    if page_digests.is_empty() || page_digests.len() > MAX_BUNDLE_META_PAGES {
        return Err(CoreError::InvalidBundle(
            "meta_page_digests count out of bounds".into(),
        ));
    }

    let mut meta_pages_cbor = Vec::with_capacity(page_digests.len());
    for expected_dig_val in page_digests {
        let expected_dig = Digest::from_cbor(expected_dig_val)?;
        let plen = read_u32_be(stream, &mut pos)? as usize;
        if plen == 0 || plen > MAX_BUNDLE_META_PAGE_BYTES {
            return Err(CoreError::InvalidBundle(
                "BundleMetaPage length out of bounds".into(),
            ));
        }
        let page_bytes = read_slice(stream, &mut pos, plen)?.to_vec();
        let actual_dig = domain_digest(expected_dig.alg(), domains::BUNDLE_PAGE, &page_bytes);
        if actual_dig != expected_dig {
            return Err(CoreError::InvalidBundle(
                "BundleMetaPage digest mismatch".into(),
            ));
        }
        meta_pages_cbor.push(page_bytes);
    }

    let mut frames_cbor = Vec::with_capacity(journal_len.min(1024));
    for _ in 0..journal_len {
        let flen = read_u32_be(stream, &mut pos)? as usize;
        if flen == 0 || flen > MAX_JOURNAL_FRAME_BYTES {
            return Err(CoreError::InvalidBundle(
                "bundle frame exceeds 16 MiB cap".into(),
            ));
        }
        frames_cbor.push(read_slice(stream, &mut pos, flen)?.to_vec());
    }

    let mut packs = Vec::with_capacity(total_packs.min(1024));
    for _ in 0..total_packs {
        let klen = read_u32_be(stream, &mut pos)? as usize;
        if !(1..=512).contains(&klen) {
            return Err(CoreError::InvalidBundle(
                "pack key length out of bounds".into(),
            ));
        }
        let key_bytes = read_slice(stream, &mut pos, klen)?;
        let key = core::str::from_utf8(key_bytes)
            .map_err(|_| CoreError::InvalidBundle("pack key not valid UTF-8".into()))?
            .to_owned();
        let plen = usize::try_from(read_u64_be(stream, &mut pos)?)
            .map_err(|_| CoreError::InvalidBundle("pack length exceeds usize".into()))?;
        let pack_bytes = read_slice(stream, &mut pos, plen)?.to_vec();
        packs.push((key, pack_bytes));
    }

    if pos != stream.len() {
        return Err(CoreError::InvalidBundle(format!(
            "trailing {} bytes after WVNBNDL1 stream",
            stream.len() - pos
        )));
    }

    Ok(ParsedBundleStream {
        signed_manifest_cbor,
        meta_pages_cbor,
        frames_cbor,
        packs,
    })
}

fn read_u32_be(data: &[u8], pos: &mut usize) -> Result<u32> {
    let s = read_slice(data, pos, 4)?;
    Ok(u32::from_be_bytes([s[0], s[1], s[2], s[3]]))
}

fn read_u64_be(data: &[u8], pos: &mut usize) -> Result<u64> {
    let s = read_slice(data, pos, 8)?;
    Ok(u64::from_be_bytes([
        s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
    ]))
}

fn read_slice<'a>(data: &'a [u8], pos: &mut usize, len: usize) -> Result<&'a [u8]> {
    let end = pos
        .checked_add(len)
        .ok_or_else(|| CoreError::InvalidBundle("stream offset overflow".into()))?;
    if end > data.len() {
        return Err(CoreError::InvalidBundle("truncated WVNBNDL1 stream".into()));
    }
    let out = &data[*pos..end];
    *pos = end;
    Ok(out)
}
