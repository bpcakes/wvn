//! Normative 1 MiB Normalized FastCDC 2020 chunker and `ChunkManifest` codec (`PS-WIRE-PACK-03`).

use std::sync::OnceLock;

use wvn_core::bounds::{
    FASTCDC_MAX, FASTCDC_MIN, FASTCDC_NORMAL, MAX_MANIFEST_CHUNKS, WHOLE_BLOB_MAX_BYTES,
};
use wvn_core::cbor::{CborValue, decode, encode};
use wvn_core::crypto::{Digest, HashAlg, blake3_xof, digest_bytes, domain_digest, domains};
use wvn_core::error::{CoreError, Result};

/// Small mask (`21` one-bits) for positions `< FASTCDC_NORMAL`.
pub const MASK_S: u64 = 0x003F_D90F_0353_0000;

/// Large mask (`18` one-bits) for positions `>= FASTCDC_NORMAL`.
pub const MASK_L: u64 = 0x0007_D90F_0353_0000;

static GEAR_TABLE: OnceLock<[u64; 256]> = OnceLock::new();

/// Derive and cache the 256-entry gear table from `BLAKE3_XOF("wvn-fastcdc-gear-v1\0" || byte)`.
#[must_use]
pub fn gear_table() -> &'static [u64; 256] {
    GEAR_TABLE.get_or_init(|| {
        let mut table = [0u64; 256];
        let mut pre = [0u8; 21];
        pre[..20].copy_from_slice(domains::FASTCDC_GEAR);
        for (b, slot) in table.iter_mut().enumerate() {
            pre[20] = b as u8;
            let xof = blake3_xof(&pre, 32);
            *slot = u64::from_le_bytes([
                xof[0], xof[1], xof[2], xof[3], xof[4], xof[5], xof[6], xof[7],
            ]);
        }
        table
    })
}

/// Partition `buf` into canonical FastCDC `(start, end)` half-open byte intervals.
#[must_use]
pub fn fastcdc_cut(buf: &[u8]) -> Vec<(usize, usize)> {
    let gear = gear_table();
    let mut out = Vec::new();
    let mut pos = 0usize;
    let n = buf.len();
    while pos < n {
        let rem = n - pos;
        if rem <= FASTCDC_MIN {
            out.push((pos, n));
            break;
        }
        let lim = rem.min(FASTCDC_MAX);
        let norm = rem.min(FASTCDC_NORMAL);
        let mut fp = 0u64;
        let mut cut = lim;
        for i in 0..lim {
            fp = fp.wrapping_shl(1).wrapping_add(gear[buf[pos + i] as usize]);
            let clen = i + 1;
            if clen < FASTCDC_MIN {
                continue;
            }
            let mask = if clen < norm { MASK_S } else { MASK_L };
            if (fp & mask) == 0 {
                cut = clen;
                break;
            }
        }
        out.push((pos, pos + cut));
        pos += cut;
    }
    out
}

/// Incremental `O(1)`-memory streaming normalized FastCDC 2020 boundary splitter (`PS-WIRE-PACK-03`).
///
/// Produces the exact same chunk length sequence as [`fastcdc_cut`] without joining chunks into a
/// contiguous full-blob buffer.
#[derive(Debug, Clone, Default)]
pub struct FastCdcSplitter {
    cur_len: usize,
    fp: u64,
}

impl FastCdcSplitter {
    #[must_use]
    pub const fn new() -> Self {
        Self { cur_len: 0, fp: 0 }
    }

    /// Feed the next slice of blob bytes, pushing every emitted canonical chunk length into `out_lens`.
    pub fn feed(&mut self, data: &[u8], out_lens: &mut Vec<usize>) {
        let gear = gear_table();
        for &b in data {
            self.fp = self.fp.wrapping_shl(1).wrapping_add(gear[b as usize]);
            self.cur_len += 1;
            if self.cur_len < FASTCDC_MIN {
                continue;
            }
            let mask = if self.cur_len < FASTCDC_NORMAL {
                MASK_S
            } else {
                MASK_L
            };
            if self.cur_len == FASTCDC_MAX || (self.fp & mask) == 0 {
                out_lens.push(self.cur_len);
                self.cur_len = 0;
                self.fp = 0;
            }
        }
    }

    /// Flush any final trailing chunk length (`> 0`) at EOF.
    pub fn finish(self, out_lens: &mut Vec<usize>) {
        if self.cur_len > 0 {
            out_lens.push(self.cur_len);
        }
    }
}

/// `ChunkManifest = [1, whole_blob_id: Digest, total_size_bytes: u64, chunks: [[chunk_id: Digest, chunk_len: u32]; 1..16384]]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChunkManifest {
    pub whole_blob_id: Digest,
    pub total_size_bytes: u64,
    pub chunks: Vec<(Digest, u32)>,
}

/// A `(ChunkManifest, Vec<(chunk_digest, chunk_bytes)>)` pair returned by [`ChunkManifest::from_bytes`].
pub type ChunkedBlob<'a> = (ChunkManifest, Vec<(Digest, &'a [u8])>);

impl ChunkManifest {
    /// Build a canonical `ChunkManifest` and its chunk slices from bytes `> 256 KiB`.
    pub fn from_bytes(alg: HashAlg, raw: &[u8]) -> Result<ChunkedBlob<'_>> {
        if raw.len() <= WHOLE_BLOB_MAX_BYTES {
            return Err(CoreError::InvalidPack(
                "ChunkManifest requires blob size > 262,144 B".into(),
            ));
        }
        let cuts = fastcdc_cut(raw);
        if cuts.is_empty() || cuts.len() > MAX_MANIFEST_CHUNKS {
            return Err(CoreError::protocol(
                "ERR_BLOB_TOO_MANY_CHUNKS",
                format!(
                    "chunk count {} outside 1..={MAX_MANIFEST_CHUNKS}",
                    cuts.len()
                ),
            ));
        }
        let whole_blob_id = digest_bytes(alg, raw);
        let mut chunks_meta = Vec::with_capacity(cuts.len());
        let mut chunks_data = Vec::with_capacity(cuts.len());
        for (start, end) in cuts {
            let slice = &raw[start..end];
            let cid = digest_bytes(alg, slice);
            let clen = u32::try_from(slice.len())
                .map_err(|_| CoreError::InvalidPack("chunk length exceeds u32".into()))?;
            chunks_meta.push((cid.clone(), clen));
            chunks_data.push((cid, slice));
        }
        Ok((
            Self {
                whole_blob_id,
                total_size_bytes: raw.len() as u64,
                chunks: chunks_meta,
            },
            chunks_data,
        ))
    }

    pub fn to_cbor_bytes(&self) -> Result<Vec<u8>> {
        let chunks_cbor = self
            .chunks
            .iter()
            .map(|(d, len)| CborValue::Array(vec![d.to_cbor(), CborValue::Uint(u64::from(*len))]))
            .collect();
        let val = CborValue::Array(vec![
            CborValue::Uint(1),
            self.whole_blob_id.to_cbor(),
            CborValue::Uint(self.total_size_bytes),
            CborValue::Array(chunks_cbor),
        ]);
        encode(&val)
    }

    /// Compute canonical `ManifestId = Digest(alg, "wvn-chunk-manifest-v1\0" || encode(self))`.
    pub fn manifest_id(&self) -> Result<Digest> {
        let cbor = self.to_cbor_bytes()?;
        Ok(domain_digest(
            self.whole_blob_id.alg(),
            domains::CHUNK_MANIFEST,
            &cbor,
        ))
    }

    pub fn from_cbor_bytes(raw: &[u8]) -> Result<Self> {
        let val = decode(raw)?;
        let arr = val.as_array()?;
        if arr.len() != 4 || arr[0].as_u64()? != 1 {
            return Err(CoreError::InvalidPack(
                "ChunkManifest must be 4-field v1 array".into(),
            ));
        }
        let whole_blob_id = Digest::from_cbor(&arr[1])?;
        let total_size_bytes = arr[2].as_u64()?;
        if total_size_bytes <= WHOLE_BLOB_MAX_BYTES as u64 {
            return Err(CoreError::InvalidPack(
                "ChunkManifest total_size_bytes must be > 262,144".into(),
            ));
        }
        let chunk_arr = arr[3].as_array()?;
        if chunk_arr.is_empty() || chunk_arr.len() > MAX_MANIFEST_CHUNKS {
            return Err(CoreError::protocol(
                "ERR_BLOB_TOO_MANY_CHUNKS",
                format!("chunk count {} invalid", chunk_arr.len()),
            ));
        }
        let mut chunks = Vec::with_capacity(chunk_arr.len());
        let mut sum = 0u64;
        for (i, item) in chunk_arr.iter().enumerate() {
            let pair = item.as_array()?;
            if pair.len() != 2 {
                return Err(CoreError::InvalidPack(
                    "malformed ChunkManifest chunk pair".into(),
                ));
            }
            let cid = Digest::from_cbor(&pair[0])?;
            if cid.alg() != whole_blob_id.alg() {
                return Err(CoreError::InvalidPack(
                    "chunk digest HashAlg mismatch".into(),
                ));
            }
            let clen_u64 = pair[1].as_u64()?;
            let min = if i + 1 == chunk_arr.len() {
                1
            } else {
                FASTCDC_MIN
            };
            if !(min as u64..=FASTCDC_MAX as u64).contains(&clen_u64) {
                return Err(CoreError::InvalidPack(
                    "ChunkManifest chunk_len out of bounds".into(),
                ));
            }
            sum = sum
                .checked_add(clen_u64)
                .ok_or_else(|| CoreError::InvalidPack("ChunkManifest size sum overflow".into()))?;
            chunks.push((cid, clen_u64 as u32));
        }
        if sum != total_size_bytes {
            return Err(CoreError::InvalidPack(
                "ChunkManifest sum(chunk_len) != total_size_bytes".into(),
            ));
        }
        Ok(Self {
            whole_blob_id,
            total_size_bytes,
            chunks,
        })
    }
}
