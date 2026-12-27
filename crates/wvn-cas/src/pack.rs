//! `WVNPACK1` immutable pack format, binary `.widx` directory (`kinds 1..=16`), `RetiredWidx`,
//! RFC 8878 zstd header verification, and `LocalPackStore` `a-p` nibble path encoding (`PS-WIRE-PACK-01..02`, `PS-WIRE-DEL-01`).

use std::collections::BTreeMap;
use std::io::{Read, Seek, SeekFrom};

use wvn_core::bounds::{MAX_PACK_ENTRIES, MAX_PACK_PAYLOAD_BYTES, PositiveSqlInt};
use wvn_core::cbor::decode as cbor_decode;
use wvn_core::crypto::{
    Blake3Hasher, Digest, HashAlg, blake3_hash, digest_bytes, domain_digest, domains, hex_encode,
};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{FixedUlid, SegmentId, decode_fixed_ulid};

pub const WVNPACK_MAGIC: &[u8; 8] = b"WVNPACK1";
pub const WVNPACK_FOOTER_LEN: usize = 64;
pub const WIDX_FANOUT_BYTES: usize = 1024;
pub const WIDX_RECORD_BYTES: usize = 17;

/// Maximum legal total `WVNPACK1` byte length (`128 MiB payload + 21,234,688 B .widx + 64 B footer`, `CorePack.total`).
pub const MAX_PACK_TOTAL_BYTES: u64 = 155_452_480;

/// Members up to this uncompressed size must be stored raw (`PS-WIRE-PACK-01`).
const RAW_ONLY_MAX_BYTES: u32 = 64;

/// Maximum RFC 8878 zstd `Window_Size` permitted in `WVNPACK1` frames (`8 MiB`, `CoreEnvelope.zipped`).
pub const ZSTD_MAX_WINDOW_BYTES: u64 = 8 * 1024 * 1024;

/// Pack kind discriminant (`1 = TreePack`, `2 = DataPack`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum PackKind {
    TreePack = 1,
    DataPack = 2,
}

impl PackKind {
    pub fn from_u8(v: u8) -> Result<Self> {
        match v {
            1 => Ok(Self::TreePack),
            2 => Ok(Self::DataPack),
            _ => Err(CoreError::InvalidPack(format!("unknown PackKind {v}"))),
        }
    }

    #[must_use]
    pub const fn subdir(self) -> &'static str {
        match self {
            Self::TreePack => "trees",
            Self::DataPack => "data",
        }
    }

    #[must_use]
    pub const fn extension(self) -> &'static str {
        match self {
            Self::TreePack => ".wtpack",
            Self::DataPack => ".wdpack",
        }
    }
}

/// Normative member kind discriminants (`1..=16`, `PS-WIRE-PACK-01`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum MemberKind {
    Tree = 1,
    ChunkManifest = 2,
    WholeBlob = 3,
    FastCdcChunk = 4,
    RawDict0 = 5,
    RevisionHeader = 6,
    IntentRecord = 7,
    SignedJobSettlement = 8,
    SignedReceipt = 9,
    ScopeManifest = 10,
    CheckSpec = 11,
    EnvFingerprint = 12,
    PolicyConfig = 13,
    ScopeManifestPage = 14,
    FileChangePage = 15,
    RetiredWidx = 16,
}

impl MemberKind {
    pub fn from_u8(v: u8) -> Result<Self> {
        match v {
            1 => Ok(Self::Tree),
            2 => Ok(Self::ChunkManifest),
            3 => Ok(Self::WholeBlob),
            4 => Ok(Self::FastCdcChunk),
            5 => Ok(Self::RawDict0),
            6 => Ok(Self::RevisionHeader),
            7 => Ok(Self::IntentRecord),
            8 => Ok(Self::SignedJobSettlement),
            9 => Ok(Self::SignedReceipt),
            10 => Ok(Self::ScopeManifest),
            11 => Ok(Self::CheckSpec),
            12 => Ok(Self::EnvFingerprint),
            13 => Ok(Self::PolicyConfig),
            14 => Ok(Self::ScopeManifestPage),
            15 => Ok(Self::FileChangePage),
            16 => Ok(Self::RetiredWidx),
            _ => Err(CoreError::InvalidPack(format!(
                "unknown pack member kind {v}"
            ))),
        }
    }

    /// Which `PackKind` is permitted to carry this member kind (`DataPack = {3, 4, 5}`, `TreePack = rest`).
    #[must_use]
    pub const fn pack_kind(self) -> PackKind {
        match self {
            Self::WholeBlob | Self::FastCdcChunk | Self::RawDict0 => PackKind::DataPack,
            _ => PackKind::TreePack,
        }
    }

    /// Minimum uncompressed byte length for this member kind (`CorePack.rowAt`).
    #[must_use]
    pub const fn min_uncompressed_bytes(self) -> u32 {
        match self {
            Self::FastCdcChunk => 1,
            _ => 0,
        }
    }

    /// Maximum uncompressed byte length for this member kind (`PS-WIRE-PACK-01`).
    #[must_use]
    pub const fn max_uncompressed_bytes(self) -> u32 {
        match self {
            Self::Tree | Self::RevisionHeader => 52_428_800,
            Self::ScopeManifestPage | Self::FileChangePage => 33_554_432,
            Self::RetiredWidx => 25_165_824,
            Self::WholeBlob => 262_144,
            Self::RawDict0 => 65_536,
            Self::ChunkManifest
            | Self::FastCdcChunk
            | Self::IntentRecord
            | Self::SignedJobSettlement
            | Self::SignedReceipt
            | Self::ScopeManifest
            | Self::CheckSpec
            | Self::EnvFingerprint
            | Self::PolicyConfig => 4_194_304,
        }
    }
}

/// Parsed 64-byte `WVNPACK1` pack footer (`PS-WIRE-PACK-02`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackFooter {
    pub pack_kind: PackKind,
    pub version: u8,
    pub hash_alg: HashAlg,
    pub entry_count: u32,
    pub index_offset: u64,
    pub index_len: u64,
    pub pack_blake3_32: [u8; 32],
}

impl PackFooter {
    pub fn parse(bytes: &[u8]) -> Result<Self> {
        if bytes.len() != WVNPACK_FOOTER_LEN {
            return Err(CoreError::InvalidPack(
                "WVNPACK1 footer must be exactly 64 bytes".into(),
            ));
        }
        if &bytes[0..8] != WVNPACK_MAGIC {
            return Err(CoreError::InvalidPack("bad WVNPACK1 magic".into()));
        }
        let pack_kind = PackKind::from_u8(bytes[8])?;
        let version = bytes[9];
        if version != 1 {
            return Err(CoreError::InvalidPack(format!(
                "unsupported WVNPACK1 version {version}"
            )));
        }
        let hash_alg = HashAlg::from_u8(bytes[10])?;
        if bytes[11] != 0 {
            return Err(CoreError::InvalidPack(
                "nonzero reserved byte in WVNPACK1 footer".into(),
            ));
        }
        let entry_count = u32::from_le_bytes([bytes[12], bytes[13], bytes[14], bytes[15]]);
        if !(1..=MAX_PACK_ENTRIES as u32).contains(&entry_count) {
            return Err(CoreError::InvalidPack(format!(
                "WVNPACK1 entry_count {entry_count} outside 1..={MAX_PACK_ENTRIES}"
            )));
        }
        let index_offset = u64::from_le_bytes([
            bytes[16], bytes[17], bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23],
        ]);
        let index_len = u64::from_le_bytes([
            bytes[24], bytes[25], bytes[26], bytes[27], bytes[28], bytes[29], bytes[30], bytes[31],
        ]);
        let mut pack_blake3_32 = [0u8; 32];
        pack_blake3_32.copy_from_slice(&bytes[32..64]);
        Ok(Self {
            pack_kind,
            version,
            hash_alg,
            entry_count,
            index_offset,
            index_len,
            pack_blake3_32,
        })
    }

    #[must_use]
    pub fn to_bytes(&self) -> [u8; WVNPACK_FOOTER_LEN] {
        let mut out = [0u8; WVNPACK_FOOTER_LEN];
        out[0..8].copy_from_slice(WVNPACK_MAGIC);
        out[8] = self.pack_kind as u8;
        out[9] = self.version;
        out[10] = self.hash_alg as u8;
        out[11] = 0;
        out[12..16].copy_from_slice(&self.entry_count.to_le_bytes());
        out[16..24].copy_from_slice(&self.index_offset.to_le_bytes());
        out[24..32].copy_from_slice(&self.index_len.to_le_bytes());
        out[32..64].copy_from_slice(&self.pack_blake3_32);
        out
    }
}

/// One validated row in a `.widx` or `RetiredWidx` (`kind = 16`) binary directory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WidxEntry {
    pub member_id: Vec<u8>,
    pub offset: u64,
    pub compressed_len: u32,
    pub uncompressed_len: u32,
    pub kind: MemberKind,
}

impl WidxEntry {
    fn frame<'a>(&self, payload: &'a [u8]) -> Result<&'a [u8]> {
        let start = usize::try_from(self.offset)
            .map_err(|_| CoreError::InvalidPack("member offset exceeds usize".into()))?;
        payload
            .get(start..)
            .and_then(|tail| tail.get(..self.compressed_len as usize))
            .ok_or_else(|| CoreError::InvalidPack("member extends beyond pack payload".into()))
    }
}

/// Validate a raw binary `.widx` directory (`PS-WIRE-PACK-02` & `RetiredWidx` `kind = 16`).
pub fn parse_raw_widx_directory(
    widx: &[u8],
    pack_kind: PackKind,
    hash_alg: HashAlg,
    expected_count: Option<u32>,
) -> Result<Vec<WidxEntry>> {
    parse_directory(widx, pack_kind, hash_alg, expected_count).map(|(entries, _)| entries)
}

// A standalone RetiredWidx has no footer. A live pack must also match the returned extent.
fn parse_directory(
    widx: &[u8],
    pack_kind: PackKind,
    hash_alg: HashAlg,
    expected_count: Option<u32>,
) -> Result<(Vec<WidxEntry>, u64)> {
    if widx.len() < WIDX_FANOUT_BYTES {
        return Err(CoreError::InvalidPack(
            ".widx shorter than 1024-byte fanout".into(),
        ));
    }
    let id_w = hash_alg.width();
    let mut fanout = [0u32; 256];
    let mut prev = 0u32;
    for (i, slot) in fanout.iter_mut().enumerate() {
        let base = 4 * i;
        let val = u32::from_le_bytes([widx[base], widx[base + 1], widx[base + 2], widx[base + 3]]);
        if i > 0 && val < prev {
            return Err(CoreError::InvalidPack("non-monotonic .widx fanout".into()));
        }
        *slot = val;
        prev = val;
    }
    let cnt = fanout[255];
    if !(1..=MAX_PACK_ENTRIES as u32).contains(&cnt) {
        return Err(CoreError::InvalidPack(format!("invalid .widx count {cnt}")));
    }
    if let Some(exp) = expected_count {
        if cnt != exp {
            return Err(CoreError::InvalidPack(format!(
                ".widx count {cnt} != expected {exp}"
            )));
        }
    }
    let cnt_usize = cnt as usize;
    let expected_len = WIDX_FANOUT_BYTES
        .checked_add(
            (id_w + WIDX_RECORD_BYTES)
                .checked_mul(cnt_usize)
                .ok_or_else(|| CoreError::InvalidPack(".widx size overflow".into()))?,
        )
        .ok_or_else(|| CoreError::InvalidPack(".widx size overflow".into()))?;
    if widx.len() != expected_len {
        return Err(CoreError::InvalidPack(format!(
            ".widx byte length {} != expected {expected_len}",
            widx.len()
        )));
    }
    let rec_base = WIDX_FANOUT_BYTES + cnt_usize * id_w;
    let mut entries = Vec::with_capacity(cnt_usize);
    let mut cursor = 0u64;
    for i in 0..cnt_usize {
        let mid = &widx[WIDX_FANOUT_BYTES + i * id_w..WIDX_FANOUT_BYTES + (i + 1) * id_w];
        if i > 0 {
            let prev = &widx[WIDX_FANOUT_BYTES + (i - 1) * id_w..WIDX_FANOUT_BYTES + i * id_w];
            if mid <= prev {
                return Err(CoreError::InvalidPack(
                    ".widx member_ids not strictly ascending".into(),
                ));
            }
        }
        let b0 = mid[0] as usize;
        let lo = if b0 == 0 { 0 } else { fanout[b0 - 1] as usize };
        let hi = fanout[b0] as usize;
        if !(lo <= i && i < hi) {
            return Err(CoreError::InvalidPack(
                ".widx fanout bucket disagrees with member_id first byte".into(),
            ));
        }
        let rb = rec_base + i * WIDX_RECORD_BYTES;
        let offset = u64::from_le_bytes([
            widx[rb],
            widx[rb + 1],
            widx[rb + 2],
            widx[rb + 3],
            widx[rb + 4],
            widx[rb + 5],
            widx[rb + 6],
            widx[rb + 7],
        ]);
        let compressed_len =
            u32::from_le_bytes([widx[rb + 8], widx[rb + 9], widx[rb + 10], widx[rb + 11]]);
        let uncompressed_len =
            u32::from_le_bytes([widx[rb + 12], widx[rb + 13], widx[rb + 14], widx[rb + 15]]);
        let kind = MemberKind::from_u8(widx[rb + 16])?;
        if offset != cursor
            || kind.pack_kind() != pack_kind
            || compressed_len < 3
            || uncompressed_len < kind.min_uncompressed_bytes()
            || uncompressed_len > kind.max_uncompressed_bytes()
        {
            return Err(CoreError::InvalidPack(
                "invalid record offset, kind, or size in .widx directory".into(),
            ));
        }
        cursor = cursor
            .checked_add(u64::from(compressed_len))
            .ok_or_else(|| CoreError::InvalidPack(".widx payload offset overflow".into()))?;
        entries.push(WidxEntry {
            member_id: mid.to_vec(),
            offset,
            compressed_len,
            uncompressed_len,
            kind,
        });
    }
    if cursor > MAX_PACK_PAYLOAD_BYTES as u64 {
        return Err(CoreError::InvalidPack(
            ".widx total compressed payload exceeds 128 MiB".into(),
        ));
    }
    Ok((entries, cursor))
}

/// Sans-IO RFC 8878 `zstd` decompression boundary (injected when decoding `0x01`/`0x03` frames).
pub trait ZstdCodec {
    fn decompress(
        &self,
        frame: &[u8],
        expected_uncompressed_len: usize,
        raw_dict: Option<&[u8]>,
    ) -> Result<Vec<u8>>;
}

/// Verify strict RFC 8878 zstd single-frame header (`<= 8 MiB` effective window, explicit `Frame_Content_Size`,
/// `>= 3` trailing bytes for the first block header per `ZstdHeader.parse` & `CoreEnvelope.zipped`).
pub fn verify_rfc8878_header(zbytes: &[u8], expected_ulen: usize) -> Result<()> {
    if zbytes.len() < 6 || &zbytes[0..4] != b"\x28\xb5\x2f\xfd" {
        return Err(CoreError::InvalidPack("invalid RFC 8878 zstd magic".into()));
    }
    let fhd = zbytes[4];
    let fcs_flag = (fhd >> 6) & 0x03;
    let single_segment = (fhd >> 5) & 0x01;
    let reserved = (fhd >> 3) & 0x01;
    let dict_id_flag = fhd & 0x03;
    if reserved != 0 {
        return Err(CoreError::InvalidPack(
            "reserved bit set in zstd Frame_Header_Descriptor".into(),
        ));
    }
    let mut pos = 5usize;
    if single_segment == 0 {
        let win_byte = zbytes[pos];
        pos += 1;
        let exponent = u64::from(win_byte >> 3);
        let mantissa = u64::from(win_byte & 0x07);
        let win_base = 1u64 << (10 + exponent);
        let win_size = win_base + (win_base >> 3) * mantissa;
        if win_size > ZSTD_MAX_WINDOW_BYTES {
            return Err(CoreError::InvalidPack(format!(
                "zstd Window_Size {win_size} exceeds 8 MiB cap"
            )));
        }
    }
    let did_len = [0usize, 1, 2, 4][dict_id_flag as usize];
    pos += did_len;
    let (fcs_len, fcs_bias): (usize, u64) = match fcs_flag {
        0 => {
            if single_segment == 0 {
                return Err(CoreError::InvalidPack(
                    "explicit Frame_Content_Size required in WVNPACK1 zstd frame".into(),
                ));
            }
            (1, 0)
        }
        1 => (2, 256),
        2 => (4, 0),
        _ => {
            return Err(CoreError::InvalidPack(
                "64-bit FCS_Field_Size_Flag=3 exceeds WVNPACK1 frame caps".into(),
            ));
        }
    };
    if pos + fcs_len + 3 > zbytes.len() {
        return Err(CoreError::InvalidPack(
            "truncated zstd frame header or missing block header".into(),
        ));
    }
    let mut fcs_val = 0u64;
    for i in 0..fcs_len {
        fcs_val |= u64::from(zbytes[pos + i]) << (8 * i);
    }
    fcs_val += fcs_bias;
    if fcs_val != expected_ulen as u64 {
        return Err(CoreError::InvalidPack(format!(
            "zstd Frame_Content_Size {fcs_val} != uncompressed_len {expected_ulen}"
        )));
    }
    if single_segment != 0 && fcs_val > ZSTD_MAX_WINDOW_BYTES {
        return Err(CoreError::InvalidPack(format!(
            "zstd single-segment Frame_Content_Size {fcs_val} exceeds 8 MiB Window_Size cap"
        )));
    }
    Ok(())
}

/// Verify both the RFC 8878 frame header (`verify_rfc8878_header`) AND exact single-frame block
/// boundaries up to EOF (rejecting concatenated multi-frame streams or trailing garbage bytes).
pub fn verify_rfc8878_single_frame_exact(zbytes: &[u8], expected_ulen: usize) -> Result<()> {
    verify_rfc8878_header(zbytes, expected_ulen)?;
    let fhd = zbytes[4];
    let fcs_flag = (fhd >> 6) & 0x03;
    let single_segment = (fhd >> 5) & 0x01;
    let content_checksum = (fhd >> 2) & 0x01;
    let dict_id_flag = fhd & 0x03;

    let mut pos = 5usize;
    if single_segment == 0 {
        pos += 1;
    }
    pos += [0usize, 1, 2, 4][dict_id_flag as usize];
    pos += match fcs_flag {
        0 => 1,
        1 => 2,
        2 => 4,
        _ => unreachable!("verify_rfc8878_header rejects fcs_flag == 3"),
    };

    const MAX_ZSTD_BLOCK_SIZE: usize = 128 * 1024;
    loop {
        if pos + 3 > zbytes.len() {
            return Err(CoreError::InvalidPack(
                "truncated zstd block header in WVNPACK1 frame".into(),
            ));
        }
        let bh = u32::from(zbytes[pos])
            | (u32::from(zbytes[pos + 1]) << 8)
            | (u32::from(zbytes[pos + 2]) << 16);
        pos += 3;
        let last_block = (bh & 1) != 0;
        let block_type = (bh >> 1) & 3;
        let block_size = (bh >> 3) as usize;
        if block_size > MAX_ZSTD_BLOCK_SIZE {
            return Err(CoreError::InvalidPack(
                "zstd block exceeds RFC 8878 128 KiB maximum block size".into(),
            ));
        }
        let body_bytes = match block_type {
            0 | 2 => block_size,
            1 => 1,
            _ => {
                return Err(CoreError::InvalidPack(
                    "reserved RFC 8878 zstd block type 3".into(),
                ));
            }
        };
        pos = pos
            .checked_add(body_bytes)
            .filter(|&end| end <= zbytes.len())
            .ok_or_else(|| CoreError::InvalidPack("truncated zstd block body".into()))?;
        if last_block {
            break;
        }
    }
    if content_checksum != 0 {
        pos = pos
            .checked_add(4)
            .filter(|&end| end <= zbytes.len())
            .ok_or_else(|| {
                CoreError::InvalidPack("truncated zstd 4-byte content checksum".into())
            })?;
    }
    if pos != zbytes.len() {
        return Err(CoreError::InvalidPack(
            "non-single-frame or trailing bytes in WVNPACK1 zstd payload".into(),
        ));
    }
    Ok(())
}

/// Parsed `WVNPACK1` member frame envelope (`PS-WIRE-PACK-01`, `CoreEnvelope.Envelope`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PackFrameEnvelope<'a> {
    pub flags: u8,
    pub dict_id: Option<&'a [u8]>,
    pub data: &'a [u8],
}

/// Validate a single `WVNPACK1` member frame envelope independently of zstd payload decompression
/// (`PS-WIRE-PACK-01`, `CoreEnvelope.parse`).
pub fn parse_pack_frame_envelope(
    pack_kind: PackKind,
    hash_alg: HashAlg,
    kind: MemberKind,
    uncompressed_len: u32,
    frame: &[u8],
) -> Result<PackFrameEnvelope<'_>> {
    if kind.pack_kind() != pack_kind
        || frame.len() < 3
        || frame.len() > MAX_PACK_PAYLOAD_BYTES
        || uncompressed_len < kind.min_uncompressed_bytes()
        || uncompressed_len > kind.max_uncompressed_bytes()
    {
        return Err(CoreError::InvalidPack(
            "WVNPACK1 member kind or size out of bounds".into(),
        ));
    }
    if frame[0] != 1 || frame[2] != kind as u8 {
        return Err(CoreError::InvalidPack(
            "WVNPACK1 frame header version/kind mismatch".into(),
        ));
    }
    let flags = frame[1];
    let data = &frame[3..];
    if flags == 0x00 {
        if data.len() != uncompressed_len as usize {
            return Err(CoreError::InvalidPack(
                "raw WVNPACK1 frame length does not match uncompressed_len".into(),
            ));
        }
        return Ok(PackFrameEnvelope {
            flags: 0x00,
            dict_id: None,
            data,
        });
    }
    // Compression is allowed only where it pays: never on RawDict0, never on <= 64 B members, and
    // everything after the 3-byte frame header (including any dictionary ID) must strictly shrink.
    if kind == MemberKind::RawDict0
        || uncompressed_len <= RAW_ONLY_MAX_BYTES
        || data.len() >= uncompressed_len as usize
    {
        return Err(CoreError::InvalidPack(format!(
            "{kind:?} member of {uncompressed_len} B must use uncompressed flags=0x00"
        )));
    }
    match flags {
        0x01 => {
            verify_rfc8878_header(data, uncompressed_len as usize)?;
            Ok(PackFrameEnvelope {
                flags: 0x01,
                dict_id: None,
                data,
            })
        }
        0x03 => {
            let id_w = hash_alg.width();
            if data.len() <= id_w {
                return Err(CoreError::InvalidPack(
                    "truncated flags=0x03 dict frame".into(),
                ));
            }
            let (dict_id, zbytes) = data.split_at(id_w);
            verify_rfc8878_header(zbytes, uncompressed_len as usize)?;
            Ok(PackFrameEnvelope {
                flags: 0x03,
                dict_id: Some(dict_id),
                data: zbytes,
            })
        }
        fl => Err(CoreError::InvalidPack(format!(
            "unsupported WVNPACK1 frame flags 0x{fl:02x}"
        ))),
    }
}

/// Build an uncompressed (`flags = 0x00`) `WVNPACK1` pack and return `(pack_bytes, footer, physical_key, widx_digest)`.
pub fn build_raw_pack(
    repo_id: &SegmentId,
    pack_kind: PackKind,
    hash_alg: HashAlg,
    ulid: &FixedUlid,
    members: &[(Digest, MemberKind, &[u8])],
) -> Result<(Vec<u8>, PackFooter, String, Digest)> {
    let (ep, seq) = ulid.decode_epoch_seq()?;
    if PositiveSqlInt::new(ep).is_err() || seq < 1 {
        return Err(CoreError::InvalidPack(
            "pack incarnation_ulid must encode 1 <= epoch < i64::MAX and seq >= 1".into(),
        ));
    }
    if members.is_empty() || members.len() > MAX_PACK_ENTRIES {
        return Err(CoreError::InvalidPack(
            "pack member count out of bounds".into(),
        ));
    }
    let mut sorted: Vec<(&Digest, MemberKind, &[u8])> =
        members.iter().map(|(d, k, b)| (d, *k, *b)).collect();
    sorted.sort_by(|a, b| a.0.bytes().cmp(b.0.bytes()));
    for w in sorted.windows(2) {
        if w[0].0.bytes() == w[1].0.bytes() {
            return Err(CoreError::InvalidPack("duplicate member_id in pack".into()));
        }
    }
    let mut payload = Vec::new();
    let mut recs: Vec<(&[u8], u64, u32, u32, MemberKind)> = Vec::with_capacity(sorted.len());
    for (dig, kind, raw) in &sorted {
        if dig.alg() != hash_alg || kind.pack_kind() != pack_kind {
            return Err(CoreError::InvalidPack(
                "member digest HashAlg or PackKind mismatch".into(),
            ));
        }
        if raw.len() < kind.min_uncompressed_bytes() as usize
            || raw.len() > kind.max_uncompressed_bytes() as usize
        {
            return Err(CoreError::InvalidPack(
                "member size outside kind uncompressed bounds".into(),
            ));
        }
        let off = payload.len() as u64;
        payload.push(1); // frame_ver
        payload.push(0x00); // uncompressed
        payload.push(*kind as u8);
        payload.extend_from_slice(raw);
        let frame_len = (3 + raw.len()) as u32;
        recs.push((dig.bytes(), off, frame_len, raw.len() as u32, *kind));
    }
    if payload.len() > MAX_PACK_PAYLOAD_BYTES {
        return Err(CoreError::InvalidPack(
            "pack payload exceeds 128 MiB".into(),
        ));
    }
    let idx_off = payload.len() as u64;
    let mut widx =
        Vec::with_capacity(WIDX_FANOUT_BYTES + recs.len() * (hash_alg.width() + WIDX_RECORD_BYTES));
    let mut c = 0u32;
    for b in 0..=255u8 {
        while (c as usize) < recs.len() && recs[c as usize].0[0] <= b {
            c += 1;
        }
        widx.extend_from_slice(&c.to_le_bytes());
    }
    for (mid, _, _, _, _) in &recs {
        widx.extend_from_slice(mid);
    }
    for (_, off, clen, ulen, kind) in &recs {
        widx.extend_from_slice(&off.to_le_bytes());
        widx.extend_from_slice(&clen.to_le_bytes());
        widx.extend_from_slice(&ulen.to_le_bytes());
        widx.push(*kind as u8);
    }
    let widx_digest = domain_digest(hash_alg, domains::WIDX, &widx);
    let mut full = Vec::with_capacity(payload.len() + widx.len() + WVNPACK_FOOTER_LEN);
    full.extend_from_slice(&payload);
    full.extend_from_slice(&widx);
    let p_b3 = blake3_hash(&full);
    let footer = PackFooter {
        pack_kind,
        version: 1,
        hash_alg,
        entry_count: recs.len() as u32,
        index_offset: idx_off,
        index_len: widx.len() as u64,
        pack_blake3_32: p_b3,
    };
    full.extend_from_slice(&footer.to_bytes());
    let key = format!(
        "packs/{}/{}/{}-{}{}",
        repo_id.as_str(),
        pack_kind.subdir(),
        hex_encode(&p_b3),
        ulid.as_str(),
        pack_kind.extension()
    );
    Ok((full, footer, key, widx_digest))
}

/// Map of `(member_id_bytes, MemberKind) -> uncompressed_payload_bytes` decoded from a `WVNPACK1` pack.
pub type PackMemberMap = BTreeMap<(Vec<u8>, MemberKind), Vec<u8>>;

/// Decoded `(PackFooter, widx_digest, PackMemberMap)` returned by [`parse_and_verify_pack`].
pub type VerifiedPack = (PackFooter, Digest, PackMemberMap);

/// Recompute a member's content ID from its uncompressed bytes (`PS-WIRE-PACK-01`).
///
/// `DataPack` members are addressed by the raw digest of their bytes, `TreePack` records by their
/// domain-separated digest. Settlements and receipts are addressed by the signed inner payload.
fn member_content_id(kind: MemberKind, hash_alg: HashAlg, body: &[u8]) -> Result<Digest> {
    let domain = match kind {
        MemberKind::WholeBlob | MemberKind::FastCdcChunk | MemberKind::RawDict0 => {
            return Ok(digest_bytes(hash_alg, body));
        }
        MemberKind::SignedJobSettlement | MemberKind::SignedReceipt => {
            let outer = cbor_decode(body)?;
            let [payload, _sig] = outer.as_array()? else {
                return Err(CoreError::InvalidPack(
                    "signed settlement/receipt must be [payload, signature]".into(),
                ));
            };
            let domain = if kind == MemberKind::SignedReceipt {
                domains::RECEIPT
            } else {
                domains::SETTLEMENT
            };
            return Ok(domain_digest(hash_alg, domain, payload.as_bytes()?));
        }
        MemberKind::RetiredWidx => {
            // The retired pack may have been of either kind.
            parse_raw_widx_directory(body, PackKind::TreePack, hash_alg, None)
                .or_else(|_| parse_raw_widx_directory(body, PackKind::DataPack, hash_alg, None))?;
            return Ok(domain_digest(hash_alg, domains::WIDX, body));
        }
        MemberKind::Tree => domains::TREE,
        MemberKind::ChunkManifest => domains::CHUNK_MANIFEST,
        MemberKind::RevisionHeader => domains::REV,
        MemberKind::IntentRecord => domains::INTENT,
        MemberKind::ScopeManifest => domains::SCOPE,
        MemberKind::CheckSpec => domains::CHECK_SPEC,
        MemberKind::EnvFingerprint => domains::ENV_FP,
        MemberKind::PolicyConfig => domains::POLICY,
        MemberKind::ScopeManifestPage => domains::SCOPE_PAGE,
        MemberKind::FileChangePage => domains::FC_PAGE,
    };
    cbor_decode(body)?;
    Ok(domain_digest(hash_alg, domain, body))
}

/// Enforce pack-level repository ownership isolation (`PS-WIRE-REL-01`) on `RevisionHeader` (`6`),
/// `SignedJobSettlement` (`8`), and `SignedReceipt` (`9`) members during pack ingestion so even
/// unreferenced pack records cannot smuggle foreign-repository disclosures.
pub fn verify_member_repo_ownership(
    kind: MemberKind,
    body: &[u8],
    expected_repo_id: &str,
) -> Result<()> {
    match kind {
        MemberKind::RevisionHeader => {
            let val = cbor_decode(body)?;
            let arr = val.as_array()?;
            let repo = arr
                .get(1)
                .ok_or_else(|| {
                    CoreError::InvalidPack("TreePack RevisionHeader missing repo_id".into())
                })?
                .as_text()?;
            if repo != expected_repo_id {
                return Err(CoreError::InvalidPack(format!(
                    "TreePack RevisionHeader (kind=6) discloses foreign repo_id {repo:?} != {expected_repo_id:?}"
                )));
            }
        }
        MemberKind::SignedJobSettlement => {
            let outer = cbor_decode(body)?;
            let [payload_val, _sig] = outer.as_array()? else {
                return Err(CoreError::InvalidPack(
                    "TreePack SignedJobSettlement must be [payload, sig]".into(),
                ));
            };
            let spay = cbor_decode(payload_val.as_bytes()?)?;
            let sa = spay.as_array()?;
            let origin_repo = sa
                .get(1)
                .and_then(|v| v.as_array().ok())
                .and_then(|a| a.first())
                .ok_or_else(|| {
                    CoreError::InvalidPack(
                        "TreePack SignedJobSettlement missing origin.repo_id".into(),
                    )
                })?
                .as_text()?;
            if origin_repo != expected_repo_id {
                return Err(CoreError::InvalidPack(format!(
                    "TreePack SignedJobSettlement (kind=8) discloses foreign repo_id {origin_repo:?} != {expected_repo_id:?}"
                )));
            }
            let lease_inputs = sa.get(2).and_then(|v| v.as_array().ok()).ok_or_else(|| {
                CoreError::InvalidPack("TreePack SignedJobSettlement missing lease_inputs".into())
            })?;
            let qt_val = lease_inputs.get(7).ok_or_else(|| {
                CoreError::InvalidPack(
                    "TreePack SignedJobSettlement lease_inputs missing queue_target slot".into(),
                )
            })?;
            if !qt_val.is_null() {
                let qt_repo = qt_val
                    .as_array()?
                    .first()
                    .ok_or_else(|| {
                        CoreError::InvalidPack(
                            "TreePack SignedJobSettlement QueueTarget missing repo_id".into(),
                        )
                    })?
                    .as_text()?;
                if qt_repo != expected_repo_id {
                    return Err(CoreError::InvalidPack(format!(
                        "TreePack SignedJobSettlement (kind=8) QueueTarget discloses foreign repo_id {qt_repo:?} != {expected_repo_id:?}"
                    )));
                }
            }
        }
        MemberKind::SignedReceipt => {
            let outer = cbor_decode(body)?;
            let [payload_val, _sig] = outer.as_array()? else {
                return Err(CoreError::InvalidPack(
                    "TreePack SignedReceipt must be [payload, sig]".into(),
                ));
            };
            let rpay = cbor_decode(payload_val.as_bytes()?)?;
            let ra = rpay.as_array()?;
            let repo = ra
                .get(1)
                .ok_or_else(|| {
                    CoreError::InvalidPack("TreePack SignedReceipt missing repo_id".into())
                })?
                .as_text()?;
            if repo != expected_repo_id {
                return Err(CoreError::InvalidPack(format!(
                    "TreePack SignedReceipt (kind=9) discloses foreign repo_id {repo:?} != {expected_repo_id:?}"
                )));
            }
        }
        _ => {}
    }
    Ok(())
}

fn verify_member_content(entry: &WidxEntry, hash_alg: HashAlg, body: &[u8]) -> Result<()> {
    if body.len() != entry.uncompressed_len as usize {
        return Err(CoreError::InvalidPack(format!(
            "{:?} member is {} B, .widx declares {}",
            entry.kind,
            body.len(),
            entry.uncompressed_len
        )));
    }
    if member_content_id(entry.kind, hash_alg, body)?.bytes() != entry.member_id {
        return Err(CoreError::InvalidPack(format!(
            "{:?} member bytes do not match member_id {}",
            entry.kind,
            hex_encode(&entry.member_id)
        )));
    }
    Ok(())
}

/// Verify a `WVNPACK1` pack's footer checksum and `.widx` directory, decode its raw (`0x00`) or
/// zstd-compressed (`0x01`/`0x03`) members, and check every member's bytes against its `member_id`.
pub fn parse_and_verify_pack(
    raw: &[u8],
    codec: Option<&dyn ZstdCodec>,
    known_dicts: &BTreeMap<Vec<u8>, Vec<u8>>,
) -> Result<VerifiedPack> {
    if raw.len() < WVNPACK_FOOTER_LEN {
        return Err(CoreError::InvalidPack(
            "pack shorter than 64-byte footer".into(),
        ));
    }
    let footer = PackFooter::parse(&raw[raw.len() - WVNPACK_FOOTER_LEN..])?;
    let pre = &raw[..raw.len() - WVNPACK_FOOTER_LEN];
    if blake3_hash(pre) != footer.pack_blake3_32 {
        return Err(CoreError::InvalidPack(
            "pack BLAKE3-256 footer checksum mismatch".into(),
        ));
    }
    let idx_off = usize::try_from(footer.index_offset)
        .map_err(|_| CoreError::InvalidPack("index_offset exceeds usize".into()))?;
    let idx_len = usize::try_from(footer.index_len)
        .map_err(|_| CoreError::InvalidPack("index_len exceeds usize".into()))?;
    if idx_off > MAX_PACK_PAYLOAD_BYTES || idx_off > pre.len() || pre.len() - idx_off != idx_len {
        return Err(CoreError::InvalidPack("pack index bounds mismatch".into()));
    }
    let (payload, widx_bytes) = pre.split_at(idx_off);
    let (entries, extent) = parse_directory(
        widx_bytes,
        footer.pack_kind,
        footer.hash_alg,
        Some(footer.entry_count),
    )?;
    if extent != footer.index_offset {
        return Err(CoreError::InvalidPack(
            ".widx entries must cover the pack payload exactly".into(),
        ));
    }
    let widx_digest = domain_digest(footer.hash_alg, domains::WIDX, widx_bytes);

    // First pass: load any inline RawDict0 (`kind = 5`, `flags = 0x00`).
    let mut local_dicts: BTreeMap<Vec<u8>, Vec<u8>> = known_dicts.clone();
    for e in &entries {
        if e.kind == MemberKind::RawDict0 {
            let frame = e.frame(payload)?;
            if frame.len() < 3 || frame[0] != 1 || frame[1] != 0x00 || frame[2] != 5 {
                return Err(CoreError::InvalidPack(
                    "RawDict0 must use uncompressed flags=0x00".into(),
                ));
            }
            let body = frame[3..].to_vec();
            verify_member_content(e, footer.hash_alg, &body)?;
            local_dicts.insert(e.member_id.clone(), body);
        }
    }

    let mut out = BTreeMap::new();
    for e in entries {
        let frame = e.frame(payload)?;
        let env = parse_pack_frame_envelope(
            footer.pack_kind,
            footer.hash_alg,
            e.kind,
            e.uncompressed_len,
            frame,
        )?;
        let body = match env.flags {
            0x00 => env.data.to_vec(),
            0x01 => {
                let c = codec.ok_or_else(|| {
                    CoreError::InvalidPack("ZstdCodec required to decode flags=0x01 frame".into())
                })?;
                c.decompress(env.data, e.uncompressed_len as usize, None)?
            }
            0x03 => {
                let did = env.dict_id.expect("flags=0x03 envelope includes dict_id");
                let dict_bytes = local_dicts.get(did).ok_or_else(|| {
                    CoreError::InvalidPack("missing RawDict0 for flags=0x03 frame".into())
                })?;
                let c = codec.ok_or_else(|| {
                    CoreError::InvalidPack("ZstdCodec required to decode flags=0x03 frame".into())
                })?;
                c.decompress(env.data, e.uncompressed_len as usize, Some(dict_bytes))?
            }
            _ => unreachable!("parse_pack_frame_envelope only returns 0x00, 0x01, or 0x03"),
        };
        verify_member_content(&e, footer.hash_alg, &body)?;
        out.insert((e.member_id, e.kind), body);
    }

    Ok((footer, widx_digest, out))
}

/// Validate canonical pack physical key and extract `(ulid, writer_epoch, per_epoch_pack_seq)`.
pub fn parse_pack_physical_key(
    pkey: &str,
    repo_id: &str,
    pack_kind: PackKind,
    pack_blake3_32: &[u8; 32],
) -> Result<(String, u64, u64)> {
    let prefix = format!(
        "packs/{}/{}/{}-",
        repo_id,
        pack_kind.subdir(),
        hex_encode(pack_blake3_32)
    );
    let ext = pack_kind.extension();
    if !(pkey.starts_with(&prefix) && pkey.ends_with(ext)) {
        return Err(CoreError::InvalidPack(format!(
            "canonical physical pack key mismatch: {pkey:?}"
        )));
    }
    let ulid = &pkey[prefix.len()..pkey.len() - ext.len()];
    let (ep, seq) = decode_fixed_ulid(ulid)?;
    if PositiveSqlInt::new(ep).is_err() || seq < 1 {
        return Err(CoreError::InvalidPack(format!(
            "pack incarnation_ulid must encode (1 <= epoch < i64::MAX, seq >= 1), got ({ep}, {seq})"
        )));
    }
    Ok((ulid.to_owned(), ep, seq))
}

/// Validate a canonical pack physical key without a known `pack_blake3_32` (for `RetiredPackRef`).
///
/// Extracts `(pack_blake3_32, ulid, writer_epoch, per_epoch_pack_seq)`.
pub fn parse_pack_physical_key_any_digest(
    pkey: &str,
    repo_id: &str,
    pack_kind: PackKind,
) -> Result<([u8; 32], String, u64, u64)> {
    let prefix = format!("packs/{}/{}/", repo_id, pack_kind.subdir());
    let ext = pack_kind.extension();
    if !(pkey.starts_with(&prefix) && pkey.ends_with(ext)) {
        return Err(CoreError::InvalidPack(format!(
            "canonical physical pack key mismatch: {pkey:?}"
        )));
    }
    let stem = &pkey[prefix.len()..pkey.len() - ext.len()];
    // `<64 lower-hex chars>-<26 Crockford ULID>`
    if stem.len() != 64 + 1 + 26 || stem.as_bytes()[64] != b'-' {
        return Err(CoreError::InvalidPack(format!(
            "malformed pack key stem: {pkey:?}"
        )));
    }
    let hex_part = &stem[..64];
    if !hex_part
        .bytes()
        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    {
        return Err(CoreError::InvalidPack(format!(
            "pack key digest must be lowercase hex: {pkey:?}"
        )));
    }
    let raw = wvn_core::crypto::hex_decode(hex_part)?;
    let mut b3 = [0u8; 32];
    b3.copy_from_slice(&raw);
    let ulid = &stem[65..];
    let (ep, seq) = decode_fixed_ulid(ulid)?;
    if PositiveSqlInt::new(ep).is_err() || seq < 1 {
        return Err(CoreError::InvalidPack(format!(
            "pack incarnation_ulid must encode (1 <= epoch < i64::MAX, seq >= 1), got ({ep}, {seq})"
        )));
    }
    Ok((b3, ulid.to_owned(), ep, seq))
}

/// Stream-verify a seekable `WVNPACK1` pack (such as an on-disk `std::fs::File`) in
/// **O(64 KiB + `.widx`) memory** without loading the compressed pack payload into RAM.
///
/// Verifies the 64-byte footer geometry, incremental BLAKE3-256 checksum over the entire pack,
/// `"wvn-widx-v1\0"` `widx_digest`, and `.widx` binary directory structure & exact payload coverage.
/// Returns `(PackFooter, widx_digest, parsed_widx_entries)`.
pub fn verify_pack_seek_streaming<R: Read + Seek>(
    mut reader: R,
) -> Result<(PackFooter, Digest, Vec<WidxEntry>)> {
    let total_len = reader
        .seek(SeekFrom::End(0))
        .map_err(|e| CoreError::InvalidPack(format!("seek pack end failed: {e}")))?;
    if total_len < WVNPACK_FOOTER_LEN as u64 || total_len > MAX_PACK_TOTAL_BYTES {
        return Err(CoreError::InvalidPack(format!(
            "pack size {total_len} outside {WVNPACK_FOOTER_LEN}..={MAX_PACK_TOTAL_BYTES}"
        )));
    }
    reader
        .seek(SeekFrom::Start(total_len - WVNPACK_FOOTER_LEN as u64))
        .map_err(|e| CoreError::InvalidPack(format!("seek pack footer failed: {e}")))?;
    let mut footer_bytes = [0u8; WVNPACK_FOOTER_LEN];
    reader
        .read_exact(&mut footer_bytes)
        .map_err(|e| CoreError::InvalidPack(format!("read pack footer failed: {e}")))?;
    let footer = PackFooter::parse(&footer_bytes)?;
    let expected_total = footer
        .index_offset
        .checked_add(footer.index_len)
        .and_then(|s| s.checked_add(WVNPACK_FOOTER_LEN as u64))
        .ok_or_else(|| CoreError::InvalidPack("pack footer geometry overflow".into()))?;
    if footer.index_offset > MAX_PACK_PAYLOAD_BYTES as u64 || expected_total != total_len {
        return Err(CoreError::InvalidPack(
            "pack footer offset/index_len disagree with file size".into(),
        ));
    }

    reader
        .seek(SeekFrom::Start(0))
        .map_err(|e| CoreError::InvalidPack(format!("seek pack start failed: {e}")))?;
    let mut hasher = Blake3Hasher::new();
    let mut scratch = vec![0u8; 65_536];
    let mut rem = footer.index_offset;
    while rem > 0 {
        let step = usize::try_from(rem.min(65_536)).expect("<= 64 KiB");
        reader
            .read_exact(&mut scratch[..step])
            .map_err(|e| CoreError::InvalidPack(format!("read pack payload failed: {e}")))?;
        hasher.update(&scratch[..step]);
        rem -= step as u64;
    }

    let idx_len = usize::try_from(footer.index_len)
        .map_err(|_| CoreError::InvalidPack("index_len exceeds usize".into()))?;
    let mut widx_bytes = vec![0u8; idx_len];
    reader
        .read_exact(&mut widx_bytes)
        .map_err(|e| CoreError::InvalidPack(format!("read pack .widx failed: {e}")))?;
    hasher.update(&widx_bytes);

    if hasher.finalize() != footer.pack_blake3_32 {
        return Err(CoreError::InvalidPack(
            "streaming pack BLAKE3-256 checksum mismatch".into(),
        ));
    }
    let (entries, extent) = parse_directory(
        &widx_bytes,
        footer.pack_kind,
        footer.hash_alg,
        Some(footer.entry_count),
    )?;
    if extent != footer.index_offset {
        return Err(CoreError::InvalidPack(
            ".widx entries must cover pack payload exactly".into(),
        ));
    }
    let widx_digest = domain_digest(footer.hash_alg, domains::WIDX, &widx_bytes);
    Ok((footer, widx_digest, entries))
}

/// Read, decode, and content-verify a single `.widx`-indexed member from a seekable `WVNPACK1` pack.
pub fn read_verified_member_seek<R: Read + Seek>(
    reader: &mut R,
    footer: &PackFooter,
    entry: &WidxEntry,
    codec: Option<&dyn ZstdCodec>,
    known_dicts: &BTreeMap<Vec<u8>, Vec<u8>>,
) -> Result<Vec<u8>> {
    read_verified_member_seek_for_repo(reader, footer, entry, codec, known_dicts, None)
}

/// Read, decode, content-verify, and (when `expected_repo_id` is `Some`) enforce repository
/// ownership isolation (`PS-WIRE-REL-01`) on a `.widx`-indexed pack member.
pub fn read_verified_member_seek_for_repo<R: Read + Seek>(
    reader: &mut R,
    footer: &PackFooter,
    entry: &WidxEntry,
    codec: Option<&dyn ZstdCodec>,
    known_dicts: &BTreeMap<Vec<u8>, Vec<u8>>,
    expected_repo_id: Option<&str>,
) -> Result<Vec<u8>> {
    read_verified_member_with_dependency(
        reader,
        footer,
        entry,
        codec,
        known_dicts,
        expected_repo_id,
    )
    .map(|(body, _)| body)
}

/// Return the verified payload and the RawDict0 ID in this physical envelope.
/// The catalog checks the ID against the registering entry's own visibility cut.
pub fn read_verified_member_with_dependency<R: Read + Seek>(
    reader: &mut R,
    footer: &PackFooter,
    entry: &WidxEntry,
    codec: Option<&dyn ZstdCodec>,
    known_dicts: &BTreeMap<Vec<u8>, Vec<u8>>,
    expected_repo_id: Option<&str>,
) -> Result<(Vec<u8>, Option<Vec<u8>>)> {
    reader
        .seek(SeekFrom::Start(entry.offset))
        .map_err(|e| CoreError::InvalidPack(format!("seek pack member failed: {e}")))?;
    let mut frame = vec![0u8; entry.compressed_len as usize];
    reader
        .read_exact(&mut frame)
        .map_err(|e| CoreError::InvalidPack(format!("read pack member failed: {e}")))?;
    let env = parse_pack_frame_envelope(
        footer.pack_kind,
        footer.hash_alg,
        entry.kind,
        entry.uncompressed_len,
        &frame,
    )?;
    let body = match env.flags {
        0x00 => env.data.to_vec(),
        0x01 => {
            let c = codec.ok_or_else(|| {
                CoreError::InvalidPack("ZstdCodec required to decode flags=0x01 frame".into())
            })?;
            c.decompress(env.data, entry.uncompressed_len as usize, None)?
        }
        0x03 => {
            let did = env.dict_id.expect("flags=0x03 envelope includes dict_id");
            let dict_bytes = known_dicts.get(did).ok_or_else(|| {
                CoreError::InvalidPack("missing RawDict0 for flags=0x03 frame".into())
            })?;
            let c = codec.ok_or_else(|| {
                CoreError::InvalidPack("ZstdCodec required to decode flags=0x03 frame".into())
            })?;
            c.decompress(env.data, entry.uncompressed_len as usize, Some(dict_bytes))?
        }
        _ => unreachable!("parse_pack_frame_envelope only returns 0x00, 0x01, or 0x03"),
    };
    verify_member_content(entry, footer.hash_alg, &body)?;
    if let Some(repo) = expected_repo_id {
        verify_member_repo_ownership(entry.kind, &body, repo)?;
    }
    Ok((body, env.dict_id.map(<[u8]>::to_vec)))
}

/// Summary returned by [`verify_pack_full_streaming`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedStreamedPack {
    pub footer: PackFooter,
    pub widx_digest: Digest,
    pub entries: Vec<WidxEntry>,
    pub inline_dicts: BTreeMap<Vec<u8>, Vec<u8>>,
}

/// Full streaming verification of a seekable `WVNPACK1` pack in **O(max single member + `.widx`)** RAM:
/// verifies footer checksum, `.widx` directory, every `RawDict0`, and decompresses + verifies EVERY
/// member's content ID (including `RetiredWidx` inner `.widx` structure).
pub fn verify_pack_full_streaming<R: Read + Seek>(
    reader: &mut R,
    codec: Option<&dyn ZstdCodec>,
    known_dicts: &BTreeMap<Vec<u8>, Vec<u8>>,
) -> Result<VerifiedStreamedPack> {
    let (footer, widx_digest, entries) = verify_pack_seek_streaming(&mut *reader)?;
    let mut inline_dicts: BTreeMap<Vec<u8>, Vec<u8>> = BTreeMap::new();
    let mut merged_dicts: BTreeMap<Vec<u8>, Vec<u8>> = known_dicts.clone();

    // Pass 1: verify and cache inline RawDict0 (`kind = 5`, uncompressed `flags = 0x00`).
    for e in &entries {
        if e.kind == MemberKind::RawDict0 {
            let body = read_verified_member_seek(reader, &footer, e, codec, &merged_dicts)?;
            inline_dicts.insert(e.member_id.clone(), body.clone());
            merged_dicts.insert(e.member_id.clone(), body);
        }
    }
    // Pass 2: verify every remaining member's frame envelope, decompression, and content ID.
    for e in &entries {
        if e.kind == MemberKind::RawDict0 {
            continue;
        }
        let _ = read_verified_member_seek(reader, &footer, e, codec, &merged_dicts)?;
    }

    Ok(VerifiedStreamedPack {
        footer,
        widx_digest,
        entries,
        inline_dicts,
    })
}

/// Bijective `LocalPackStore` `a-p` nibble encoding (`PS-WIRE-DEL-01`, `LocalNames.localName`).
///
/// Maps a `SegmentId` to its two nested directory names `(<high>, <low>)`: the high nibbles of every
/// byte, then the low nibbles, each as `'a'..='p'`. This avoids case-insensitive filesystem collisions,
/// and keeps each name within 128 bytes where one combined name could need 256.
#[must_use]
pub fn encode_local_nibble_segment(seg: &SegmentId) -> (String, String) {
    seg.as_str()
        .bytes()
        .map(|b| ((b'a' + (b >> 4)) as char, (b'a' + (b & 0x0F)) as char))
        .unzip()
}

/// Inverse of [`encode_local_nibble_segment`].
pub fn decode_local_nibble_segment(high: &str, low: &str) -> Result<SegmentId> {
    if high.len() != low.len() {
        return Err(CoreError::InvalidIdentifier(
            "nibble directory names must have equal length".into(),
        ));
    }
    let mut raw = Vec::with_capacity(high.len());
    for (hi, lo) in high.bytes().zip(low.bytes()) {
        if !(b'a'..=b'p').contains(&hi) || !(b'a'..=b'p').contains(&lo) {
            return Err(CoreError::InvalidIdentifier(
                "nibble directory name contains byte outside 'a'..='p'".into(),
            ));
        }
        raw.push(((hi - b'a') << 4) | (lo - b'a'));
    }
    let s = String::from_utf8(raw)
        .map_err(|_| CoreError::InvalidIdentifier("decoded nibble segment not UTF-8".into()))?;
    SegmentId::parse(s)
}
