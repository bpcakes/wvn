//! `PS-CORE-02` pure-Rust `#![forbid(unsafe_code)]` cryptography:
//! - BLAKE3-256 & BLAKE3-XOF (official BLAKE3 specification)
//! - FIPS 180-4 SHA-384 & SHA-512
//! - Self-describing algorithm-tagged `Digest = [HashAlg, bytes]`
//! - `A-PurePQC` `VerifyingKey`, `Signature`, `KeyId`, and `PqcVerifier` trait (zero classical ECC)
//! - Closed 37-entry Ring 0 Domain-Separator Registry.

use crate::cbor::{CborValue, encode};
use crate::error::{CoreError, Result};

/// Closed Ring 0 Domain-Separator Registry (`37` pairwise prefix-free null-terminated ASCII prefixes).
pub mod domains {
    pub const PUBKEY: &[u8] = b"wvn-pubkey-v1\0";
    pub const CAP_TOKEN: &[u8] = b"wvn-cap-token-v1\0";
    pub const TOK_REPO: &[u8] = b"wvn-tok-repo-v1\0";
    pub const OP_SIGN: &[u8] = b"wvn-op-sign-v1\0";
    pub const APPROVAL: &[u8] = b"wvn-approval-v1\0";
    pub const CALLER_AUTH: &[u8] = b"wvn-caller-auth-v1\0";
    pub const MOD_AUTH: &[u8] = b"wvn-mod-auth-v1\0";
    pub const REQ: &[u8] = b"wvn-req-v1\0";
    pub const JSCOPE_GLOBAL: &[u8] = b"wvn-jscope-global-v1\0";
    pub const JSCOPE_REPO: &[u8] = b"wvn-jscope-repo-v1\0";
    pub const JBODY: &[u8] = b"wvn-jbody-v1\0";
    pub const JENTRY: &[u8] = b"wvn-jentry-v1\0";
    pub const JMERKLE: &[u8] = b"wvn-jmerkle-v1\0";
    pub const JFRAME: &[u8] = b"wvn-jframe-v1\0";
    pub const JFRAME_SIG: &[u8] = b"wvn-jframe-sig-v1\0";
    pub const WIDX: &[u8] = b"wvn-widx-v1\0";
    pub const TREE: &[u8] = b"wvn-tree-v1\0";
    pub const CHUNK_MANIFEST: &[u8] = b"wvn-chunk-manifest-v1\0";
    pub const FASTCDC_GEAR: &[u8] = b"wvn-fastcdc-gear-v1\0";
    pub const FC_PAGE: &[u8] = b"wvn-fc-page-v1\0";
    pub const REV: &[u8] = b"wvn-rev-v1\0";
    pub const INTENT: &[u8] = b"wvn-intent-v1\0";
    pub const SKELETON: &[u8] = b"wvn-skeleton-v1\0";
    pub const SCOPE_PAGE: &[u8] = b"wvn-scope-page-v1\0";
    pub const SCOPE: &[u8] = b"wvn-scope-v1\0";
    pub const CHECK_SPEC: &[u8] = b"wvn-check-spec-v1\0";
    pub const ENV_FP: &[u8] = b"wvn-env-fp-v1\0";
    pub const JOB_REQ: &[u8] = b"wvn-job-req-v1\0";
    pub const UPSTREAM_BIND: &[u8] = b"wvn-upstream-bind-v1\0";
    pub const COLAND: &[u8] = b"wvn-coland-v1\0";
    pub const RECEIPT: &[u8] = b"wvn-receipt-v1\0";
    pub const SETTLEMENT: &[u8] = b"wvn-settlement-v1\0";
    pub const RECOVER_JOB: &[u8] = b"wvn-recover-job-v1\0";
    pub const POLICY: &[u8] = b"wvn-policy-v1\0";
    pub const RELEASE: &[u8] = b"wvn-release-v1\0";
    pub const BUNDLE_PAGE: &[u8] = b"wvn-bundle-page-v1\0";
    pub const BUNDLE: &[u8] = b"wvn-bundle-v1\0";

    pub const ALL: [&[u8]; 37] = [
        PUBKEY,
        CAP_TOKEN,
        TOK_REPO,
        OP_SIGN,
        APPROVAL,
        CALLER_AUTH,
        MOD_AUTH,
        REQ,
        JSCOPE_GLOBAL,
        JSCOPE_REPO,
        JBODY,
        JENTRY,
        JMERKLE,
        JFRAME,
        JFRAME_SIG,
        WIDX,
        TREE,
        CHUNK_MANIFEST,
        FASTCDC_GEAR,
        FC_PAGE,
        REV,
        INTENT,
        SKELETON,
        SCOPE_PAGE,
        SCOPE,
        CHECK_SPEC,
        ENV_FP,
        JOB_REQ,
        UPSTREAM_BIND,
        COLAND,
        RECEIPT,
        SETTLEMENT,
        RECOVER_JOB,
        POLICY,
        RELEASE,
        BUNDLE_PAGE,
        BUNDLE,
    ];
}

/// Self-describing hash algorithm discriminant (`PS-CORE-02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum HashAlg {
    Blake3_256 = 1,
    Sha384 = 2,
    Sha512 = 3,
}

impl HashAlg {
    pub fn from_u8(v: u8) -> Result<Self> {
        match v {
            1 => Ok(Self::Blake3_256),
            2 => Ok(Self::Sha384),
            3 => Ok(Self::Sha512),
            _ => Err(CoreError::InvalidDigest(format!("unknown HashAlg {v}"))),
        }
    }

    #[must_use]
    pub const fn width(self) -> usize {
        match self {
            Self::Blake3_256 => 32,
            Self::Sha384 => 48,
            Self::Sha512 => 64,
        }
    }
}

/// Self-describing algorithm-tagged `Digest = [hash_alg: u8(1..3), bytes: bstr]`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Digest {
    alg: HashAlg,
    bytes: Vec<u8>,
}

impl Digest {
    pub fn new(alg: HashAlg, bytes: Vec<u8>) -> Result<Self> {
        if bytes.len() != alg.width() {
            return Err(CoreError::InvalidDigest(format!(
                "digest length {} != expected {} for {:?}",
                bytes.len(),
                alg.width(),
                alg
            )));
        }
        Ok(Self { alg, bytes })
    }

    #[must_use]
    pub const fn alg(&self) -> HashAlg {
        self.alg
    }

    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    #[must_use]
    pub fn to_cbor(&self) -> CborValue {
        CborValue::Array(vec![
            CborValue::Uint(self.alg as u64),
            CborValue::Bytes(self.bytes.clone()),
        ])
    }

    pub fn from_cbor(v: &CborValue) -> Result<Self> {
        let arr = v.as_array()?;
        if arr.len() != 2 {
            return Err(CoreError::InvalidDigest(
                "Digest must be 2-element CBOR array".into(),
            ));
        }
        let alg_u = u8::try_from(arr[0].as_u64()?)
            .map_err(|_| CoreError::InvalidDigest("HashAlg out of u8 range".into()))?;
        let alg = HashAlg::from_u8(alg_u)?;
        Self::new(alg, arr[1].as_bytes()?.to_vec())
    }

    #[must_use]
    pub fn to_hex(&self) -> String {
        hex_encode(&self.bytes)
    }

    pub fn from_hex(alg: HashAlg, hex_str: &str) -> Result<Self> {
        let bytes = hex_decode(hex_str)?;
        Self::new(alg, bytes)
    }
}

/// Compute a raw unprefixed content digest (`BlobId`, `FastCDCChunk`, etc.).
#[must_use]
pub fn digest_bytes(alg: HashAlg, data: &[u8]) -> Digest {
    let bytes = match alg {
        HashAlg::Blake3_256 => blake3_hash(data).to_vec(),
        HashAlg::Sha384 => sha384(data).to_vec(),
        HashAlg::Sha512 => sha512(data).to_vec(),
    };
    Digest { alg, bytes }
}

/// Compute a domain-separated digest `Digest(alg, domain || payload)`.
#[must_use]
pub fn domain_digest(alg: HashAlg, domain: &[u8], payload: &[u8]) -> Digest {
    let mut preimage = Vec::with_capacity(domain.len() + payload.len());
    preimage.extend_from_slice(domain);
    preimage.extend_from_slice(payload);
    digest_bytes(alg, &preimage)
}

/// Compute a domain-separated digest over multiple slices `Digest(alg, domain || s_0 || s_1 || ...)`.
#[must_use]
pub fn domain_digest_parts(alg: HashAlg, domain: &[u8], parts: &[&[u8]]) -> Digest {
    let total: usize = domain.len() + parts.iter().map(|p| p.len()).sum::<usize>();
    let mut preimage = Vec::with_capacity(total);
    preimage.extend_from_slice(domain);
    for p in parts {
        preimage.extend_from_slice(p);
    }
    digest_bytes(alg, &preimage)
}

/// `A-PurePQC` two-family signature algorithms (zero classical ECC in Ring 0).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum SigAlg {
    /// NIST FIPS 204 ML-DSA-87 (`pk = 2,592 B`, `sig = 4,627 B`, `ctx = b""`).
    MlDsa87 = 1,
    /// NIST FIPS 205 SLH-DSA-SHAKE-256s (`pk = 64 B`, `sig = 29,792 B`, `ctx = b""`).
    SlhDsaShake256s = 2,
}

impl SigAlg {
    pub fn from_u8(v: u8) -> Result<Self> {
        match v {
            1 => Ok(Self::MlDsa87),
            2 => Ok(Self::SlhDsaShake256s),
            _ => Err(CoreError::InvalidSignature(format!("unknown SigAlg {v}"))),
        }
    }

    #[must_use]
    pub const fn pk_len(self) -> usize {
        match self {
            Self::MlDsa87 => 2_592,
            Self::SlhDsaShake256s => 64,
        }
    }

    #[must_use]
    pub const fn sig_len(self) -> usize {
        match self {
            Self::MlDsa87 => 4_627,
            Self::SlhDsaShake256s => 29_792,
        }
    }
}

/// `VerifyingKey = [sig_alg: u8(1..2), pk_bytes: bstr]`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct VerifyingKey {
    alg: SigAlg,
    pk_bytes: Vec<u8>,
}

impl VerifyingKey {
    pub fn new(alg: SigAlg, pk_bytes: Vec<u8>) -> Result<Self> {
        if pk_bytes.len() != alg.pk_len() {
            return Err(CoreError::InvalidSignature(format!(
                "VerifyingKey length {} != expected {} for {:?}",
                pk_bytes.len(),
                alg.pk_len(),
                alg
            )));
        }
        Ok(Self { alg, pk_bytes })
    }

    #[must_use]
    pub const fn alg(&self) -> SigAlg {
        self.alg
    }

    #[must_use]
    pub fn pk_bytes(&self) -> &[u8] {
        &self.pk_bytes
    }

    #[must_use]
    pub fn to_cbor(&self) -> CborValue {
        CborValue::Array(vec![
            CborValue::Uint(self.alg as u64),
            CborValue::Bytes(self.pk_bytes.clone()),
        ])
    }

    pub fn from_cbor(v: &CborValue) -> Result<Self> {
        let arr = v.as_array()?;
        if arr.len() != 2 {
            return Err(CoreError::InvalidSignature(
                "VerifyingKey must have 2 fields".into(),
            ));
        }
        let alg = SigAlg::from_u8(
            u8::try_from(arr[0].as_u64()?)
                .map_err(|_| CoreError::InvalidSignature("SigAlg out of range".into()))?,
        )?;
        Self::new(alg, arr[1].as_bytes()?.to_vec())
    }

    /// Derive canonical `KeyId = Digest(alg, "wvn-pubkey-v1\0" || encode(vk))`.
    pub fn key_id(&self, alg: HashAlg) -> Result<Digest> {
        let cbor = encode(&self.to_cbor())?;
        Ok(domain_digest(alg, domains::PUBKEY, &cbor))
    }
}

/// `Signature = [sig_alg: u8(1..2), sig_bytes: bstr]`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Signature {
    alg: SigAlg,
    sig_bytes: Vec<u8>,
}

impl Signature {
    pub fn new(alg: SigAlg, sig_bytes: Vec<u8>) -> Result<Self> {
        if sig_bytes.len() != alg.sig_len() {
            return Err(CoreError::InvalidSignature(format!(
                "Signature length {} != expected {} for {:?}",
                sig_bytes.len(),
                alg.sig_len(),
                alg
            )));
        }
        Ok(Self { alg, sig_bytes })
    }

    #[must_use]
    pub const fn alg(&self) -> SigAlg {
        self.alg
    }

    #[must_use]
    pub fn sig_bytes(&self) -> &[u8] {
        &self.sig_bytes
    }

    #[must_use]
    pub fn to_cbor(&self) -> CborValue {
        CborValue::Array(vec![
            CborValue::Uint(self.alg as u64),
            CborValue::Bytes(self.sig_bytes.clone()),
        ])
    }

    pub fn from_cbor(v: &CborValue) -> Result<Self> {
        let arr = v.as_array()?;
        if arr.len() != 2 {
            return Err(CoreError::InvalidSignature(
                "Signature must have 2 fields".into(),
            ));
        }
        let alg = SigAlg::from_u8(
            u8::try_from(arr[0].as_u64()?)
                .map_err(|_| CoreError::InvalidSignature("SigAlg out of range".into()))?,
        )?;
        Self::new(alg, arr[1].as_bytes()?.to_vec())
    }
}

/// Sans-IO post-quantum signature verifier boundary injected into `wvn-kernel`.
///
/// Implementations MUST enforce `sig.alg() == vk.alg()` and verify `domain || payload`
/// under FIPS 204 (`ML-DSA-87`) or FIPS 205 (`SLH-DSA-SHAKE-256s`) with empty context `ctx = b""`.
pub trait PqcVerifier {
    fn verify(
        &self,
        vk: &VerifyingKey,
        domain: &[u8],
        payload: &[u8],
        sig: &Signature,
    ) -> Result<()>;
}

/// A signing provider for protocol messages. The private key stays with
/// the provider. Callers supply the protocol domain and the canonical body.
pub trait PqcSigner {
    fn verifying_key(&self) -> &VerifyingKey;
    fn sign(&self, domain: &[u8], payload: &[u8]) -> Result<Signature>;
}

// ============================================================================
// Pure-Rust Safe Hex Helpers
// ============================================================================

#[must_use]
pub fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0F) as usize] as char);
    }
    out
}

pub fn hex_decode(s: &str) -> Result<Vec<u8>> {
    let b = s.as_bytes();
    if b.len() % 2 != 0 {
        return Err(CoreError::InvalidDigest("odd hex length".into()));
    }
    let mut out = Vec::with_capacity(b.len() / 2);
    for pair in b.chunks_exact(2) {
        let hi = hex_nibble(pair[0])?;
        let lo = hex_nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn hex_nibble(c: u8) -> Result<u8> {
    match c {
        b'0'..=b'9' => Ok(c - b'0'),
        b'a'..=b'f' => Ok(c - b'a' + 10),
        b'A'..=b'F' => Ok(c - b'A' + 10),
        _ => Err(CoreError::InvalidDigest(format!(
            "invalid hex byte 0x{c:02x}"
        ))),
    }
}

// ============================================================================
// Pure-Rust Safe BLAKE3-256 & BLAKE3-XOF (Official BLAKE3 Specification)
// ============================================================================

const B3_IV: [u32; 8] = [
    0x6A09_E667,
    0xBB67_AE85,
    0x3C6E_F372,
    0xA54F_F53A,
    0x510E_527F,
    0x9B05_688C,
    0x1F83_D9AB,
    0x5BE0_CD19,
];
const B3_MSG_PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const B3_CHUNK_START: u32 = 1 << 0;
const B3_CHUNK_END: u32 = 1 << 1;
const B3_PARENT: u32 = 1 << 2;
const B3_ROOT: u32 = 1 << 3;

#[inline]
fn b3_g(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(mx);
    s[d] = (s[d] ^ s[a]).rotate_right(16);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_right(12);
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(my);
    s[d] = (s[d] ^ s[a]).rotate_right(8);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_right(7);
}

fn b3_compress(
    cv: &[u32; 8],
    block: &[u8; 64],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    let mut m = [0u32; 16];
    for (i, w) in m.iter_mut().enumerate() {
        *w = u32::from_le_bytes([
            block[4 * i],
            block[4 * i + 1],
            block[4 * i + 2],
            block[4 * i + 3],
        ]);
    }
    let mut s = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        B3_IV[0],
        B3_IV[1],
        B3_IV[2],
        B3_IV[3],
        counter as u32,
        (counter >> 32) as u32,
        block_len,
        flags,
    ];
    for round in 0..7 {
        b3_g(&mut s, 0, 4, 8, 12, m[0], m[1]);
        b3_g(&mut s, 1, 5, 9, 13, m[2], m[3]);
        b3_g(&mut s, 2, 6, 10, 14, m[4], m[5]);
        b3_g(&mut s, 3, 7, 11, 15, m[6], m[7]);
        b3_g(&mut s, 0, 5, 10, 15, m[8], m[9]);
        b3_g(&mut s, 1, 6, 11, 12, m[10], m[11]);
        b3_g(&mut s, 2, 7, 8, 13, m[12], m[13]);
        b3_g(&mut s, 3, 4, 9, 14, m[14], m[15]);
        if round < 6 {
            let prev = m;
            for (i, &p) in B3_MSG_PERM.iter().enumerate() {
                m[i] = prev[p];
            }
        }
    }
    for i in 0..8 {
        s[i] ^= s[i + 8];
        s[i + 8] ^= cv[i];
    }
    s
}

#[derive(Clone, Copy)]
struct B3Output {
    cv: [u32; 8],
    block: [u8; 64],
    counter: u64,
    block_len: u32,
    flags: u32,
}

impl B3Output {
    fn chaining_value(&self) -> [u32; 8] {
        let out = b3_compress(
            &self.cv,
            &self.block,
            self.counter,
            self.block_len,
            self.flags,
        );
        [
            out[0], out[1], out[2], out[3], out[4], out[5], out[6], out[7],
        ]
    }

    fn root_xof(&self, out_len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(out_len);
        let mut ctr = 0u64;
        while out.len() < out_len {
            let words = b3_compress(
                &self.cv,
                &self.block,
                ctr,
                self.block_len,
                self.flags | B3_ROOT,
            );
            for w in words {
                let bytes = w.to_le_bytes();
                let take = (out_len - out.len()).min(4);
                out.extend_from_slice(&bytes[..take]);
                if out.len() == out_len {
                    break;
                }
            }
            ctr += 1;
        }
        out
    }
}

fn b3_chunk_output(chunk: &[u8], chunk_counter: u64) -> B3Output {
    let mut cv = B3_IV;
    if chunk.is_empty() {
        return B3Output {
            cv,
            block: [0u8; 64],
            counter: chunk_counter,
            block_len: 0,
            flags: B3_CHUNK_START | B3_CHUNK_END,
        };
    }
    let mut pos = 0usize;
    let mut blocks_done = 0usize;
    while chunk.len() - pos > 64 {
        let mut blk = [0u8; 64];
        blk.copy_from_slice(&chunk[pos..pos + 64]);
        let fl = if blocks_done == 0 { B3_CHUNK_START } else { 0 };
        let out = b3_compress(&cv, &blk, chunk_counter, 64, fl);
        cv = [
            out[0], out[1], out[2], out[3], out[4], out[5], out[6], out[7],
        ];
        pos += 64;
        blocks_done += 1;
    }
    let rem = &chunk[pos..];
    let mut blk = [0u8; 64];
    blk[..rem.len()].copy_from_slice(rem);
    let fl = B3_CHUNK_END | if blocks_done == 0 { B3_CHUNK_START } else { 0 };
    B3Output {
        cv,
        block: blk,
        counter: chunk_counter,
        block_len: rem.len() as u32,
        flags: fl,
    }
}

fn b3_parent_output(left: &[u32; 8], right: &[u32; 8]) -> B3Output {
    let mut blk = [0u8; 64];
    for (i, w) in left.iter().enumerate() {
        blk[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
    }
    for (i, w) in right.iter().enumerate() {
        blk[32 + 4 * i..32 + 4 * i + 4].copy_from_slice(&w.to_le_bytes());
    }
    B3Output {
        cv: B3_IV,
        block: blk,
        counter: 0,
        block_len: 64,
        flags: B3_PARENT,
    }
}

/// Incremental, constant-memory (`< 3 KiB`) streaming BLAKE3-256 / XOF hasher.
#[derive(Clone)]
pub struct Blake3Hasher {
    chunk_buf: [u8; 1024],
    chunk_len: usize,
    chunk_counter: u64,
    cv_stack: [[u32; 8]; 54],
    cv_stack_len: usize,
}

impl core::fmt::Debug for Blake3Hasher {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Blake3Hasher")
            .field("chunk_len", &self.chunk_len)
            .field("chunk_counter", &self.chunk_counter)
            .field("cv_stack_len", &self.cv_stack_len)
            .finish()
    }
}

impl Default for Blake3Hasher {
    fn default() -> Self {
        Self::new()
    }
}

impl Blake3Hasher {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            chunk_buf: [0u8; 1024],
            chunk_len: 0,
            chunk_counter: 0,
            cv_stack: [[0u32; 8]; 54],
            cv_stack_len: 0,
        }
    }

    fn flush_full_chunk(&mut self) {
        let mut new_cv = b3_chunk_output(&self.chunk_buf, self.chunk_counter).chaining_value();
        self.chunk_counter += 1;
        let mut total = self.chunk_counter;
        while total & 1 == 0 {
            self.cv_stack_len -= 1;
            let left = self.cv_stack[self.cv_stack_len];
            new_cv = b3_parent_output(&left, &new_cv).chaining_value();
            total >>= 1;
        }
        self.cv_stack[self.cv_stack_len] = new_cv;
        self.cv_stack_len += 1;
        self.chunk_len = 0;
    }

    /// Absorb arbitrary bytes into the streaming BLAKE3 tree.
    pub fn update(&mut self, mut input: &[u8]) {
        while !input.is_empty() {
            if self.chunk_len == 1024 {
                self.flush_full_chunk();
            }
            let take = (1024 - self.chunk_len).min(input.len());
            self.chunk_buf[self.chunk_len..self.chunk_len + take].copy_from_slice(&input[..take]);
            self.chunk_len += take;
            input = &input[take..];
        }
    }

    /// Finalize arbitrary-length BLAKE3 XOF output without consuming the hasher state.
    #[must_use]
    pub fn finalize_xof(&self, out_len: usize) -> Vec<u8> {
        let mut cur = b3_chunk_output(&self.chunk_buf[..self.chunk_len], self.chunk_counter);
        let mut idx = self.cv_stack_len;
        while idx > 0 {
            idx -= 1;
            cur = b3_parent_output(&self.cv_stack[idx], &cur.chaining_value());
        }
        cur.root_xof(out_len)
    }

    /// Finalize 32-byte BLAKE3-256 digest without consuming the hasher state.
    #[must_use]
    pub fn finalize(&self) -> [u8; 32] {
        let v = self.finalize_xof(32);
        let mut out = [0u8; 32];
        out.copy_from_slice(&v);
        out
    }
}

/// Compute arbitrary-length BLAKE3 XOF output.
#[must_use]
pub fn blake3_xof(data: &[u8], out_len: usize) -> Vec<u8> {
    let mut h = Blake3Hasher::new();
    h.update(data);
    h.finalize_xof(out_len)
}

/// Compute 32-byte BLAKE3-256 hash.
#[must_use]
pub fn blake3_hash(data: &[u8]) -> [u8; 32] {
    let v = blake3_xof(data, 32);
    let mut out = [0u8; 32];
    out.copy_from_slice(&v);
    out
}

// ============================================================================
// Pure-Rust Safe FIPS 180-4 SHA-384 & SHA-512
// ============================================================================

const SHA512_K: [u64; 80] = [
    0x428a2f98d728ae22,
    0x7137449123ef65cd,
    0xb5c0fbcfec4d3b2f,
    0xe9b5dba58189dbbc,
    0x3956c25bf348b538,
    0x59f111f1b605d019,
    0x923f82a4af194f9b,
    0xab1c5ed5da6d8118,
    0xd807aa98a3030242,
    0x12835b0145706fbe,
    0x243185be4ee4b28c,
    0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f,
    0x80deb1fe3b1696b1,
    0x9bdc06a725c71235,
    0xc19bf174cf692694,
    0xe49b69c19ef14ad2,
    0xefbe4786384f25e3,
    0x0fc19dc68b8cd5b5,
    0x240ca1cc77ac9c65,
    0x2de92c6f592b0275,
    0x4a7484aa6ea6e483,
    0x5cb0a9dcbd41fbd4,
    0x76f988da831153b5,
    0x983e5152ee66dfab,
    0xa831c66d2db43210,
    0xb00327c898fb213f,
    0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2,
    0xd5a79147930aa725,
    0x06ca6351e003826f,
    0x142929670a0e6e70,
    0x27b70a8546d22ffc,
    0x2e1b21385c26c926,
    0x4d2c6dfc5ac42aed,
    0x53380d139d95b3df,
    0x650a73548baf63de,
    0x766a0abb3c77b2a8,
    0x81c2c92e47edaee6,
    0x92722c851482353b,
    0xa2bfe8a14cf10364,
    0xa81a664bbc423001,
    0xc24b8b70d0f89791,
    0xc76c51a30654be30,
    0xd192e819d6ef5218,
    0xd69906245565a910,
    0xf40e35855771202a,
    0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8,
    0x1e376c085141ab53,
    0x2748774cdf8eeb99,
    0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63,
    0x4ed8aa4ae3418acb,
    0x5b9cca4f7763e373,
    0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc,
    0x78a5636f43172f60,
    0x84c87814a1f0ab72,
    0x8cc702081a6439ec,
    0x90befffa23631e28,
    0xa4506cebde82bde9,
    0xbef9a3f7b2c67915,
    0xc67178f2e372532b,
    0xca273eceea26619c,
    0xd186b8c721c0c207,
    0xeada7dd6cde0eb1e,
    0xf57d4f7fee6ed178,
    0x06f067aa72176fba,
    0x0a637dc5a2c898a6,
    0x113f9804bef90dae,
    0x1b710b35131c471b,
    0x28db77f523047d84,
    0x32caab7b40c72493,
    0x3c9ebe0a15c9bebc,
    0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6,
    0x597f299cfc657e2a,
    0x5fcb6fab3ad6faec,
    0x6c44198c4a475817,
];

const SHA384_IV: [u64; 8] = [
    0xcbbb9d5dc1059ed8,
    0x629a292a367cd507,
    0x9159015a3070dd17,
    0x152fecd8f70e5939,
    0x67332667ffc00b31,
    0x8eb44a8768581511,
    0xdb0c2e0d64f98fa7,
    0x47b5481dbefa4fa4,
];

const SHA512_IV: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
];

fn sha512_compress(state: &mut [u64; 8], block: &[u8; 128]) {
    let mut w = [0u64; 80];
    for i in 0..16 {
        w[i] = u64::from_be_bytes([
            block[8 * i],
            block[8 * i + 1],
            block[8 * i + 2],
            block[8 * i + 3],
            block[8 * i + 4],
            block[8 * i + 5],
            block[8 * i + 6],
            block[8 * i + 7],
        ]);
    }
    for i in 16..80 {
        let s0 = w[i - 15].rotate_right(1) ^ w[i - 15].rotate_right(8) ^ (w[i - 15] >> 7);
        let s1 = w[i - 2].rotate_right(19) ^ w[i - 2].rotate_right(61) ^ (w[i - 2] >> 6);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..80 {
        let s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(SHA512_K[i])
            .wrapping_add(w[i]);
        let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

fn sha512_family(iv: [u64; 8], data: &[u8]) -> [u64; 8] {
    let mut state = iv;
    let mut chunks = data.chunks_exact(128);
    for chunk in &mut chunks {
        let mut blk = [0u8; 128];
        blk.copy_from_slice(chunk);
        sha512_compress(&mut state, &blk);
    }
    let rem = chunks.remainder();
    let mut pad = [0u8; 256];
    pad[..rem.len()].copy_from_slice(rem);
    pad[rem.len()] = 0x80;
    let total_len = if rem.len() < 112 { 128 } else { 256 };
    let bit_len = (data.len() as u128) * 8;
    pad[total_len - 16..total_len].copy_from_slice(&bit_len.to_be_bytes());
    let mut b0 = [0u8; 128];
    b0.copy_from_slice(&pad[..128]);
    sha512_compress(&mut state, &b0);
    if total_len == 256 {
        let mut b1 = [0u8; 128];
        b1.copy_from_slice(&pad[128..256]);
        sha512_compress(&mut state, &b1);
    }
    state
}

/// Compute FIPS 180-4 SHA-384 (48 bytes).
#[must_use]
pub fn sha384(data: &[u8]) -> [u8; 48] {
    let words = sha512_family(SHA384_IV, data);
    let mut out = [0u8; 48];
    for (i, w) in words.iter().take(6).enumerate() {
        out[8 * i..8 * i + 8].copy_from_slice(&w.to_be_bytes());
    }
    out
}

/// Compute FIPS 180-4 SHA-512 (64 bytes).
#[must_use]
pub fn sha512(data: &[u8]) -> [u8; 64] {
    let words = sha512_family(SHA512_IV, data);
    let mut out = [0u8; 64];
    for (i, w) in words.iter().enumerate() {
        out[8 * i..8 * i + 8].copy_from_slice(&w.to_be_bytes());
    }
    out
}

/// Incremental streaming SHA-384 / SHA-512 state (`O(1)` memory).
#[derive(Debug, Clone)]
struct Sha512FamilyHasher {
    state: [u64; 8],
    buf: [u8; 128],
    buf_len: usize,
    total_bytes: u128,
}

impl Sha512FamilyHasher {
    fn new(iv: [u64; 8]) -> Self {
        Self {
            state: iv,
            buf: [0u8; 128],
            buf_len: 0,
            total_bytes: 0,
        }
    }

    fn update(&mut self, mut data: &[u8]) {
        self.total_bytes = self.total_bytes.wrapping_add(data.len() as u128);
        if self.buf_len > 0 {
            let take = (128 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 128 {
                let blk = self.buf;
                sha512_compress(&mut self.state, &blk);
                self.buf_len = 0;
            }
        }
        let mut chunks = data.chunks_exact(128);
        for chunk in &mut chunks {
            let mut blk = [0u8; 128];
            blk.copy_from_slice(chunk);
            sha512_compress(&mut self.state, &blk);
        }
        let rem = chunks.remainder();
        if !rem.is_empty() {
            self.buf[..rem.len()].copy_from_slice(rem);
            self.buf_len = rem.len();
        }
    }

    fn finalize_words(mut self) -> [u64; 8] {
        let mut pad = [0u8; 256];
        pad[..self.buf_len].copy_from_slice(&self.buf[..self.buf_len]);
        pad[self.buf_len] = 0x80;
        let total_len = if self.buf_len < 112 { 128 } else { 256 };
        let bit_len = self.total_bytes * 8;
        pad[total_len - 16..total_len].copy_from_slice(&bit_len.to_be_bytes());
        let mut b0 = [0u8; 128];
        b0.copy_from_slice(&pad[..128]);
        sha512_compress(&mut self.state, &b0);
        if total_len == 256 {
            let mut b1 = [0u8; 128];
            b1.copy_from_slice(&pad[128..256]);
            sha512_compress(&mut self.state, &b1);
        }
        self.state
    }
}

#[derive(Debug, Clone)]
enum DigestHasherInner {
    Blake3(Box<Blake3Hasher>),
    Sha384(Sha512FamilyHasher),
    Sha512(Sha512FamilyHasher),
}

/// Algorithm-agile incremental streaming digest hasher (`BLAKE3-256`, `SHA-384`, `SHA-512`)
/// using strictly `O(1)` memory for verifying multi-chunk blobs without full-blob joining.
#[derive(Debug, Clone)]
pub struct DigestHasher(DigestHasherInner);

impl DigestHasher {
    #[must_use]
    pub fn new(alg: HashAlg) -> Self {
        Self(match alg {
            HashAlg::Blake3_256 => DigestHasherInner::Blake3(Box::default()),
            HashAlg::Sha384 => DigestHasherInner::Sha384(Sha512FamilyHasher::new(SHA384_IV)),
            HashAlg::Sha512 => DigestHasherInner::Sha512(Sha512FamilyHasher::new(SHA512_IV)),
        })
    }

    pub fn update(&mut self, data: &[u8]) {
        match &mut self.0 {
            DigestHasherInner::Blake3(h) => h.update(data),
            DigestHasherInner::Sha384(h) | DigestHasherInner::Sha512(h) => h.update(data),
        }
    }

    #[must_use]
    pub fn finalize(self) -> Digest {
        match self.0 {
            DigestHasherInner::Blake3(h) => {
                Digest::new(HashAlg::Blake3_256, h.finalize().to_vec()).expect("32-byte BLAKE3-256")
            }
            DigestHasherInner::Sha384(h) => {
                let words = h.finalize_words();
                let mut out = [0u8; 48];
                for (i, w) in words.iter().take(6).enumerate() {
                    out[8 * i..8 * i + 8].copy_from_slice(&w.to_be_bytes());
                }
                Digest::new(HashAlg::Sha384, out.to_vec()).expect("48-byte SHA-384")
            }
            DigestHasherInner::Sha512(h) => {
                let words = h.finalize_words();
                let mut out = [0u8; 64];
                for (i, w) in words.iter().enumerate() {
                    out[8 * i..8 * i + 8].copy_from_slice(&w.to_be_bytes());
                }
                Digest::new(HashAlg::Sha512, out.to_vec()).expect("64-byte SHA-512")
            }
        }
    }
}
