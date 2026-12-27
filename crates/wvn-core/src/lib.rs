//! `wvn-core`: Ring 0 Permanent 2050 Core primitives (`#![forbid(unsafe_code)]`, zero external crates).

pub mod bounds;
pub mod cbor;
pub mod crypto;
pub mod error;
pub mod ids;
pub mod merge;
pub mod unicode17;
// Keep the generated Unicode tables in their compact, reproducible layout.
#[rustfmt::skip]
mod unicode17_data;

pub use bounds::{BoundedSqlInt, M_SQL_MAX, PositiveSqlInt};
pub use cbor::{CborValue, decode as cbor_decode, encode as cbor_encode};
pub use crypto::{
    Blake3Hasher, Digest, DigestHasher, HashAlg, PqcSigner, PqcVerifier, SigAlg, Signature,
    VerifyingKey, blake3_hash, blake3_xof, digest_bytes, domain_digest, domain_digest_parts,
    domains, hex_decode, hex_encode, sha384, sha512,
};
pub use error::{CoreError, Result};
pub use ids::{
    CapabilityVerb, FixedUlid, QueueAdmissionId, RoleId, RoleSet, ScopedId, SegmentId, SlashId,
    decode_fixed_ulid, encode_fixed_ulid, validate_scoped_id, validate_segment_id,
    validate_slash_id,
};
pub use merge::{
    clean_auto_restack_3way, clean_auto_restack_3way_budgeted,
    clean_auto_restack_3way_with_budgets, extract_markdown_code_fences, is_prose_guard_path,
};
pub use unicode17::{RepoPath, is_nfc_u17, simple_casefold_u17, validate_repo_path};
