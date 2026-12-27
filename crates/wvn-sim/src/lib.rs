//! `wvn-sim`: Deterministic simulation, OpenSSL PQC adapter, Lean 4 `wvn-spec-oracle` client,
//! and frozen `v0.33` Ring 0 conformance test harness (`#![forbid(unsafe_code)]`).

pub mod openssl_pqc;
pub mod oracle_client;

pub use openssl_pqc::{OpenSslFileSigner, OpenSslPqcKeypair, OpenSslPqcVerifier, find_openssl_bin};
pub use oracle_client::{
    MAX_ORACLE_FRAME_BYTES, OracleClient, OracleReply, decode_oracle_reply, encode_oracle_request,
};
