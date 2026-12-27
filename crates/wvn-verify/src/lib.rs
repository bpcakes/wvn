//! `wvn-verify`: Offline Ring 0 2050 verification shell (`#![forbid(unsafe_code)]`, zero external crates).
//!
//! Keeps `wvn-kernel` strictly Sans-IO while providing:
//! - RFC 8878 single-frame `SystemZstdCodec` (raw & dictionary zstd decompression via system `zstd`).
//! - Indexed `HistoricalPackStore` implementing `wvn_kernel::MemberStore` via lazy seek-based
//!   pack reads, `RawDict0` caching, and `RetiredWidx` (`kind = 16`) historical cut resolution.
//! - Complete two-pass `verify_store_directory` and `verify_portable_bundle_reader`.

pub mod bundle;
pub mod compression;
pub mod export;
pub mod historical_members;
mod spool;
pub mod store;

pub use bundle::{BundleVerificationReport, verify_portable_bundle_reader};
pub use compression::SystemZstdCodec;
pub use export::BundleExport;
pub use historical_members::HistoricalPackStore;
pub use store::{StoreVerificationReport, verify_store_directory};
