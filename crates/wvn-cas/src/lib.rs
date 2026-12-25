//! `wvn-cas`: Ring 0 content-addressed storage, FastCDC 2020, `WVNPACK1`/`.widx`, and `WVNBNDL1` framing.

pub mod bundle;
pub mod fastcdc;
pub mod pack;

pub use bundle::{
    BUNDLE_MAGIC, BundleMetaPage, BundleStreamReader, CatalogedPackMeta, MAX_BUNDLE_META_CAPACITY,
    MAX_BUNDLE_PACK_KEY_BYTES, ParsedBundleStream, PortableBundleManifest, RedactedDigestEntry,
    RetiredPackRef, SignedPortableBundleManifest, cbor_uint_hdr_len, parse_portable_bundle_stream,
    partition_bundle_meta_pages,
};
pub use fastcdc::{ChunkManifest, MASK_L, MASK_S, fastcdc_cut, gear_table};
pub use pack::{
    MAX_PACK_TOTAL_BYTES, MemberKind, PackFooter, PackFrameEnvelope, PackKind, WVNPACK_FOOTER_LEN,
    WVNPACK_MAGIC, WidxEntry, ZSTD_MAX_WINDOW_BYTES, ZstdCodec, build_raw_pack,
    decode_local_nibble_segment, encode_local_nibble_segment, parse_and_verify_pack,
    parse_pack_frame_envelope, parse_pack_physical_key, parse_pack_physical_key_any_digest,
    parse_raw_widx_directory, verify_pack_seek_streaming, verify_rfc8878_header,
};
