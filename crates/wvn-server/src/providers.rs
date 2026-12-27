//! In-process verification for the writer's recovery path. Private signing
//! material remains with the separately configured signing provider.

use openssl::{pkey::PKey, sign::Verifier};
use wvn_cas::{ZstdCodec, verify_rfc8878_single_frame_exact};
use wvn_core::{CoreError, PqcVerifier, Result, Signature, VerifyingKey};

pub struct NativeVerifier;

impl PqcVerifier for NativeVerifier {
    fn verify(
        &self,
        key: &VerifyingKey,
        domain: &[u8],
        payload: &[u8],
        sig: &Signature,
    ) -> Result<()> {
        if key.alg() != sig.alg() {
            return Err(CoreError::InvalidSignature(
                "signature family mismatch".into(),
            ));
        }
        let error = |e| CoreError::InvalidSignature(format!("OpenSSL signature verification: {e}"));
        let public =
            PKey::public_key_from_der(&wvn_sim::openssl_pqc::public_key_der(key)).map_err(error)?;
        let mut verifier = Verifier::new_without_digest(&public).map_err(error)?;
        let msg = [domain, payload].concat();
        if !verifier
            .verify_oneshot(sig.sig_bytes(), &msg)
            .map_err(error)?
        {
            return Err(CoreError::InvalidSignature(
                "invalid pure PQC signature".into(),
            ));
        }
        Ok(())
    }
}

pub struct NativeZstd;

impl ZstdCodec for NativeZstd {
    fn decompress(&self, frame: &[u8], size: usize, dict: Option<&[u8]>) -> Result<Vec<u8>> {
        verify_rfc8878_single_frame_exact(frame, size)?;
        let data = zstd::bulk::Decompressor::with_dictionary(dict.unwrap_or_default())
            .and_then(|mut decoder| decoder.decompress(frame, size))
            .map_err(|e| CoreError::InvalidPack(format!("zstd decompression: {e}")))?;
        if data.len() != size {
            return Err(CoreError::InvalidPack(
                "decompressed member size mismatch".into(),
            ));
        }
        Ok(data)
    }
}
