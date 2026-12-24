//! OpenSSL 3.5+ / 4.x `PqcVerifier` adapter and deterministic `ML-DSA-87` / `SLH-DSA-SHAKE-256s`
//! keypair helper matching `docs/vectors/verify_ring0_vectors.py` (`PS-CORE-02`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use wvn_core::crypto::{
    Digest, HashAlg, PqcVerifier, SigAlg, Signature, VerifyingKey, blake3_xof, hex_encode,
};
use wvn_core::error::{CoreError, Result};

/// DER SubjectPublicKeyInfo prefix for pure FIPS 204 `ML-DSA-87`.
const SPKI_HEADER_MLDSA87: [u8; 22] = [
    0x30, 0x82, 0x0a, 0x32, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03,
    0x13, 0x03, 0x82, 0x0a, 0x21, 0x00,
];

/// DER SubjectPublicKeyInfo prefix for pure FIPS 205 `SLH-DSA-SHAKE-256s`.
const SPKI_HEADER_SLHDSA256S: [u8; 18] = [
    0x30, 0x50, 0x30, 0x0b, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 0x1e, 0x03,
    0x41, 0x00,
];

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn spki_header(alg: SigAlg) -> &'static [u8] {
    match alg {
        SigAlg::MlDsa87 => &SPKI_HEADER_MLDSA87,
        SigAlg::SlhDsaShake256s => &SPKI_HEADER_SLHDSA256S,
    }
}

fn openssl_alg_name(alg: SigAlg) -> &'static str {
    match alg {
        SigAlg::MlDsa87 => "ML-DSA-87",
        SigAlg::SlhDsaShake256s => "SLH-DSA-SHAKE-256s",
    }
}

fn seed_len(alg: SigAlg) -> usize {
    match alg {
        SigAlg::MlDsa87 => 32,
        SigAlg::SlhDsaShake256s => 96,
    }
}

fn fresh_temp_dir(prefix: &str) -> Result<PathBuf> {
    let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("wvn_sim_{prefix}_{pid}_{id}"));
    fs::create_dir_all(&dir)
        .map_err(|e| CoreError::InvalidSignature(format!("failed creating temp dir: {e}")))?;
    Ok(dir)
}

/// Locate an OpenSSL binary supporting FIPS 204/205 PQC (`openssl` or `/opt/homebrew/bin/openssl`).
#[must_use]
pub fn find_openssl_bin() -> Option<String> {
    for candidate in ["/opt/homebrew/bin/openssl", "openssl"] {
        if let Ok(out) = Command::new(candidate).arg("version").output()
            && out.status.success()
        {
            let text = String::from_utf8_lossy(&out.stdout);
            if text.contains("OpenSSL 3.5")
                || text.contains("OpenSSL 3.6")
                || text.contains("OpenSSL 4.")
            {
                return Some(candidate.to_owned());
            }
        }
    }
    None
}

/// OpenSSL 3.5+/4.x `PqcVerifier` implementation (`ML-DSA-87` and `SLH-DSA-SHAKE-256s`, `ctx = b""`).
#[derive(Debug, Clone)]
pub struct OpenSslPqcVerifier {
    bin: String,
}

impl OpenSslPqcVerifier {
    pub fn discover() -> Result<Self> {
        let bin = find_openssl_bin().ok_or_else(|| {
            CoreError::InvalidSignature("no OpenSSL 3.5+/4.x binary found on PATH".into())
        })?;
        Ok(Self { bin })
    }

    #[must_use]
    pub fn with_bin(bin: impl Into<String>) -> Self {
        Self { bin: bin.into() }
    }

    #[must_use]
    pub fn bin(&self) -> &str {
        &self.bin
    }
}

impl PqcVerifier for OpenSslPqcVerifier {
    fn verify(
        &self,
        vk: &VerifyingKey,
        domain: &[u8],
        payload: &[u8],
        sig: &Signature,
    ) -> Result<()> {
        if vk.alg() != sig.alg() {
            return Err(CoreError::InvalidSignature(
                "signature algorithm does not match VerifyingKey algorithm".into(),
            ));
        }
        let dir = fresh_temp_dir("verify")?;
        let pub_p = dir.join("pub.der");
        let msg_p = dir.join("msg.bin");
        let sig_p = dir.join("sig.bin");

        let mut der = Vec::with_capacity(spki_header(vk.alg()).len() + vk.pk_bytes().len());
        der.extend_from_slice(spki_header(vk.alg()));
        der.extend_from_slice(vk.pk_bytes());

        let mut message = Vec::with_capacity(domain.len() + payload.len());
        message.extend_from_slice(domain);
        message.extend_from_slice(payload);

        let write_res = (|| -> std::io::Result<()> {
            fs::write(&pub_p, &der)?;
            fs::write(&msg_p, &message)?;
            fs::write(&sig_p, sig.sig_bytes())?;
            Ok(())
        })();
        if let Err(e) = write_res {
            let _ = fs::remove_dir_all(&dir);
            return Err(CoreError::InvalidSignature(format!(
                "failed writing openssl temp inputs: {e}"
            )));
        }

        let output = Command::new(&self.bin)
            .args([
                "pkeyutl",
                "-verify",
                "-pubin",
                "-keyform",
                "DER",
                "-inkey",
            ])
            .arg(&pub_p)
            .arg("-rawin")
            .arg("-in")
            .arg(&msg_p)
            .arg("-sigfile")
            .arg(&sig_p)
            .output();

        let _ = fs::remove_dir_all(&dir);

        let output = output.map_err(|e| {
            CoreError::InvalidSignature(format!("failed invoking openssl pkeyutl: {e}"))
        })?;
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(CoreError::InvalidSignature(format!(
                "OpenSSL PQC verification failed: {stderr}"
            )));
        }
        Ok(())
    }
}

/// Deterministic OpenSSL-backed PQC keypair matching `verify_ring0_vectors.py`'s `PqcKeypair`.
#[derive(Debug)]
pub struct OpenSslPqcKeypair {
    bin: String,
    alg: SigAlg,
    work_dir: PathBuf,
    sk_pem: PathBuf,
    vk: VerifyingKey,
    key_id: Digest,
}

impl OpenSslPqcKeypair {
    /// Generate the exact deterministic keypair for `BLAKE3_XOF("wvn-pqc-keygen-v1\0" || label)`.
    pub fn from_seed_label(
        verifier: &OpenSslPqcVerifier,
        alg: SigAlg,
        label: &[u8],
        key_hash_alg: HashAlg,
    ) -> Result<Self> {
        let dir = fresh_temp_dir("keygen")?;
        let sk_pem = dir.join("sk.pem");
        let pk_der = dir.join("pk.der");

        let mut seed_input = Vec::with_capacity(18 + label.len());
        seed_input.extend_from_slice(b"wvn-pqc-keygen-v1\0");
        seed_input.extend_from_slice(label);
        let seed = blake3_xof(&seed_input, seed_len(alg));

        let gen_out = Command::new(verifier.bin())
            .args([
                "genpkey",
                "-algorithm",
                openssl_alg_name(alg),
                "-pkeyopt",
                &format!("hexseed:{}", hex_encode(&seed)),
                "-out",
            ])
            .arg(&sk_pem)
            .output()
            .map_err(|e| CoreError::InvalidSignature(format!("openssl genpkey failed: {e}")))?;
        if !gen_out.status.success() {
            let _ = fs::remove_dir_all(&dir);
            return Err(CoreError::InvalidSignature(format!(
                "openssl genpkey error: {}",
                String::from_utf8_lossy(&gen_out.stderr)
            )));
        }

        let pubout = Command::new(verifier.bin())
            .args(["pkey", "-in"])
            .arg(&sk_pem)
            .args(["-pubout", "-outform", "DER", "-out"])
            .arg(&pk_der)
            .output()
            .map_err(|e| CoreError::InvalidSignature(format!("openssl pkey failed: {e}")))?;
        if !pubout.status.success() {
            let _ = fs::remove_dir_all(&dir);
            return Err(CoreError::InvalidSignature(format!(
                "openssl pkey error: {}",
                String::from_utf8_lossy(&pubout.stderr)
            )));
        }

        let der = fs::read(&pk_der)
            .map_err(|e| CoreError::InvalidSignature(format!("failed reading pub DER: {e}")))?;
        let hdr = spki_header(alg);
        if !der.starts_with(hdr) || der.len() != hdr.len() + alg.pk_len() {
            let _ = fs::remove_dir_all(&dir);
            return Err(CoreError::InvalidSignature(
                "unexpected SPKI DER length from openssl".into(),
            ));
        }
        let vk = VerifyingKey::new(alg, der[hdr.len()..].to_vec())?;
        let key_id = vk.key_id(key_hash_alg)?;

        Ok(Self {
            bin: verifier.bin().to_owned(),
            alg,
            work_dir: dir,
            sk_pem,
            vk,
            key_id,
        })
    }

    #[must_use]
    pub fn verifying_key(&self) -> &VerifyingKey {
        &self.vk
    }

    #[must_use]
    pub fn key_id(&self) -> &Digest {
        &self.key_id
    }

    #[must_use]
    pub fn work_dir(&self) -> &Path {
        &self.work_dir
    }

    /// Deterministically sign `domain || payload` using `pkeyutl -sign -rawin`.
    pub fn sign(&self, domain: &[u8], payload: &[u8]) -> Result<Signature> {
        let msg_p = self.work_dir.join("sign_msg.bin");
        let sig_p = self.work_dir.join("sign_sig.bin");
        let mut message = Vec::with_capacity(domain.len() + payload.len());
        message.extend_from_slice(domain);
        message.extend_from_slice(payload);
        fs::write(&msg_p, &message)
            .map_err(|e| CoreError::InvalidSignature(format!("failed writing sign_msg: {e}")))?;

        let out = Command::new(&self.bin)
            .args(["pkeyutl", "-sign", "-inkey"])
            .arg(&self.sk_pem)
            .args(["-rawin", "-in"])
            .arg(&msg_p)
            .args(["-pkeyopt", "deterministic:1", "-out"])
            .arg(&sig_p)
            .output()
            .map_err(|e| CoreError::InvalidSignature(format!("openssl pkeyutl -sign failed: {e}")))?;
        if !out.status.success() {
            return Err(CoreError::InvalidSignature(format!(
                "openssl sign error: {}",
                String::from_utf8_lossy(&out.stderr)
            )));
        }
        let raw = fs::read(&sig_p)
            .map_err(|e| CoreError::InvalidSignature(format!("failed reading signature: {e}")))?;
        Signature::new(self.alg, raw)
    }
}

impl Drop for OpenSslPqcKeypair {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.work_dir);
    }
}
