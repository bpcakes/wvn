//! OpenSSL 3.5+ / 4.x `PqcVerifier` adapter and deterministic `ML-DSA-87` / `SLH-DSA-SHAKE-256s`
//! keypair helper matching `docs/vectors/verify_ring0_vectors.py` (`PS-CORE-02`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use wvn_core::crypto::{
    Digest, HashAlg, PqcSigner, PqcVerifier, SigAlg, Signature, VerifyingKey, blake3_xof,
    hex_encode,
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
    let pid = std::process::id();
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    loop {
        let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("wvn_sim_{prefix}_{pid}_{id}"));
        match builder.create(&dir) {
            Ok(()) => return Ok(dir),
            // A crashed process may have used this PID. Never reuse its files.
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(CoreError::InvalidSignature(format!(
                    "failed creating temp dir: {e}"
                )));
            }
        }
    }
}

/// Locate an OpenSSL binary supporting FIPS 204/205 PQC (`openssl` or `/opt/homebrew/bin/openssl`).
#[must_use]
pub fn find_openssl_bin() -> Option<String> {
    let explicit = std::env::var("OPENSSL").ok();
    let candidates: &[&str] = if let Some(ref bin) = explicit {
        &[bin.as_str()]
    } else {
        &["/opt/homebrew/bin/openssl", "openssl"]
    };
    for &candidate in candidates {
        let Ok(out) = Command::new(candidate).arg("version").output() else {
            continue;
        };
        if !out.status.success() {
            continue;
        }
        let text = String::from_utf8_lossy(&out.stdout);
        if text.contains("OpenSSL 3.5")
            || text.contains("OpenSSL 3.6")
            || text.contains("OpenSSL 4.")
        {
            return Some(candidate.to_owned());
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

/// DER SubjectPublicKeyInfo for use by either OpenSSL adapter.
#[must_use]
pub fn public_key_der(vk: &VerifyingKey) -> Vec<u8> {
    [spki_header(vk.alg()), vk.pk_bytes()].concat()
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

        let der = public_key_der(vk);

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
            .args(["pkeyutl", "-verify", "-pubin", "-keyform", "DER", "-inkey"])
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

/// File-backed OpenSSL signing handle. Only public SPKI bytes and signatures
/// are read by Rust. Generate test keys separately from production credentials.
#[derive(Debug)]
pub struct OpenSslFileSigner {
    bin: String,
    path: PathBuf,
    vk: VerifyingKey,
}

impl OpenSslFileSigner {
    pub fn open(provider: &OpenSslPqcVerifier, path: &Path) -> Result<Self> {
        let output = Command::new(provider.bin())
            .args(["pkey", "-in"])
            .arg(path)
            .args(["-pubout", "-outform", "DER"])
            .stdin(std::process::Stdio::null())
            .output()
            .map_err(|e| CoreError::InvalidSignature(format!("OpenSSL pkey failed: {e}")))?;
        if !output.status.success() {
            return Err(CoreError::InvalidSignature(
                "cannot open signing key with OpenSSL".into(),
            ));
        }
        for alg in [SigAlg::MlDsa87, SigAlg::SlhDsaShake256s] {
            if let Some(pk) = output.stdout.strip_prefix(spki_header(alg)) {
                return Ok(Self {
                    bin: provider.bin().to_owned(),
                    path: path.to_owned(),
                    vk: VerifyingKey::new(alg, pk.to_vec())?,
                });
            }
        }
        Err(CoreError::InvalidSignature(
            "expected an ML-DSA-87 or SLH-DSA-SHAKE-256s signing key".into(),
        ))
    }
}

impl PqcSigner for OpenSslFileSigner {
    fn verifying_key(&self) -> &VerifyingKey {
        &self.vk
    }

    fn sign(&self, domain: &[u8], payload: &[u8]) -> Result<Signature> {
        let dir = fresh_temp_dir("sign")?;
        let input = dir.join("message");
        let result = fs::write(&input, [domain, payload].concat()).and_then(|()| {
            Command::new(&self.bin)
                .args(["pkeyutl", "-sign", "-inkey"])
                .arg(&self.path)
                .args(["-rawin", "-in"])
                .arg(&input)
                .stdin(std::process::Stdio::null())
                .output()
        });
        let _ = fs::remove_dir_all(dir);
        let out = result
            .map_err(|e| CoreError::InvalidSignature(format!("OpenSSL signing failed: {e}")))?;
        if !out.status.success() {
            return Err(CoreError::InvalidSignature(
                "OpenSSL refused signing request".into(),
            ));
        }
        Signature::new(self.vk.alg(), out.stdout)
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
            .map_err(|e| {
                CoreError::InvalidSignature(format!("openssl pkeyutl -sign failed: {e}"))
            })?;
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

impl PqcSigner for OpenSslPqcKeypair {
    fn verifying_key(&self) -> &VerifyingKey {
        self.verifying_key()
    }
    fn sign(&self, domain: &[u8], payload: &[u8]) -> Result<Signature> {
        self.sign(domain, payload)
    }
}
