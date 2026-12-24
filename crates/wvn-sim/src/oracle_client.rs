//! Length-prefixed canonical CBOR client for the compiled Lean 4 `wvn-spec-oracle`
//! (`formal/runner/ORACLE.md`).
//!
//! Wire framing:
//! - Request: `u32_be(len) || encode([1, op, ...fields])` (`<= 4,194,304` B).
//! - Reply:   `u32_be(len) || [1, 0, result]` | `[1, 1]` (bad envelope) | `[1, 2]` (unsupported op/domain).

use std::io::{Read, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use wvn_core::cbor::{CborValue, decode as cbor_decode, encode as cbor_encode};
use wvn_core::error::{CoreError, Result};

/// Maximum single request/response frame length accepted by `wvn-spec-oracle` (`4 MiB`).
pub const MAX_ORACLE_FRAME_BYTES: usize = 4_194_304;

/// Decoded reply envelope from `wvn-spec-oracle`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OracleReply {
    /// `[1, 0, result]` — computed decision (`Bool`, `Null`, `Uint`, `Bytes`, `Array`, etc.).
    Decision(CborValue),
    /// `[1, 1]` — request body violated envelope encoding.
    BadEnvelope,
    /// `[1, 2]` — request version, operation, field shape, or argument domain unsupported.
    Unsupported,
}

/// Encode one `[1, op, ...fields]` request with its 4-byte unsigned big-endian length prefix.
pub fn encode_oracle_request(op: u64, fields: &[CborValue]) -> Result<Vec<u8>> {
    let mut items = Vec::with_capacity(2 + fields.len());
    items.push(CborValue::Uint(1));
    items.push(CborValue::Uint(op));
    items.extend(fields.iter().cloned());
    let payload = cbor_encode(&CborValue::Array(items))?;
    if payload.len() > MAX_ORACLE_FRAME_BYTES {
        return Err(CoreError::InvalidCbor(format!(
            "oracle request {} B > {MAX_ORACLE_FRAME_BYTES}",
            payload.len()
        )));
    }
    let mut framed = Vec::with_capacity(4 + payload.len());
    framed.extend_from_slice(&(payload.len() as u32).to_be_bytes());
    framed.extend_from_slice(&payload);
    Ok(framed)
}

/// Decode one canonical CBOR reply body (without the 4-byte length prefix).
pub fn decode_oracle_reply(payload: &[u8]) -> Result<OracleReply> {
    let val = cbor_decode(payload)?;
    let arr = val.as_array()?;
    if arr.len() < 2 || arr[0].as_u64()? != 1 {
        return Err(CoreError::InvalidCbor(
            "malformed oracle reply header".into(),
        ));
    }
    match arr[1].as_u64()? {
        0 => {
            if arr.len() != 3 {
                return Err(CoreError::InvalidCbor(
                    "oracle [1, 0, result] expects 3 elements".into(),
                ));
            }
            Ok(OracleReply::Decision(arr[2].clone()))
        }
        1 => {
            if arr.len() != 2 {
                return Err(CoreError::InvalidCbor(
                    "oracle [1, 1] expects 2 elements".into(),
                ));
            }
            Ok(OracleReply::BadEnvelope)
        }
        2 => {
            if arr.len() != 2 {
                return Err(CoreError::InvalidCbor(
                    "oracle [1, 2] expects 2 elements".into(),
                ));
            }
            Ok(OracleReply::Unsupported)
        }
        code => Err(CoreError::InvalidCbor(format!(
            "unknown oracle reply status {code}"
        ))),
    }
}

/// Streaming subprocess client connected to a compiled `wvn-spec-oracle` executable.
#[derive(Debug)]
pub struct OracleClient {
    child: Child,
    stdin: ChildStdin,
    stdout: ChildStdout,
}

impl OracleClient {
    /// Spawn a compiled `wvn-spec-oracle` binary.
    pub fn spawn(binary_path: &Path) -> Result<Self> {
        let mut child = Command::new(binary_path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|e| CoreError::InvalidCbor(format!("failed spawning oracle: {e}")))?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| CoreError::InvalidCbor("oracle stdin unavailable".into()))?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| CoreError::InvalidCbor("oracle stdout unavailable".into()))?;
        Ok(Self {
            child,
            stdin,
            stdout,
        })
    }

    /// Send one `[1, op, ...fields]` request and read back its framed reply.
    pub fn call(&mut self, op: u64, fields: &[CborValue]) -> Result<OracleReply> {
        let req = encode_oracle_request(op, fields)?;
        self.stdin
            .write_all(&req)
            .and_then(|()| self.stdin.flush())
            .map_err(|e| CoreError::InvalidCbor(format!("oracle write failed: {e}")))?;

        let mut len_buf = [0u8; 4];
        self.stdout
            .read_exact(&mut len_buf)
            .map_err(|e| CoreError::InvalidCbor(format!("oracle read length failed: {e}")))?;
        let len = u32::from_be_bytes(len_buf) as usize;
        if len > MAX_ORACLE_FRAME_BYTES {
            return Err(CoreError::InvalidCbor(format!(
                "oracle reply {} B > {MAX_ORACLE_FRAME_BYTES}",
                len
            )));
        }
        let mut body = vec![0u8; len];
        self.stdout
            .read_exact(&mut body)
            .map_err(|e| CoreError::InvalidCbor(format!("oracle read body failed: {e}")))?;
        decode_oracle_reply(&body)
    }
}

impl Drop for OracleClient {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
