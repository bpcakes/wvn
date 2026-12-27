//! RFC 8949 §4.2 Core Deterministic CBOR encoder and fail-closed decoder (`PS-CORE-02`).
//!
//! Enforces every Ring 0 canonical CBOR invariant:
//! - Shortest unsigned integer widths (no non-minimal encoding).
//! - Definite lengths only (indefinite `0x1f` rejected).
//! - Negative integers (major 1), CBOR tags (major 6), and floats / NaNs / undefined rejected.
//! - Maps sorted in strictly ascending lexicographic byte order of encoded CBOR key bytes
//!   with zero duplicate keys.
//! - Strict `bool` vs `u64` type separation.
//! - Container element count `<= 65,536`, `tstr` UTF-8 byte length `<= 65,536`, nesting depth `<= 32`.
//! - Zero trailing bytes permitted.

use crate::bounds::{MAX_CBOR_CONTAINER_LEN, MAX_CBOR_DEPTH, MAX_CBOR_TEXT_BYTES};
use crate::error::{CoreError, Result};
use crate::unicode17::is_nfc_u17;

/// Canonical Ring 0 CBOR value model (strict subset of RFC 8949 §4.2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CborValue {
    /// Major type 0: unsigned integer `0..=u64::MAX`.
    Uint(u64),
    /// Major type 2: definite-length byte string.
    Bytes(Vec<u8>),
    /// Major type 3: definite-length valid UTF-8 text string (`<= 65,536` bytes).
    Text(String),
    /// Major type 4: definite-length array (`<= 65,536` elements).
    Array(Vec<CborValue>),
    /// Major type 5: definite-length map (`<= 65,536` pairs), canonicalized on encode/decode.
    Map(Vec<(CborValue, CborValue)>),
    /// Major type 7 simple values `20` (`false`) and `21` (`true`).
    Bool(bool),
    /// Major type 7 simple value `22` (`null`).
    Null,
}

impl CborValue {
    pub fn as_u64(&self) -> Result<u64> {
        match *self {
            Self::Uint(v) => Ok(v),
            _ => Err(CoreError::InvalidCbor("expected unsigned integer".into())),
        }
    }

    pub fn as_bytes(&self) -> Result<&[u8]> {
        match self {
            Self::Bytes(b) => Ok(b),
            _ => Err(CoreError::InvalidCbor("expected byte string".into())),
        }
    }

    pub fn as_text(&self) -> Result<&str> {
        match self {
            Self::Text(s) => Ok(s),
            _ => Err(CoreError::InvalidCbor("expected text string".into())),
        }
    }

    pub fn as_array(&self) -> Result<&[CborValue]> {
        match self {
            Self::Array(a) => Ok(a),
            _ => Err(CoreError::InvalidCbor("expected CBOR array".into())),
        }
    }

    pub fn as_map(&self) -> Result<&[(CborValue, CborValue)]> {
        match self {
            Self::Map(m) => Ok(m),
            _ => Err(CoreError::InvalidCbor("expected CBOR map".into())),
        }
    }

    pub fn as_bool(&self) -> Result<bool> {
        match *self {
            Self::Bool(b) => Ok(b),
            _ => Err(CoreError::InvalidCbor("expected CBOR bool".into())),
        }
    }

    #[must_use]
    pub const fn is_null(&self) -> bool {
        matches!(self, Self::Null)
    }
}

/// Write a shortest-form CBOR type+length header (`major ∈ 0..=5`).
pub fn write_uint_header(out: &mut Vec<u8>, major: u8, val: u64) {
    let prefix = major << 5;
    if val < 24 {
        out.push(prefix | (val as u8));
    } else if val <= u8::MAX as u64 {
        out.push(prefix | 24);
        out.push(val as u8);
    } else if val <= u16::MAX as u64 {
        out.push(prefix | 25);
        out.extend_from_slice(&(val as u16).to_be_bytes());
    } else if val <= u32::MAX as u64 {
        out.push(prefix | 26);
        out.extend_from_slice(&(val as u32).to_be_bytes());
    } else {
        out.push(prefix | 27);
        out.extend_from_slice(&val.to_be_bytes());
    }
}

/// Encode a `CborValue` into RFC 8949 §4.2 deterministic CBOR bytes.
///
/// Map keys are automatically sorted in strictly ascending byte order of encoded CBOR key bytes;
/// duplicate map keys, depth `> 32`, container length `> 65,536`, and `tstr` `> 65,536` B fail closed.
pub fn encode(value: &CborValue) -> Result<Vec<u8>> {
    encode_nested(value, 0)
}

/// Encode a value that will be placed inside `depth` enclosing containers.
/// The nesting limit applies to the complete document, including its wrappers.
pub fn encode_nested(value: &CborValue, depth: usize) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    encode_into(value, depth, &mut out)?;
    Ok(out)
}

fn encode_into(value: &CborValue, depth: usize, out: &mut Vec<u8>) -> Result<()> {
    if depth >= MAX_CBOR_DEPTH {
        return Err(CoreError::InvalidCbor(
            "CBOR nesting depth exceeds 32".into(),
        ));
    }
    match value {
        CborValue::Uint(v) => write_uint_header(out, 0, *v),
        CborValue::Bytes(b) => {
            write_uint_header(out, 2, b.len() as u64);
            out.extend_from_slice(b);
        }
        CborValue::Text(s) => {
            let b = s.as_bytes();
            if b.len() > MAX_CBOR_TEXT_BYTES {
                return Err(CoreError::InvalidCbor(
                    "CBOR text string exceeds 65,536 bytes".into(),
                ));
            }
            if !is_nfc_u17(s) {
                return Err(CoreError::InvalidCbor(
                    "CBOR text string is not Unicode 17.0.0 NFC".into(),
                ));
            }
            write_uint_header(out, 3, b.len() as u64);
            out.extend_from_slice(b);
        }
        CborValue::Array(items) => {
            if items.len() > MAX_CBOR_CONTAINER_LEN {
                return Err(CoreError::InvalidCbor(
                    "CBOR array exceeds 65,536 items".into(),
                ));
            }
            write_uint_header(out, 4, items.len() as u64);
            for item in items {
                encode_into(item, depth + 1, out)?;
            }
        }
        CborValue::Map(pairs) => {
            if pairs.len() > MAX_CBOR_CONTAINER_LEN {
                return Err(CoreError::InvalidCbor(
                    "CBOR map exceeds 65,536 entries".into(),
                ));
            }
            let mut encoded_pairs: Vec<(Vec<u8>, &CborValue)> = Vec::with_capacity(pairs.len());
            for (k, v) in pairs {
                let mut kb = Vec::new();
                encode_into(k, depth + 1, &mut kb)?;
                encoded_pairs.push((kb, v));
            }
            encoded_pairs.sort_by(|a, b| a.0.cmp(&b.0));
            for w in encoded_pairs.windows(2) {
                if w[0].0 == w[1].0 {
                    return Err(CoreError::InvalidCbor("duplicate key in CBOR map".into()));
                }
            }
            write_uint_header(out, 5, encoded_pairs.len() as u64);
            for (kb, v) in encoded_pairs {
                out.extend_from_slice(&kb);
                encode_into(v, depth + 1, out)?;
            }
        }
        CborValue::Bool(false) => out.push(0xF4),
        CborValue::Bool(true) => out.push(0xF5),
        CborValue::Null => out.push(0xF6),
    }
    Ok(())
}

/// Decode strictly canonical RFC 8949 §4.2 CBOR bytes, failing closed on any non-canonical form.
pub fn decode(data: &[u8]) -> Result<CborValue> {
    let mut pos = 0usize;
    let val = decode_item(data, &mut pos, 0)?;
    if pos != data.len() {
        return Err(CoreError::InvalidCbor(format!(
            "trailing bytes after canonical CBOR item ({} remaining)",
            data.len() - pos
        )));
    }
    Ok(val)
}

/// Read the full encoded size of a canonical byte string from its header.
/// Streaming consumers need at most nine bytes, regardless of payload size.
pub fn byte_string_encoded_len(prefix: &[u8]) -> Result<u64> {
    let Some(&first) = prefix.first().filter(|&&b| b >> 5 == 2) else {
        return Err(CoreError::InvalidCbor("expected byte string header".into()));
    };
    let mut pos = 1;
    let payload = read_uint_arg(prefix, &mut pos, first & 31)?;
    payload
        .checked_add(pos as u64)
        .ok_or_else(|| CoreError::InvalidCbor("byte string length overflow".into()))
}

fn read_uint_arg(data: &[u8], pos: &mut usize, ai: u8) -> Result<u64> {
    if ai < 24 {
        Ok(u64::from(ai))
    } else if ai == 24 {
        if *pos + 1 > data.len() {
            return Err(CoreError::InvalidCbor("truncated 1-byte uint".into()));
        }
        let v = u64::from(data[*pos]);
        *pos += 1;
        if v < 24 {
            return Err(CoreError::InvalidCbor(
                "non-minimal 1-byte uint encoding".into(),
            ));
        }
        Ok(v)
    } else if ai == 25 {
        if *pos + 2 > data.len() {
            return Err(CoreError::InvalidCbor("truncated 2-byte uint".into()));
        }
        let v = u64::from(u16::from_be_bytes([data[*pos], data[*pos + 1]]));
        *pos += 2;
        if v <= u8::MAX as u64 {
            return Err(CoreError::InvalidCbor(
                "non-minimal 2-byte uint encoding".into(),
            ));
        }
        Ok(v)
    } else if ai == 26 {
        if *pos + 4 > data.len() {
            return Err(CoreError::InvalidCbor("truncated 4-byte uint".into()));
        }
        let v = u64::from(u32::from_be_bytes([
            data[*pos],
            data[*pos + 1],
            data[*pos + 2],
            data[*pos + 3],
        ]));
        *pos += 4;
        if v <= u16::MAX as u64 {
            return Err(CoreError::InvalidCbor(
                "non-minimal 4-byte uint encoding".into(),
            ));
        }
        Ok(v)
    } else if ai == 27 {
        if *pos + 8 > data.len() {
            return Err(CoreError::InvalidCbor("truncated 8-byte uint".into()));
        }
        let v = u64::from_be_bytes([
            data[*pos],
            data[*pos + 1],
            data[*pos + 2],
            data[*pos + 3],
            data[*pos + 4],
            data[*pos + 5],
            data[*pos + 6],
            data[*pos + 7],
        ]);
        *pos += 8;
        if v <= u32::MAX as u64 {
            return Err(CoreError::InvalidCbor(
                "non-minimal 8-byte uint encoding".into(),
            ));
        }
        Ok(v)
    } else {
        Err(CoreError::InvalidCbor(format!(
            "indefinite or reserved CBOR additional info {ai}"
        )))
    }
}

fn decode_item(data: &[u8], pos: &mut usize, depth: usize) -> Result<CborValue> {
    if depth >= MAX_CBOR_DEPTH {
        return Err(CoreError::InvalidCbor(
            "CBOR nesting depth exceeds 32".into(),
        ));
    }
    if *pos >= data.len() {
        return Err(CoreError::InvalidCbor(
            "unexpected EOF in CBOR stream".into(),
        ));
    }
    let ib = data[*pos];
    *pos += 1;
    let major = ib >> 5;
    let ai = ib & 0x1F;
    match major {
        0 => Ok(CborValue::Uint(read_uint_arg(data, pos, ai)?)),
        1 => Err(CoreError::InvalidCbor(
            "negative integers forbidden in Ring 0 CBOR".into(),
        )),
        2 => {
            let n = usize::try_from(read_uint_arg(data, pos, ai)?)
                .map_err(|_| CoreError::InvalidCbor("byte string length exceeds usize".into()))?;
            let end = pos
                .checked_add(n)
                .ok_or_else(|| CoreError::InvalidCbor("byte string length overflow".into()))?;
            if end > data.len() {
                return Err(CoreError::InvalidCbor("truncated CBOR byte string".into()));
            }
            let out = data[*pos..end].to_vec();
            *pos = end;
            Ok(CborValue::Bytes(out))
        }
        3 => {
            let n = usize::try_from(read_uint_arg(data, pos, ai)?)
                .map_err(|_| CoreError::InvalidCbor("text string length exceeds usize".into()))?;
            if n > MAX_CBOR_TEXT_BYTES {
                return Err(CoreError::InvalidCbor(
                    "CBOR text string exceeds 65,536 bytes".into(),
                ));
            }
            let end = pos
                .checked_add(n)
                .ok_or_else(|| CoreError::InvalidCbor("text string length overflow".into()))?;
            if end > data.len() {
                return Err(CoreError::InvalidCbor("truncated CBOR text string".into()));
            }
            let s = core::str::from_utf8(&data[*pos..end])
                .map_err(|_| CoreError::InvalidCbor("invalid UTF-8 in CBOR text string".into()))?;
            if !is_nfc_u17(s) {
                return Err(CoreError::InvalidCbor(
                    "CBOR text string is not Unicode 17.0.0 NFC".into(),
                ));
            }
            let s = s.to_owned();
            *pos = end;
            Ok(CborValue::Text(s))
        }
        4 => {
            let n = usize::try_from(read_uint_arg(data, pos, ai)?)
                .map_err(|_| CoreError::InvalidCbor("array length exceeds usize".into()))?;
            if n > MAX_CBOR_CONTAINER_LEN {
                return Err(CoreError::InvalidCbor(
                    "CBOR array exceeds 65,536 elements".into(),
                ));
            }
            let mut items = Vec::with_capacity(n.min(1024));
            for _ in 0..n {
                items.push(decode_item(data, pos, depth + 1)?);
            }
            Ok(CborValue::Array(items))
        }
        5 => {
            let n = usize::try_from(read_uint_arg(data, pos, ai)?)
                .map_err(|_| CoreError::InvalidCbor("map length exceeds usize".into()))?;
            if n > MAX_CBOR_CONTAINER_LEN {
                return Err(CoreError::InvalidCbor(
                    "CBOR map exceeds 65,536 entries".into(),
                ));
            }
            let mut pairs = Vec::with_capacity(n.min(1024));
            let mut prev_key_slice: Option<&[u8]> = None;
            for _ in 0..n {
                let k_start = *pos;
                let k = decode_item(data, pos, depth + 1)?;
                let k_slice = &data[k_start..*pos];
                if let Some(prev) = prev_key_slice {
                    if k_slice <= prev {
                        return Err(CoreError::InvalidCbor(
                            "CBOR map keys not strictly sorted by encoded bytes or duplicate"
                                .into(),
                        ));
                    }
                }
                prev_key_slice = Some(k_slice);
                let v = decode_item(data, pos, depth + 1)?;
                pairs.push((k, v));
            }
            Ok(CborValue::Map(pairs))
        }
        6 => Err(CoreError::InvalidCbor(
            "CBOR tags forbidden in Ring 0 CBOR".into(),
        )),
        7 => match ai {
            20 => Ok(CborValue::Bool(false)),
            21 => Ok(CborValue::Bool(true)),
            22 => Ok(CborValue::Null),
            _ => Err(CoreError::InvalidCbor(format!(
                "unsupported CBOR major 7 simple/float value ai={ai}"
            ))),
        },
        _ => unreachable!(),
    }
}
