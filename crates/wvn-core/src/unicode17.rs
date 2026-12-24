//! Pinned Unicode 17.0.0 NFC check, Simple Case-Folding (`C`+`S`), and `RepoPath` validation (`PS-CORE-04`).

use crate::error::{CoreError, Result};
use crate::unicode17_data::{U17_CCC, U17_EXP_INDEX, U17_EXP_POOL, U17_FOLD, U17_JOIN};

#[inline]
fn u17_ccc(cp: u32) -> u8 {
    match U17_CCC.binary_search_by_key(&cp, |&(k, _)| k) {
        Ok(idx) => U17_CCC[idx].1,
        Err(_) => 0,
    }
}

#[inline]
fn u17_exp(cp: u32) -> Option<&'static [u32]> {
    match U17_EXP_INDEX.binary_search_by_key(&cp, |&(k, _, _)| k) {
        Ok(idx) => {
            let (_, off, len) = U17_EXP_INDEX[idx];
            let s = usize::from(off);
            Some(&U17_EXP_POOL[s..s + usize::from(len)])
        }
        Err(_) => None,
    }
}

#[inline]
fn u17_join(first: u32, second: u32) -> Option<u32> {
    let key = u64::from(first) * 0x11_0000 + u64::from(second);
    match U17_JOIN.binary_search_by_key(&key, |&(k, _)| k) {
        Ok(idx) => Some(U17_JOIN[idx].1),
        Err(_) => None,
    }
}

#[inline]
fn u17_fold(cp: u32) -> u32 {
    match U17_FOLD.binary_search_by_key(&cp, |&(k, _)| k) {
        Ok(idx) => U17_FOLD[idx].1,
        Err(_) => cp,
    }
}

/// Exact pinned Unicode 17.0.0 NFC check (`UnicodePath.lean`, independent of host Unicode versions).
#[must_use]
pub fn is_nfc_u17(s: &str) -> bool {
    if s.is_ascii() {
        return true;
    }
    let mut dec: Vec<u32> = Vec::with_capacity(s.len());
    for ch in s.chars() {
        let c = u32::from(ch);
        if c < 128 {
            dec.push(c);
        } else if (0xAC00..0xD7A4).contains(&c) {
            let i = c - 0xAC00;
            dec.push(0x1100 + i / 588);
            dec.push(0x1161 + (i % 588) / 28);
            let t = i % 28;
            if t != 0 {
                dec.push(0x11A7 + t);
            }
        } else if let Some(seq) = u17_exp(c) {
            dec.extend_from_slice(seq);
        } else {
            dec.push(c);
        }
    }

    let n = dec.len();
    let mut i = 0;
    while i < n {
        if u17_ccc(dec[i]) > 0 {
            let mut j = i + 1;
            while j < n && u17_ccc(dec[j]) > 0 {
                j += 1;
            }
            dec[i..j].sort_by_key(|&x| u17_ccc(x));
            i = j;
        } else {
            i += 1;
        }
    }

    let mut out: Vec<u32> = Vec::with_capacity(dec.len());
    let mut first: Option<u32> = None;
    let mut marks: Vec<u32> = Vec::new();
    let mut last_d: u8 = 0;

    for c in dec {
        let d = u17_ccc(c);
        let mut comp: Option<u32> = None;
        if let Some(f) = first {
            if last_d == 0 || last_d < d {
                if (0x1100..0x1113).contains(&f) && (0x1161..0x1176).contains(&c) {
                    comp = Some(0xAC00 + ((f - 0x1100) * 21 + (c - 0x1161)) * 28);
                } else if (0xAC00..0xD7A4).contains(&f)
                    && (f - 0xAC00) % 28 == 0
                    && (0x11A8..0x11C3).contains(&c)
                {
                    comp = Some(f + (c - 0x11A7));
                } else {
                    comp = u17_join(f, c);
                }
            }
        }
        if let Some(merged) = comp {
            first = Some(merged);
        } else if d == 0 {
            if let Some(f) = first {
                out.push(f);
            }
            out.extend_from_slice(&marks);
            first = Some(c);
            marks.clear();
            last_d = 0;
        } else {
            marks.push(c);
            last_d = d;
        }
    }
    if let Some(f) = first {
        out.push(f);
    }
    out.extend_from_slice(&marks);

    let mut normalized = String::with_capacity(s.len());
    for cp in out {
        match char::from_u32(cp) {
            Some(ch) => normalized.push(ch),
            None => return false,
        }
    }
    normalized == s
}

/// Exact pinned Unicode 17.0.0 Simple Case-Folding (`C`+`S` 1-to-1 codepoint map).
///
/// Crucially, `'ß'` (`U+00DF`) maps to itself rather than `"ss"`, matching `Unicode17.lean`.
#[must_use]
pub fn simple_casefold_u17(s: &str) -> String {
    if s.is_ascii() {
        return s.to_ascii_lowercase();
    }
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        let folded = u17_fold(u32::from(ch));
        out.push(char::from_u32(folded).unwrap_or(ch));
    }
    out
}

/// Validated Unicode 17.0.0 NFC `RepoPath` (`1..=4096` UTF-8 bytes, `1..=255` B NFC segments).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RepoPath(String);

impl RepoPath {
    pub fn parse(s: impl Into<String>) -> Result<Self> {
        let s = s.into();
        validate_repo_path(&s)?;
        Ok(Self(s))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// Validate a Ring 0 `RepoPath` (`PS-CORE-04`).
pub fn validate_repo_path(path: &str) -> Result<()> {
    let bytes = path.as_bytes();
    if !(1..=4096).contains(&bytes.len())
        || bytes.contains(&0)
        || path.starts_with('/')
        || path.ends_with('/')
    {
        return Err(CoreError::InvalidIdentifier(format!(
            "invalid RepoPath {path:?}"
        )));
    }
    for seg in path.split('/') {
        let sb = seg.as_bytes();
        if !(1..=255).contains(&sb.len()) || seg == "." || seg == ".." || !is_nfc_u17(seg) {
            return Err(CoreError::InvalidIdentifier(format!(
                "invalid RepoPath segment {seg:?} in {path:?}"
            )));
        }
    }
    if !is_nfc_u17(path) {
        return Err(CoreError::InvalidIdentifier(format!(
            "RepoPath not Unicode 17.0.0 NFC: {path:?}"
        )));
    }
    Ok(())
}
