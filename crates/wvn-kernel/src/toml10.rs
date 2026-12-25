//! Zero-dependency strict TOML 1.0.0 parser for `.wvn/policy.toml` (`PS-WIRE-POL-02`).
//!
//! Explicitly rejects TOML 1.1-only constructs (`\e`, `\x`, multiline inline tables, comments or
//! trailing commas inside inline tables, `HH:MM` without `:SS`) as well as non-policy value types
//! (floats, dates/times), duplicate keys, and redefined tables.

use std::collections::BTreeMap;

use wvn_core::error::{CoreError, Result};

/// Subset of TOML 1.0.0 values permitted inside `.wvn/policy.toml`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TomlValue {
    Str(String),
    Int(i64),
    Bool(bool),
    Array(Vec<TomlValue>),
    Table(BTreeMap<String, TomlValue>),
}

impl TomlValue {
    pub fn as_table(&self) -> Option<&BTreeMap<String, TomlValue>> {
        match self {
            Self::Table(m) => Some(m),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[TomlValue]> {
        match self {
            Self::Array(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_int(&self) -> Option<i64> {
        match self {
            Self::Int(n) => Some(*n),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }
}

fn toml_err(msg: impl Into<String>) -> CoreError {
    CoreError::protocol("ERR_POLICY_TOML_INVALID", msg)
}

/// Reject TOML 1.1-only syntax so all verifiers agree 100% on strict TOML 1.0.0 (`PS-WIRE-POL-02`).
pub fn reject_toml_1_1_only(text: &str) -> Result<()> {
    let bytes = text.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut stack: Vec<u8> = Vec::new();
    while i < n {
        let ch = bytes[i];
        if ch == b'#' {
            if stack.last() == Some(&b'{') {
                return Err(toml_err(
                    "TOML 1.0.0 forbids comments/newlines directly inside inline tables",
                ));
            }
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if bytes[i..].starts_with(b"\"\"\"") {
            i += 3;
            while i < n {
                if bytes[i] == b'\\' {
                    if i + 1 < n && matches!(bytes[i + 1], b'e' | b'x') {
                        return Err(toml_err("TOML 1.0.0 forbids \\e and \\x escapes"));
                    }
                    i += 2;
                    continue;
                }
                if bytes[i..].starts_with(b"\"\"\"") {
                    i += 3;
                    while i < n && bytes[i] == b'"' {
                        i += 1;
                    }
                    break;
                }
                i += 1;
            }
            continue;
        }
        if bytes[i..].starts_with(b"'''") {
            i += 3;
            let mut found = false;
            while i + 2 < n {
                if bytes[i..].starts_with(b"'''") {
                    i += 3;
                    while i < n && bytes[i] == b'\'' {
                        i += 1;
                    }
                    found = true;
                    break;
                }
                i += 1;
            }
            if !found {
                return Err(toml_err("unterminated multiline literal string"));
            }
            continue;
        }
        if ch == b'"' {
            i += 1;
            while i < n {
                if bytes[i] == b'\\' {
                    if i + 1 < n && matches!(bytes[i + 1], b'e' | b'x') {
                        return Err(toml_err("TOML 1.0.0 forbids \\e and \\x escapes"));
                    }
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                if matches!(bytes[i], b'\n' | b'\r') {
                    return Err(toml_err("newline inside basic string"));
                }
                i += 1;
            }
            continue;
        }
        if ch == b'\'' {
            i += 1;
            while i < n {
                if bytes[i] == b'\'' {
                    i += 1;
                    break;
                }
                if matches!(bytes[i], b'\n' | b'\r') {
                    return Err(toml_err("newline inside literal string"));
                }
                i += 1;
            }
            continue;
        }
        if ch == b'{' {
            stack.push(b'{');
            i += 1;
            continue;
        }
        if ch == b'}' {
            if stack.last() == Some(&b'{') {
                stack.pop();
            }
            i += 1;
            continue;
        }
        if ch == b'[' {
            stack.push(b'[');
            i += 1;
            continue;
        }
        if ch == b']' {
            if stack.last() == Some(&b'[') {
                stack.pop();
            }
            i += 1;
            continue;
        }
        if ch == b':'
            && i >= 2
            && bytes[i - 2].is_ascii_digit()
            && bytes[i - 1].is_ascii_digit()
            && i + 2 < n
            && bytes[i + 1].is_ascii_digit()
            && bytes[i + 2].is_ascii_digit()
        {
            let prev = if i >= 3 { bytes[i - 3] } else { 0 };
            if !matches!(prev, b'+' | b'-' | b':') {
                let has_secs = i + 5 < n
                    && bytes[i + 3] == b':'
                    && bytes[i + 4].is_ascii_digit()
                    && bytes[i + 5].is_ascii_digit();
                if !has_secs {
                    return Err(toml_err(
                        "TOML 1.0.0 requires seconds (:SS) in time literals",
                    ));
                }
            }
        }
        if stack.last() == Some(&b'{') {
            if matches!(ch, b'\n' | b'\r') {
                return Err(toml_err("TOML 1.0.0 forbids newlines inside inline tables"));
            }
            if ch == b',' {
                let mut k = i + 1;
                while k < n && matches!(bytes[k], b' ' | b'\t') {
                    k += 1;
                }
                if k < n && bytes[k] == b'}' {
                    return Err(toml_err(
                        "TOML 1.0.0 forbids trailing comma inside inline tables",
                    ));
                }
            }
        }
        i += 1;
    }
    Ok(())
}

/// Parse a `.wvn/policy.toml` document under strict TOML 1.0.0 rules into a root table.
pub fn parse_policy_toml(text: &str) -> Result<BTreeMap<String, TomlValue>> {
    reject_toml_1_1_only(text)?;
    let mut parser = Parser {
        src: text,
        bytes: text.as_bytes(),
        pos: 0,
    };
    parser.parse_document()
}

struct Parser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn eof(&self) -> bool {
        self.pos >= self.bytes.len()
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if b == b' ' || b == b'\t' {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn skip_ws_and_comments_and_newlines(&mut self) {
        loop {
            match self.peek() {
                Some(b' ' | b'\t' | b'\n' | b'\r') => self.pos += 1,
                Some(b'#') => {
                    while let Some(c) = self.peek() {
                        self.pos += 1;
                        if c == b'\n' {
                            break;
                        }
                    }
                }
                _ => break,
            }
        }
    }

    fn expect_line_end(&mut self) -> Result<()> {
        self.skip_ws();
        match self.peek() {
            None => Ok(()),
            Some(b'#') => {
                while let Some(c) = self.peek() {
                    self.pos += 1;
                    if c == b'\n' {
                        break;
                    }
                }
                Ok(())
            }
            Some(b'\n') => {
                self.pos += 1;
                Ok(())
            }
            Some(b'\r') => {
                self.pos += 1;
                if self.peek() == Some(b'\n') {
                    self.pos += 1;
                    Ok(())
                } else {
                    Err(toml_err("bare CR without LF in TOML"))
                }
            }
            Some(c) => Err(toml_err(format!(
                "unexpected trailing character {:?} at byte {}",
                c as char, self.pos
            ))),
        }
    }

    fn parse_document(&mut self) -> Result<BTreeMap<String, TomlValue>> {
        let mut root: BTreeMap<String, TomlValue> = BTreeMap::new();
        let mut cur_path: Vec<String> = Vec::new();
        let mut cur_is_aot = false;
        let mut explicit_tables: std::collections::BTreeSet<Vec<String>> =
            std::collections::BTreeSet::new();

        loop {
            self.skip_ws_and_comments_and_newlines();
            if self.eof() {
                break;
            }
            if self.peek() == Some(b'[') {
                if self.bytes[self.pos..].starts_with(b"[[") {
                    self.pos += 2;
                    let path = self.parse_key_path()?;
                    self.skip_ws();
                    if !self.bytes[self.pos..].starts_with(b"]]") {
                        return Err(toml_err("expected ']]' closing array-of-tables header"));
                    }
                    self.pos += 2;
                    self.expect_line_end()?;
                    ensure_array_table_slot(&mut root, &path)?;
                    cur_path = path;
                    cur_is_aot = true;
                } else {
                    self.pos += 1;
                    let path = self.parse_key_path()?;
                    self.skip_ws();
                    if self.peek() != Some(b']') {
                        return Err(toml_err("expected ']' closing table header"));
                    }
                    self.pos += 1;
                    self.expect_line_end()?;
                    if !explicit_tables.insert(path.clone()) {
                        return Err(toml_err(format!("duplicate table header [{path:?}]")));
                    }
                    ensure_table_path(&mut root, &path)?;
                    cur_path = path;
                    cur_is_aot = false;
                }
            } else {
                let key_path = self.parse_key_path()?;
                self.skip_ws();
                if self.peek() != Some(b'=') {
                    return Err(toml_err("expected '=' after key"));
                }
                self.pos += 1;
                self.skip_ws();
                let val = self.parse_value(0)?;
                self.expect_line_end()?;
                let target = navigate_current_table(&mut root, &cur_path, cur_is_aot)?;
                insert_dotted_key(target, &key_path, val)?;
            }
        }
        Ok(root)
    }

    fn parse_key_path(&mut self) -> Result<Vec<String>> {
        let mut keys = Vec::new();
        loop {
            self.skip_ws();
            keys.push(self.parse_single_key()?);
            self.skip_ws();
            if self.peek() == Some(b'.') {
                self.pos += 1;
            } else {
                break;
            }
        }
        Ok(keys)
    }

    fn parse_single_key(&mut self) -> Result<String> {
        match self.peek() {
            Some(b'"') => self.parse_basic_string(),
            Some(b'\'') => self.parse_literal_string(),
            Some(_) => {
                let start = self.pos;
                while let Some(b) = self.peek() {
                    if b.is_ascii_alphanumeric() || b == b'_' || b == b'-' {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                if self.pos == start {
                    return Err(toml_err(format!("empty key at byte {}", self.pos)));
                }
                Ok(self.src[start..self.pos].to_owned())
            }
            None => Err(toml_err("unexpected EOF while parsing key")),
        }
    }

    fn parse_value(&mut self, depth: usize) -> Result<TomlValue> {
        if depth > 32 {
            return Err(toml_err("TOML value nesting exceeds depth limit"));
        }
        self.skip_ws();
        match self.peek() {
            Some(b'"') => {
                if self.bytes[self.pos..].starts_with(b"\"\"\"") {
                    Ok(TomlValue::Str(self.parse_multiline_basic_string()?))
                } else {
                    Ok(TomlValue::Str(self.parse_basic_string()?))
                }
            }
            Some(b'\'') => {
                if self.bytes[self.pos..].starts_with(b"'''") {
                    Ok(TomlValue::Str(self.parse_multiline_literal_string()?))
                } else {
                    Ok(TomlValue::Str(self.parse_literal_string()?))
                }
            }
            Some(b'[') => self.parse_array(depth + 1),
            Some(b'{') => self.parse_inline_table(depth + 1),
            Some(_) => self.parse_bare_scalar(),
            None => Err(toml_err("unexpected EOF while parsing value")),
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<TomlValue> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        loop {
            self.skip_ws_and_comments_and_newlines();
            if self.peek() == Some(b']') {
                self.pos += 1;
                return Ok(TomlValue::Array(items));
            }
            items.push(self.parse_value(depth)?);
            self.skip_ws_and_comments_and_newlines();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(TomlValue::Array(items));
                }
                _ => return Err(toml_err("expected ',' or ']' in TOML array")),
            }
        }
    }

    fn parse_inline_table(&mut self, depth: usize) -> Result<TomlValue> {
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(TomlValue::Table(map));
        }
        loop {
            self.skip_ws();
            let kpath = self.parse_key_path()?;
            self.skip_ws();
            if self.peek() != Some(b'=') {
                return Err(toml_err("expected '=' in inline table"));
            }
            self.pos += 1;
            self.skip_ws();
            let val = self.parse_value(depth)?;
            insert_dotted_key(&mut map, &kpath, val)?;
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(TomlValue::Table(map));
                }
                _ => return Err(toml_err("expected ',' or '}' in inline table")),
            }
        }
    }

    fn parse_basic_string(&mut self) -> Result<String> {
        self.pos += 1; // '"'
        let mut out = String::new();
        while !self.eof() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                out.push(self.parse_escape()?);
                continue;
            }
            if b < 0x20 && b != b'\t' {
                return Err(toml_err("illegal control character in basic string"));
            }
            let ch = self.next_char()?;
            out.push(ch);
        }
        Err(toml_err("unterminated basic string"))
    }

    fn parse_multiline_basic_string(&mut self) -> Result<String> {
        self.pos += 3; // '"""'
        if self.peek() == Some(b'\r') && self.bytes.get(self.pos + 1) == Some(&b'\n') {
            self.pos += 2;
        } else if self.peek() == Some(b'\n') {
            self.pos += 1;
        }
        let mut out = String::new();
        while !self.eof() {
            if self.bytes[self.pos..].starts_with(b"\"\"\"") {
                self.pos += 3;
                let mut extra_quotes = 0usize;
                while self.peek() == Some(b'"') {
                    self.pos += 1;
                    extra_quotes += 1;
                }
                if extra_quotes > 2 {
                    return Err(toml_err(
                        "too many consecutive quotes at end of multiline string",
                    ));
                }
                for _ in 0..extra_quotes {
                    out.push('"');
                }
                return Ok(out);
            }
            if self.bytes[self.pos] == b'\\' {
                self.pos += 1;
                // Line-ending backslash trims whitespace and newlines.
                let mut look = self.pos;
                while look < self.bytes.len() && matches!(self.bytes[look], b' ' | b'\t') {
                    look += 1;
                }
                if look < self.bytes.len()
                    && (self.bytes[look] == b'\n'
                        || (self.bytes[look] == b'\r' && self.bytes.get(look + 1) == Some(&b'\n')))
                {
                    self.pos = look;
                    while let Some(c) = self.peek() {
                        if matches!(c, b' ' | b'\t' | b'\n' | b'\r') {
                            self.pos += 1;
                        } else {
                            break;
                        }
                    }
                    continue;
                }
                out.push(self.parse_escape()?);
                continue;
            }
            let ch = self.next_char()?;
            out.push(ch);
        }
        Err(toml_err("unterminated multiline basic string"))
    }

    fn parse_literal_string(&mut self) -> Result<String> {
        self.pos += 1; // '\''
        let start = self.pos;
        while !self.eof() {
            let b = self.bytes[self.pos];
            if b == b'\'' {
                let s = self.src[start..self.pos].to_owned();
                self.pos += 1;
                return Ok(s);
            }
            if b < 0x20 && b != b'\t' {
                return Err(toml_err("illegal control char in literal string"));
            }
            let _ = self.next_char()?;
        }
        Err(toml_err("unterminated literal string"))
    }

    fn parse_multiline_literal_string(&mut self) -> Result<String> {
        self.pos += 3; // "'''"
        if self.peek() == Some(b'\r') && self.bytes.get(self.pos + 1) == Some(&b'\n') {
            self.pos += 2;
        } else if self.peek() == Some(b'\n') {
            self.pos += 1;
        }
        let start = self.pos;
        while !self.eof() {
            if self.bytes[self.pos..].starts_with(b"'''") {
                let mut end = self.pos;
                self.pos += 3;
                let mut extra = 0usize;
                while self.peek() == Some(b'\'') {
                    self.pos += 1;
                    end += 1;
                    extra += 1;
                }
                if extra > 2 {
                    return Err(toml_err("too many quotes ending multiline literal string"));
                }
                return Ok(self.src[start..end].to_owned());
            }
            let _ = self.next_char()?;
        }
        Err(toml_err("unterminated multiline literal string"))
    }

    fn parse_escape(&mut self) -> Result<char> {
        let Some(esc) = self.peek() else {
            return Err(toml_err("unterminated escape sequence"));
        };
        self.pos += 1;
        match esc {
            b'b' => Ok('\u{0008}'),
            b't' => Ok('\t'),
            b'n' => Ok('\n'),
            b'f' => Ok('\u{000C}'),
            b'r' => Ok('\r'),
            b'"' => Ok('"'),
            b'\\' => Ok('\\'),
            b'u' => self.parse_unicode_hex(4),
            b'U' => self.parse_unicode_hex(8),
            other => Err(toml_err(format!(
                "unsupported TOML 1.0.0 escape \\{}",
                other as char
            ))),
        }
    }

    fn parse_unicode_hex(&mut self, digits: usize) -> Result<char> {
        if self.pos + digits > self.bytes.len() {
            return Err(toml_err("truncated unicode escape"));
        }
        let hex = &self.src[self.pos..self.pos + digits];
        if !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(toml_err("non-hex digit in unicode escape"));
        }
        self.pos += digits;
        let cp = u32::from_str_radix(hex, 16).map_err(|_| toml_err("invalid unicode scalar"))?;
        char::from_u32(cp).ok_or_else(|| toml_err("surrogate or out-of-range unicode scalar"))
    }

    fn next_char(&mut self) -> Result<char> {
        let ch = self.src[self.pos..]
            .chars()
            .next()
            .ok_or_else(|| toml_err("unexpected EOF"))?;
        self.pos += ch.len_utf8();
        Ok(ch)
    }

    fn parse_bare_scalar(&mut self) -> Result<TomlValue> {
        let start = self.pos;
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\t' | b'\n' | b'\r' | b'#' | b',' | b']' | b'}') {
                break;
            }
            self.pos += 1;
        }
        let tok = &self.src[start..self.pos];
        if tok == "true" {
            return Ok(TomlValue::Bool(true));
        }
        if tok == "false" {
            return Ok(TomlValue::Bool(false));
        }
        parse_toml_int(tok).map(TomlValue::Int)
    }
}

fn parse_toml_int(tok: &str) -> Result<i64> {
    if tok.is_empty() {
        return Err(toml_err("empty scalar value"));
    }
    if tok.contains('.') || tok.contains(':') || tok.starts_with("inf") || tok.starts_with("nan") {
        return Err(toml_err(format!(
            "unsupported non-policy TOML scalar {tok:?}"
        )));
    }
    let (radix, body, neg) = if let Some(rest) = tok.strip_prefix("0x") {
        (16, rest, false)
    } else if let Some(rest) = tok.strip_prefix("0o") {
        (8, rest, false)
    } else if let Some(rest) = tok.strip_prefix("0b") {
        (2, rest, false)
    } else if let Some(rest) = tok.strip_prefix('-') {
        (10, rest, true)
    } else if let Some(rest) = tok.strip_prefix('+') {
        (10, rest, false)
    } else {
        (10, tok, false)
    };
    if body.is_empty() || body.starts_with('_') || body.ends_with('_') || body.contains("__") {
        return Err(toml_err(format!("invalid TOML integer {tok:?}")));
    }
    if radix == 10 && body.len() > 1 && body.starts_with('0') {
        return Err(toml_err(format!("leading zero in TOML integer {tok:?}")));
    }
    let clean: String = body.chars().filter(|&c| c != '_').collect();
    let mag = u64::from_str_radix(&clean, radix)
        .map_err(|_| toml_err(format!("invalid TOML integer {tok:?}")))?;
    if neg {
        if mag == (i64::MAX as u64) + 1 {
            Ok(i64::MIN)
        } else if mag <= i64::MAX as u64 {
            Ok(-(mag as i64))
        } else {
            Err(toml_err("TOML integer underflow"))
        }
    } else {
        i64::try_from(mag).map_err(|_| toml_err("TOML integer overflow"))
    }
}

fn ensure_table_path(root: &mut BTreeMap<String, TomlValue>, path: &[String]) -> Result<()> {
    let mut cur = root;
    for seg in path {
        let entry = cur
            .entry(seg.clone())
            .or_insert_with(|| TomlValue::Table(BTreeMap::new()));
        match entry {
            TomlValue::Table(sub) => cur = sub,
            TomlValue::Array(arr) => match arr.last_mut() {
                Some(TomlValue::Table(sub)) => cur = sub,
                _ => return Err(toml_err(format!("path segment {seg:?} is not a table"))),
            },
            _ => return Err(toml_err(format!("path segment {seg:?} is not a table"))),
        }
    }
    Ok(())
}

fn ensure_array_table_slot(root: &mut BTreeMap<String, TomlValue>, path: &[String]) -> Result<()> {
    let (last, parents) = path
        .split_last()
        .ok_or_else(|| toml_err("empty array-of-tables path"))?;
    let mut cur = root;
    for seg in parents {
        let entry = cur
            .entry(seg.clone())
            .or_insert_with(|| TomlValue::Table(BTreeMap::new()));
        match entry {
            TomlValue::Table(sub) => cur = sub,
            TomlValue::Array(arr) => match arr.last_mut() {
                Some(TomlValue::Table(sub)) => cur = sub,
                _ => return Err(toml_err(format!("path segment {seg:?} is not a table"))),
            },
            _ => return Err(toml_err(format!("path segment {seg:?} is not a table"))),
        }
    }
    let entry = cur
        .entry(last.clone())
        .or_insert_with(|| TomlValue::Array(Vec::new()));
    match entry {
        TomlValue::Array(arr) => {
            arr.push(TomlValue::Table(BTreeMap::new()));
            Ok(())
        }
        _ => Err(toml_err(format!(
            "cannot define [[{last}]] on non-array key"
        ))),
    }
}

fn navigate_current_table<'a>(
    root: &'a mut BTreeMap<String, TomlValue>,
    path: &[String],
    is_aot: bool,
) -> Result<&'a mut BTreeMap<String, TomlValue>> {
    let mut cur = root;
    for (idx, seg) in path.iter().enumerate() {
        let is_last = idx + 1 == path.len();
        let entry = cur
            .get_mut(seg)
            .ok_or_else(|| toml_err(format!("missing table {seg:?}")))?;
        match entry {
            TomlValue::Table(sub) if !(is_last && is_aot) => cur = sub,
            TomlValue::Array(arr) => match arr.last_mut() {
                Some(TomlValue::Table(sub)) => cur = sub,
                _ => return Err(toml_err("array-of-tables entry is not a table")),
            },
            _ => return Err(toml_err(format!("key {seg:?} is not a table"))),
        }
    }
    Ok(cur)
}

fn insert_dotted_key(
    table: &mut BTreeMap<String, TomlValue>,
    keys: &[String],
    val: TomlValue,
) -> Result<()> {
    let (last, parents) = keys
        .split_last()
        .ok_or_else(|| toml_err("empty key path"))?;
    let mut cur = table;
    for seg in parents {
        let entry = cur
            .entry(seg.clone())
            .or_insert_with(|| TomlValue::Table(BTreeMap::new()));
        match entry {
            TomlValue::Table(sub) => cur = sub,
            _ => {
                return Err(toml_err(format!(
                    "dotted key parent {seg:?} collides with non-table"
                )));
            }
        }
    }
    if cur.contains_key(last) {
        return Err(toml_err(format!("duplicate TOML key {last:?}")));
    }
    cur.insert(last.clone(), val);
    Ok(())
}
