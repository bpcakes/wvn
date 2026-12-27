//! Normative metered `CleanAutoRestack3Way` (`MAX_MYERS_WORK_UNITS = 262_144`,
//! `MAX_PATIENCE_WORK_UNITS = 1_048_576`) and `ProseGuard` (`PS-MUT-LAND-01`).
//!
//! Bit-for-bit aligned with `MyersBudget.lean`, `PatienceAlignment.lean`, `MarkdownGuard.lean`,
//! and `docs/vectors/verify_ring0_vectors.py`.

use std::collections::{BTreeSet, HashMap};
use std::ops::Range;
use std::rc::Rc;

use crate::bounds::{MAX_MYERS_WORK_UNITS, MAX_PATIENCE_WORK_UNITS, WHOLE_BLOB_MAX_BYTES};
use crate::error::{CoreError, Result};
use crate::unicode17::simple_casefold_u17;

/// Split bytes into lines that keep their terminator (`TextLines.split`).
///
/// `ends(line, next)` decides whether `line`, up to and including its last byte, is terminated.
fn split_lines(raw: &[u8], ends: impl Fn(&[u8], Option<u8>) -> bool) -> Vec<&[u8]> {
    let mut out = Vec::new();
    let mut start = 0;
    for i in 0..raw.len() {
        if ends(&raw[start..=i], raw.get(i + 1).copied()) {
            out.push(&raw[start..=i]);
            start = i + 1;
        }
    }
    if start < raw.len() {
        out.push(&raw[start..]);
    }
    out
}

/// Merge lines end only at `\n` (`TextLines.lf`).
fn split_lines_keep_nl(raw: &[u8]) -> Vec<&[u8]> {
    split_lines(raw, |line, _| line.ends_with(b"\n"))
}

#[derive(Clone)]
struct SnakeNode {
    bx: usize,
    by: usize,
    blen: usize,
    prev: Option<Rc<SnakeNode>>,
}

/// Unlink iteratively: the derived drop recurses once per node and can exhaust the thread stack.
impl Drop for SnakeNode {
    fn drop(&mut self) {
        let mut cur = self.prev.take();
        while let Some(mut node) = cur.and_then(Rc::into_inner) {
            cur = node.prev.take();
        }
    }
}

type MatchPairsResult = Option<(Vec<(usize, usize)>, Option<usize>)>;
type DiffHunksResult = Option<(Vec<(usize, usize, usize, usize)>, Option<usize>)>;

/// Exact `MatchingBlock.myers` / `MyersBudget.limited` forward Myers search.
///
/// Charges `1` work unit per frontier point and `1` unit per matched snake line across
/// each complete wave level `0..d`, returning `None` if `budget` is exhausted.
fn myers_matching_pairs_budgeted(
    a: &[&[u8]],
    b: &[&[u8]],
    mut fuel: Option<usize>,
) -> MatchPairsResult {
    let n = a.len();
    let m = b.len();
    if n == 0 || m == 0 {
        return Some((Vec::new(), fuel));
    }
    let mut prev: Vec<(usize, usize, Option<Rc<SnakeNode>>)> = Vec::new();
    for _d in 0..=(n + m) {
        let mut starts: Vec<(usize, usize, Option<Rc<SnakeNode>>)> = Vec::new();
        if prev.is_empty() {
            starts.push((0, 0, None));
        } else {
            let c0 = &prev[0];
            starts.push((c0.0, c0.1 + 1, c0.2.clone()));
            for idx_p in 0..(prev.len() - 1) {
                let cl = &prev[idx_p];
                let cr = &prev[idx_p + 1];
                if cl.0 < cr.0 {
                    starts.push((cr.0, cr.1 + 1, cr.2.clone()));
                } else {
                    starts.push((cl.0 + 1, cl.1, cl.2.clone()));
                }
            }
            let clast = &prev[prev.len() - 1];
            starts.push((clast.0 + 1, clast.1, clast.2.clone()));
        }

        let mut ds: Vec<(usize, usize, Option<Rc<SnakeNode>>)> = Vec::with_capacity(starts.len());
        for (sx, sy, slink) in starts {
            if let Some(ref mut f) = fuel {
                if *f == 0 {
                    return None;
                }
                *f -= 1;
            }
            let mut cx = sx;
            let mut cy = sy;
            let mut rem = n.saturating_sub(cx);
            while rem > 0 && cx < n && cy < m && a[cx] == b[cy] {
                cx += 1;
                cy += 1;
                rem -= 1;
                if let Some(ref mut f) = fuel {
                    if *f == 0 {
                        return None;
                    }
                    *f -= 1;
                }
            }
            let link_out = if cx > sx {
                Some(Rc::new(SnakeNode {
                    bx: sx,
                    by: sy,
                    blen: cx - sx,
                    prev: slink,
                }))
            } else {
                slink
            };
            ds.push((cx, cy, link_out));
        }

        for (fx, fy, flink) in &ds {
            if *fx >= n && *fy >= m {
                let mut chunks_rev: Vec<(usize, usize, usize)> = Vec::new();
                let mut cur = flink.clone();
                while let Some(node) = cur {
                    chunks_rev.push((node.bx, node.by, node.blen));
                    cur = node.prev.clone();
                }
                let mut pairs = Vec::new();
                for (bx, by, blen) in chunks_rev.into_iter().rev() {
                    for t in 0..blen {
                        pairs.push((bx + t, by + t));
                    }
                }
                return Some((pairs, fuel));
            }
        }
        prev = ds;
    }
    None
}

/// Longest increasing run of lines that occur exactly once on each side, as `(index in a, index in b)`.
///
/// Exact Patience pile tie-break: `bisect_left(tails, jb)`, overwrite the pile top, unwind from the last pile.
fn unique_line_anchors(a: &[&[u8]], b: &[&[u8]]) -> Vec<(usize, usize)> {
    let mut ca: HashMap<&[u8], usize> = HashMap::with_capacity(a.len());
    for &line in a {
        *ca.entry(line).or_insert(0) += 1;
    }
    let mut cb: HashMap<&[u8], usize> = HashMap::with_capacity(b.len());
    for &line in b {
        *cb.entry(line).or_insert(0) += 1;
    }
    let mut pos_b: HashMap<&[u8], usize> = HashMap::new();
    for (j, &line) in b.iter().enumerate() {
        if cb.get(line) == Some(&1) && ca.get(line) == Some(&1) {
            pos_b.insert(line, j);
        }
    }

    // Each node is `(index in a, index in b, previous node)`; `piles` holds the node on top of each pile.
    let mut nodes: Vec<(usize, usize, Option<usize>)> = Vec::with_capacity(pos_b.len());
    let mut piles: Vec<usize> = Vec::new();
    for (ia, &line) in a.iter().enumerate() {
        let Some(&jb) = pos_b.get(line) else {
            continue;
        };
        let pos = piles.partition_point(|&top| nodes[top].1 < jb);
        let prev = pos.checked_sub(1).map(|left| piles[left]);
        if pos == piles.len() {
            piles.push(nodes.len());
        } else {
            piles[pos] = nodes.len();
        }
        nodes.push((ia, jb, prev));
    }

    let mut lcs = Vec::with_capacity(piles.len());
    let mut cur = piles.last().copied();
    while let Some(idx) = cur {
        let (ia, jb, prev) = nodes[idx];
        lcs.push((ia, jb));
        cur = prev;
    }
    lcs.reverse();
    lcs
}

/// Pending work for [`patience_myers_matching_budgeted`], in left-to-right output order.
enum AlignStep {
    /// Align `a[a_lo..a_hi]` with `b[b_lo..b_hi]`.
    Partition {
        a_lo: usize,
        a_hi: usize,
        b_lo: usize,
        b_hi: usize,
    },
    /// Emit `len` matched pairs starting at `(a, b)`.
    Matched { a: usize, b: usize, len: usize },
}

/// Exact `PatienceAlignment.matching` / `MyersBudget.matching` (`> 128` unique-line LIS + metered Myers).
///
/// Partitions nest once per anchor in the worst case, so they are kept on a heap stack rather than
/// recursed into. Partitions are aligned left to right, which fixes the order the shared budget is spent.
fn patience_myers_matching_budgeted(
    a: &[&[u8]],
    b: &[&[u8]],
    mut budget: Option<usize>,
    patience_budget: &mut Option<usize>,
) -> MatchPairsResult {
    let mut out: Vec<(usize, usize)> = Vec::new();
    let mut work = vec![AlignStep::Partition {
        a_lo: 0,
        a_hi: a.len(),
        b_lo: 0,
        b_hi: b.len(),
    }];
    while let Some(step) = work.pop() {
        let (mut a_lo, mut a_hi, mut b_lo, mut b_hi) = match step {
            AlignStep::Matched { a, b, len } => {
                out.extend((0..len).map(|i| (a + i, b + i)));
                continue;
            }
            AlignStep::Partition {
                a_lo,
                a_hi,
                b_lo,
                b_hi,
            } => (a_lo, a_hi, b_lo, b_hi),
        };
        while a_lo < a_hi && b_lo < b_hi && a[a_lo] == b[b_lo] {
            out.push((a_lo, b_lo));
            a_lo += 1;
            b_lo += 1;
        }
        let mut suffix = 0;
        while a_lo < a_hi && b_lo < b_hi && a[a_hi - 1] == b[b_hi - 1] {
            a_hi -= 1;
            b_hi -= 1;
            suffix += 1;
        }
        work.push(AlignStep::Matched {
            a: a_hi,
            b: b_hi,
            len: suffix,
        });

        let ma = &a[a_lo..a_hi];
        let mb = &b[b_lo..b_hi];
        if ma.is_empty() || mb.is_empty() {
            continue;
        }
        let span = ma.len() + mb.len();
        let anchors = if span > 128 {
            if let Some(ref mut p_fuel) = *patience_budget {
                if *p_fuel < span {
                    return None;
                }
                *p_fuel -= span;
            }
            unique_line_anchors(ma, mb)
        } else {
            Vec::new()
        };
        if anchors.is_empty() {
            let (pairs, fuel_out) = myers_matching_pairs_budgeted(ma, mb, budget)?;
            budget = fuel_out;
            out.extend(pairs.into_iter().map(|(x, y)| (a_lo + x, b_lo + y)));
            continue;
        }
        // Push right to left so the leftmost partition is popped, and charged, first.
        for (ia, jb) in anchors.into_iter().rev() {
            let (x, y) = (a_lo + ia, b_lo + jb);
            work.push(AlignStep::Partition {
                a_lo: x + 1,
                a_hi,
                b_lo: y + 1,
                b_hi,
            });
            work.push(AlignStep::Matched { a: x, b: y, len: 1 });
            a_hi = x;
            b_hi = y;
        }
        work.push(AlignStep::Partition {
            a_lo,
            a_hi,
            b_lo,
            b_hi,
        });
    }
    Some((out, budget))
}

fn canonical_edits_budgeted(
    base: &[&[u8]],
    side: &[&[u8]],
    budget: Option<usize>,
    patience_budget: &mut Option<usize>,
) -> DiffHunksResult {
    let (matches, fuel_left) =
        patience_myers_matching_budgeted(base, side, budget, patience_budget)?;
    let mut raw_hunks: Vec<(usize, usize, usize, usize)> = Vec::new();
    let mut pb = 0usize;
    let mut ps = 0usize;
    for (bi, si) in matches {
        if bi > pb || si > ps {
            raw_hunks.push((pb, bi, ps, si));
        }
        pb = bi + 1;
        ps = si + 1;
    }
    if base.len() > pb || side.len() > ps {
        raw_hunks.push((pb, base.len(), ps, side.len()));
    }
    let nb = base.len();
    let ns = side.len();
    let mut out: Vec<(usize, usize, usize, usize)> = Vec::new();
    let mut idx = 0usize;
    while idx < raw_hunks.len() {
        let (mut b1, mut b2, mut s1, mut s2) = raw_hunks[idx];
        idx += 1;
        loop {
            if idx < raw_hunks.len() && b2 == raw_hunks[idx].0 && s2 == raw_hunks[idx].2 {
                b2 = raw_hunks[idx].1;
                s2 = raw_hunks[idx].3;
                idx += 1;
                continue;
            }
            let can_shift = (b1 == b2 && s1 < s2 && b2 < nb && s2 < ns && side[s1] == side[s2])
                || (s1 == s2 && b1 < b2 && b2 < nb && s2 < ns && base[b1] == base[b2])
                || (b1 < b2
                    && s1 < s2
                    && b2 < nb
                    && s2 < ns
                    && base[b1] == base[b2]
                    && side[s1] == side[s2]);
            if can_shift {
                b1 += 1;
                b2 += 1;
                s1 += 1;
                s2 += 1;
            } else {
                break;
            }
        }
        out.push((b1, b2, s1, s2));
    }
    Some((out, fuel_left))
}

/// Normative metered `CleanAutoRestack3Way` (`PS-MUT-LAND-01`).
///
/// Shares one Myers `budget` (`MAX_MYERS_WORK_UNITS = 262_144` by default) and the pinned
/// `MAX_PATIENCE_WORK_UNITS = 1_048_576` anchor-scan allowance across both alignments;
/// refuses NUL-containing binary blobs and blobs exceeding `WHOLE_BLOB_MAX_BYTES` (`256 KiB`).
#[must_use]
pub fn clean_auto_restack_3way_budgeted(
    base_raw: &[u8],
    left_raw: &[u8],
    right_raw: &[u8],
    budget: Option<usize>,
) -> Option<(Vec<u8>, Option<usize>)> {
    clean_auto_restack_3way_with_budgets(
        base_raw,
        left_raw,
        right_raw,
        budget,
        Some(MAX_PATIENCE_WORK_UNITS),
    )
}

/// Normative metered `CleanAutoRestack3Way` with explicit Myers and Patience budgets (`PS-MUT-LAND-01`).
#[must_use]
pub fn clean_auto_restack_3way_with_budgets(
    base_raw: &[u8],
    left_raw: &[u8],
    right_raw: &[u8],
    budget: Option<usize>,
    mut patience_budget: Option<usize>,
) -> Option<(Vec<u8>, Option<usize>)> {
    if left_raw == right_raw {
        return Some((left_raw.to_vec(), budget));
    }
    if left_raw == base_raw {
        return Some((right_raw.to_vec(), budget));
    }
    if right_raw == base_raw {
        return Some((left_raw.to_vec(), budget));
    }
    if base_raw.len() > WHOLE_BLOB_MAX_BYTES
        || left_raw.len() > WHOLE_BLOB_MAX_BYTES
        || right_raw.len() > WHOLE_BLOB_MAX_BYTES
    {
        return None;
    }
    if base_raw.contains(&0) || left_raw.contains(&0) || right_raw.contains(&0) {
        return None;
    }
    let b = split_lines_keep_nl(base_raw);
    let l = split_lines_keep_nl(left_raw);
    let r = split_lines_keep_nl(right_raw);

    let (ce_l, fuel_mid) = canonical_edits_budgeted(&b, &l, budget, &mut patience_budget)?;
    let (ce_r, fuel_end) = canonical_edits_budgeted(&b, &r, fuel_mid, &mut patience_budget)?;

    let el: Vec<(usize, usize, &[&[u8]])> = ce_l
        .iter()
        .map(|&(b1, b2, s1, s2)| (b1, b2, &l[s1..s2]))
        .collect();
    let er: Vec<(usize, usize, &[&[u8]])> = ce_r
        .iter()
        .map(|&(b1, b2, s1, s2)| (b1, b2, &r[s1..s2]))
        .collect();

    let mut il = 0usize;
    let mut ir = 0usize;
    let mut out: Vec<&[u8]> = Vec::new();
    let mut cur_b = 0usize;

    while il < el.len() || ir < er.len() {
        if ir == er.len() || (il < el.len() && el[il].0 < er[ir].0 && el[il].1 < er[ir].0) {
            let (b1, b2, repl) = el[il];
            out.extend_from_slice(&b[cur_b..b1]);
            out.extend_from_slice(repl);
            cur_b = b2;
            il += 1;
            continue;
        }
        if il == el.len() || (ir < er.len() && er[ir].0 < el[il].0 && er[ir].1 < el[il].0) {
            let (b1, b2, repl) = er[ir];
            out.extend_from_slice(&b[cur_b..b1]);
            out.extend_from_slice(repl);
            cur_b = b2;
            ir += 1;
            continue;
        }
        let c_start = el[il].0.min(er[ir].0);
        let mut c_end = el[il].1.max(er[ir].1);
        let il0 = il;
        let ir0 = ir;
        let mut changed = true;
        while changed {
            changed = false;
            while il < el.len() && el[il].0 <= c_end {
                if el[il].1 > c_end {
                    c_end = el[il].1;
                    changed = true;
                }
                il += 1;
            }
            while ir < er.len() && er[ir].0 <= c_end {
                if er[ir].1 > c_end {
                    c_end = er[ir].1;
                    changed = true;
                }
                ir += 1;
            }
        }
        let mut l_slice: Vec<&[u8]> = Vec::new();
        let mut p_b = c_start;
        for &(b1, b2, repl) in &el[il0..il] {
            l_slice.extend_from_slice(&b[p_b..b1]);
            l_slice.extend_from_slice(repl);
            p_b = b2;
        }
        l_slice.extend_from_slice(&b[p_b..c_end]);

        let mut r_slice: Vec<&[u8]> = Vec::new();
        p_b = c_start;
        for &(b1, b2, repl) in &er[ir0..ir] {
            r_slice.extend_from_slice(&b[p_b..b1]);
            r_slice.extend_from_slice(repl);
            p_b = b2;
        }
        r_slice.extend_from_slice(&b[p_b..c_end]);

        if l_slice != r_slice {
            return None;
        }
        out.extend_from_slice(&b[cur_b..c_start]);
        out.extend_from_slice(&l_slice);
        cur_b = c_end;
    }
    out.extend_from_slice(&b[cur_b..]);

    let total_len: usize = out.iter().map(|s| s.len()).sum();
    let mut joined = Vec::with_capacity(total_len);
    for slice in out {
        joined.extend_from_slice(slice);
    }
    Some((joined, fuel_end))
}

/// Normative `CleanAutoRestack3Way` using the pinned `MAX_MYERS_WORK_UNITS = 262_144` budget.
#[must_use]
pub fn clean_auto_restack_3way(
    base_raw: &[u8],
    left_raw: &[u8],
    right_raw: &[u8],
) -> Option<Vec<u8>> {
    clean_auto_restack_3way_budgeted(base_raw, left_raw, right_raw, Some(MAX_MYERS_WORK_UNITS))
        .map(|(out, _)| out)
}

const PROSE_EXCLUDED_SEGMENTS: &[&str] = &[
    ".claude",
    ".codex",
    ".agents",
    ".github",
    ".cursor",
    ".wvn",
    "tests",
    "__tests__",
];

const PROSE_EXCLUDED_PREFIXES: &[&str] =
    &["agents", "claude", "gemini", "skill", "copilot", "cursor"];

/// Normative `ProseGuard` path eligibility check (`PS-MUT-LAND-01`).
///
/// `driver_paths` are the `CheckSpec.driver_blobs` paths of the landing's evidence receipts: a Markdown
/// file that drives a check is never prose. Segment exclusions apply at every depth, as the companion
/// specification requires (`ProseGuard.lean` tests the `<stem>*.md` names on the last segment only).
#[must_use]
pub fn is_prose_guard_path(path: &str, executable: bool, driver_paths: &BTreeSet<String>) -> bool {
    if executable || driver_paths.contains(path) {
        return false;
    }
    let segs: Vec<String> = path.split('/').map(simple_casefold_u17).collect();
    let base = segs[segs.len() - 1].as_str();
    if !base.ends_with(".md") || base == ".md" || base.ends_with(".test.md") {
        return false;
    }
    !segs.iter().any(|seg| {
        PROSE_EXCLUDED_SEGMENTS.contains(&seg.as_str())
            || (seg.ends_with(".md")
                && PROSE_EXCLUDED_PREFIXES
                    .iter()
                    .any(|&pfx| seg.starts_with(pfx)))
    })
}

/// Random access to an immutable file. Return the nonempty suffix of the
/// current chunk at this offset, or an empty slice only at end of file.
pub trait MarkdownSource {
    fn bytes_at(&mut self, offset: u64) -> Result<&[u8]>;
}

impl MarkdownSource for &[u8] {
    fn bytes_at(&mut self, offset: u64) -> Result<&[u8]> {
        usize::try_from(offset)
            .ok()
            .and_then(|at| self.get(at..))
            .ok_or(CoreError::BoundsViolation("Markdown offset past EOF"))
    }
}

#[derive(Default)]
struct MarkdownLine {
    marker: Option<u8>,
    run: u64,
    after_run: bool,
    has_suffix: bool,
    include: bool,
}

impl MarkdownLine {
    // Consume a line including its terminator. Only CR/LF and horizontal
    // whitespace may follow a closing marker (MarkdownGuard.fenced).
    fn read(source: &mut impl MarkdownSource, offset: &mut u64) -> Result<Self> {
        let mut line = Self::default();
        // Keep a rolling suffix for includes and Unicode terminators, even
        // when they straddle chunks. Both include names fit in 16 bytes.
        let mut suffix = 0u128;
        loop {
            let bytes = source.bytes_at(*offset)?;
            if bytes.is_empty() {
                return Ok(line);
            }
            for &byte in bytes {
                *offset += 1;
                suffix = (suffix << 8) | u128::from(byte);
                if byte == b'!' {
                    let tail = suffix.to_be_bytes();
                    line.include |=
                        tail.ends_with(b"include_str!") || tail.ends_with(b"include_bytes!");
                }
                if byte == b'\r' {
                    if source.bytes_at(*offset)?.first() == Some(&b'\n') {
                        *offset += 1;
                    }
                    return Ok(line);
                }
                if byte == b'\n' {
                    return Ok(line);
                }
                if matches!(byte, 0x0b | 0x0c | 0x1c..=0x1e)
                    || suffix & 0xffff == 0xc285
                    || matches!(suffix & 0xff_ffff, 0xe2_80_a8 | 0xe2_80_a9)
                {
                    line.has_suffix = true;
                    return Ok(line);
                }
                let space = matches!(byte, b' ' | b'\t');
                if line.marker.is_none() && space {
                    continue;
                }
                if !line.after_run && *line.marker.get_or_insert(byte) == byte {
                    line.run += 1;
                } else {
                    line.after_run = true;
                    line.has_suffix |= !space;
                }
            }
        }
    }
}

/// Return one whole protected block at a time. A long include line or an
/// unclosed fence can extend to EOF, so retain offsets instead of its bytes.
fn next_protected_range(
    source: &mut impl MarkdownSource,
    mut offset: u64,
) -> Result<Option<Range<u64>>> {
    let mut fence = None;
    loop {
        let start = offset;
        let line = MarkdownLine::read(source, &mut offset)?;
        if start == offset {
            return Ok(fence.map(|(begin, _, _)| begin..offset));
        }
        if let Some((begin, marker, width)) = fence {
            if line.marker == marker && line.run >= width && !line.has_suffix {
                return Ok(Some(begin..offset));
            }
        } else if matches!(line.marker, Some(b'`' | b'~')) && line.run >= 3 {
            fence = Some((start, line.marker, line.run));
        } else if line.include {
            return Ok(Some(start..offset));
        }
    }
}

/// Compare protected blocks exactly, including their boundaries and line
/// endings. Only the current chunk of each file needs to be resident.
pub fn same_markdown_evidence(
    before: &mut impl MarkdownSource,
    after: &mut impl MarkdownSource,
) -> Result<bool> {
    let (mut a, mut b) = (0, 0);
    loop {
        let left = next_protected_range(before, a)?;
        let right = next_protected_range(after, b)?;
        let (Some(left), Some(right)) = (&left, &right) else {
            return Ok(left.is_none() && right.is_none());
        };
        if left.end - left.start != right.end - right.start {
            return Ok(false);
        }
        a = left.start;
        b = right.start;
        while a < left.end {
            let x = before.bytes_at(a)?;
            let y = after.bytes_at(b)?;
            let n = (left.end - a).min(x.len().min(y.len()) as u64) as usize;
            if n == 0 {
                return Err(CoreError::BoundsViolation("truncated Markdown block"));
            }
            if x[..n] != y[..n] {
                return Ok(false);
            }
            a += n as u64;
            b += n as u64;
        }
    }
}

/// Extract all fenced blocks and include lines from a small in-memory document.
#[must_use]
pub fn extract_markdown_code_fences(mut md_bytes: &[u8]) -> Vec<Vec<u8>> {
    let mut blocks = Vec::new();
    let mut offset = 0;
    while let Some(range) = next_protected_range(&mut md_bytes, offset)
        .expect("slice offsets originate in the same document")
    {
        blocks.push(md_bytes[range.start as usize..range.end as usize].to_vec());
        offset = range.end;
    }
    blocks
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Segments<'a>(&'a [u8], usize);

    impl MarkdownSource for Segments<'_> {
        fn bytes_at(&mut self, offset: u64) -> Result<&[u8]> {
            let start = offset as usize;
            let end = (start + self.1 - start % self.1).min(self.0.len());
            Ok(&self.0[start..end])
        }
    }

    #[test]
    fn prose_comparison_preserves_block_boundaries_across_chunks() {
        let protected = concat!(
            "  ~~~~rust\r\nshort\n~~~\n~~~~x\n~~~~~  \r\n",
            "include_bytes!(\"file\")\u{85}",
            "start include_str!(\"file\")\u{2028}",
            "```\nunterminated",
        );
        let original = format!("docs\r{protected}");
        let revised = format!("new\u{2029}words\n{protected}");
        let altered = revised.replace("short", "other");
        assert_eq!(extract_markdown_code_fences(original.as_bytes()).len(), 4);
        for width in 1..=24 {
            let mut reader = Segments(original.as_bytes(), width);
            assert!(
                same_markdown_evidence(&mut reader, &mut Segments(revised.as_bytes(), 25 - width))
                    .unwrap()
            );
            assert!(
                !same_markdown_evidence(&mut reader, &mut Segments(altered.as_bytes(), 25 - width))
                    .unwrap()
            );
            assert!(!same_markdown_evidence(&mut reader, &mut Segments(b"", 1)).unwrap());
        }
        assert!(
            same_markdown_evidence(&mut Segments(b"text", 1), &mut Segments(b"more\ntext", 2))
                .unwrap()
        );
        assert!(
            !same_markdown_evidence(
                &mut Segments(b"include_str!(1)\n", 1),
                &mut Segments(b"include_str!(2)\n", 2)
            )
            .unwrap()
        );
    }
}
