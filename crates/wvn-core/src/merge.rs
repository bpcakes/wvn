//! Normative metered `CleanAutoRestack3Way` (`MAX_MYERS_WORK_UNITS = 262_144`,
//! `MAX_PATIENCE_WORK_UNITS = 1_048_576`) and `ProseGuard` (`PS-MUT-LAND-01`).
//!
//! Bit-for-bit aligned with `MyersBudget.lean`, `PatienceAlignment.lean`, `MarkdownGuard.lean`,
//! and `docs/vectors/verify_ring0_vectors.py`.

use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use crate::bounds::{MAX_MYERS_WORK_UNITS, MAX_PATIENCE_WORK_UNITS, WHOLE_BLOB_MAX_BYTES};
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

/// Prose lines end at every Unicode line boundary, with CRLF as one terminator (`TextLines.unicode`).
fn split_lines_unicode(raw: &[u8]) -> Vec<&[u8]> {
    split_lines(raw, |line, next| match line {
        [.., b'\n' | 0x0B | 0x0C | 0x1C..=0x1E] => true,
        [.., b'\r'] => next != Some(b'\n'),
        // U+0085 NEL, U+2028 LS, U+2029 PS
        [.., 0xC2, 0x85] | [.., 0xE2, 0x80, 0xA8 | 0xA9] => true,
        _ => false,
    })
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

/// Extract all fenced code blocks (matching exact opening `` ```... `` / `~~~...` length `>= 3`)
/// and `include_str!` / `include_bytes!` lines (`MarkdownGuard.fenced`).
#[must_use]
pub fn extract_markdown_code_fences(md_bytes: &[u8]) -> Vec<Vec<u8>> {
    let mut blocks: Vec<Vec<u8>> = Vec::new();
    let mut fence_ch: Option<u8> = None;
    let mut fence_len = 0usize;
    let mut cur: Vec<u8> = Vec::new();

    for line in split_lines_unicode(md_bytes) {
        let stripped = trim_leading_space_tab(line);
        if let Some(fch) = fence_ch {
            cur.extend_from_slice(line);
            let body = trim_trailing_ws(stripped);
            if body.len() >= fence_len && body.iter().all(|&b| b == fch) {
                blocks.push(core::mem::take(&mut cur));
                fence_ch = None;
                fence_len = 0;
            }
        } else if stripped.starts_with(b"```") || stripped.starts_with(b"~~~") {
            let ch = stripped[0];
            let k = stripped.iter().take_while(|&&b| b == ch).count();
            fence_ch = Some(ch);
            fence_len = k;
            cur.clear();
            cur.extend_from_slice(line);
        } else if contains_subslice(line, b"include_str!")
            || contains_subslice(line, b"include_bytes!")
        {
            blocks.push(line.to_vec());
        }
    }
    if !cur.is_empty() {
        blocks.push(cur);
    }
    blocks
}

fn trim_leading_space_tab(mut s: &[u8]) -> &[u8] {
    while let Some(&b) = s.first() {
        if b == b' ' || b == b'\t' {
            s = &s[1..];
        } else {
            break;
        }
    }
    s
}

fn trim_trailing_ws(mut s: &[u8]) -> &[u8] {
    while let Some(&b) = s.last() {
        if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
            s = &s[..s.len() - 1];
        } else {
            break;
        }
    }
    s
}

fn contains_subslice(haystack: &[u8], needle: &[u8]) -> bool {
    haystack.windows(needle.len()).any(|w| w == needle)
}
