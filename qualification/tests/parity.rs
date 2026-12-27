//! Generated Rust/Lean differential tests. A missing oracle or an incomplete
//! campaign is a failure, even when the ordinary workspace tests run offline.

use std::path::Path;

use wvn_core::{
    CborValue::{self as V, Array, Bool, Bytes, Uint},
    M_SQL_MAX,
    bounds::MAX_JOURNAL_CLOCK_MS,
    cbor_encode,
};
use wvn_sim::{OracleClient, OracleReply};

#[path = "../../crates/wvn-sim/tests/support/decisions.rs"]
mod decisions;

const ITERATIONS: usize = 10_000;

fn parity(oracle: &mut OracleClient, op: u64, fields: &[V]) {
    let rust = decisions::rust_decision(op, fields);
    let lean = oracle.call(op, fields).expect("native oracle transport");
    assert_eq!(lean, OracleReply::Decision(rust), "op {op}, {fields:?}");
}

fn boundary(i: u8, values: &[u64]) -> u64 {
    values[usize::from(i) % values.len()]
}

fn offset(n: u64, i: u8) -> u64 {
    match i % 4 {
        0 => n.saturating_sub(1),
        1 => n + 1,
        _ => n,
    }
}

fn log(oracle: &mut OracleClient, data: &[u8; 32]) {
    let start = u64::from(u16::from_be_bytes([data[0], data[1]])) + 1;
    let cursor = u64::from(data[2]) + 1;
    let epoch = u64::from(data[3]) + 2;
    let elapsed = boundary(
        data[4],
        &[0, 1, 9999, 10000, 10001, u64::from(data[5]) * 60],
    );
    let now = if data[6] % 8 == 1 {
        start - 1
    } else {
        start + elapsed
    };
    parity(
        oracle,
        207,
        &[
            Uint(start),
            Uint(cursor),
            Uint(epoch),
            Bool(data[7] % 8 == 1),
            Uint(now),
            Uint(offset(cursor, data[8])),
            Uint(offset(cursor, data[9])),
            Uint(offset(epoch, data[10])),
        ],
    );

    let a = boundary(
        data[11],
        &[0, cursor, M_SQL_MAX - cursor, M_SQL_MAX, M_SQL_MAX + 1],
    );
    let prior = boundary(
        data[12],
        &[0, start, MAX_JOURNAL_CLOCK_MS - 10000, MAX_JOURNAL_CLOCK_MS],
    );
    let delta = boundary(
        data[13],
        &[0, 9999, 10000, 10001, 3599999, 3600000, 3600001],
    );
    let old = boundary(data[14], &[0, epoch, M_SQL_MAX - 1, M_SQL_MAX]);
    parity(
        oracle,
        208,
        &[
            Uint(a),
            Uint(offset(cursor, data[15])),
            Uint(old),
            Uint(prior),
            Uint(offset(old + 1, data[16])),
            Uint(prior + delta),
        ],
    );
}

fn wire(oracle: &mut OracleClient, data: &[u8; 32]) {
    let alg = u64::from(data[17] % 3 + 1);
    let width = [0, 32, 48, 64][alg as usize];
    let digest = Array(vec![
        Uint(alg),
        Bytes(vec![data[18]; offset(width, data[19]) as usize]),
    ]);
    let mut raw = cbor_encode(&digest).unwrap();
    match data[20] % 6 {
        0 => raw = data.to_vec(),
        1 => raw.truncate(usize::from(data[21]) % raw.len()),
        2 => raw.push(data[22]),
        _ => {}
    }
    parity(oracle, 203, &[Uint(0), Bytes(raw.clone())]);
    parity(oracle, 203, &[Uint(1), Bytes(raw)]);
    let kind = data[27] % 16 + 1;
    let category = if (3..=5).contains(&kind) { 2 } else { 1 };
    let mut member = vec![1, 0, kind];
    let len = usize::from(data[25] % 32 + 1);
    member.extend_from_slice(&data[..len]);
    match data[23] % 8 {
        0 => member[0] = 0,
        1 => member[1] = 1,
        2 => member[1] = 3,
        3 => member[2] ^= 1,
        _ => {}
    }
    let category = if data[26] % 8 == 1 {
        3 - category
    } else {
        category
    };
    parity(
        oracle,
        211,
        &[
            Uint(category),
            Uint(alg),
            Uint(u64::from(kind)),
            Uint(offset(len as u64, data[28])),
            Bytes(member),
        ],
    );
}

fn manifest(oracle: &mut OracleClient, data: &[u8; 32]) {
    // All chunks in this repository share the same configured hash family.
    // Operation 213 checks the wire shape, lengths, and the sum of sizes.
    let alg = u64::from(data[0] % 3 + 1);
    let digest = |i| {
        Array(vec![
            Uint(alg),
            Bytes(vec![data[i]; [0, 32, 48, 64][alg as usize]]),
        ])
    };
    let mut total = 0;
    let mut chunks = Vec::new();
    for i in 0..usize::from(data[1] % 5) {
        let n = boundary(
            data[i + 2],
            &[0, 1, 262143, 262144, 262145, 1048576, 4194304, 4194305],
        );
        total += n;
        chunks.push(Array(vec![digest(i + 8), Uint(n)]));
    }
    let raw = Array(vec![
        Uint(1),
        digest(7),
        Uint(offset(total, data[6])),
        Array(chunks),
    ]);
    parity(oracle, 213, &[Bytes(cbor_encode(&raw).unwrap())]);
}

fn family(oracle: &mut OracleClient, data: &[u8; 32]) {
    use wvn_core::SigAlg::{MlDsa87, SlhDsaShake256s};
    let key = if data[10] & 1 == 0 {
        MlDsa87
    } else {
        SlhDsaShake256s
    };
    let signature = if data[11] & 1 == 0 {
        MlDsa87
    } else {
        SlhDsaShake256s
    };
    let encode = |alg: u64, width: usize, delta: u8, fill: u8| {
        let len = offset(width as u64, delta) as usize;
        Bytes(cbor_encode(&Array(vec![Uint(alg), Bytes(vec![fill; len])])).unwrap())
    };
    parity(
        oracle,
        215,
        &[
            encode(key as u64, key.pk_len(), data[12], data[13]),
            encode(signature as u64, signature.sig_len(), data[14], data[15]),
        ],
    );
}

fn paths(oracle: &mut OracleClient, data: &[u8; 32]) {
    let names = ["a", "aa", "a!b", "b", "é", "α", ".wvn", "policy.toml"];
    let name = |b| names[usize::from(b) % names.len()];
    let segments = &data[..usize::from(data[4] % 4) + 1];
    let path: Vec<_> = segments.iter().copied().map(name).collect();
    let raw = |s: &str| Bytes(s.as_bytes().to_vec());
    let patterns = [
        "*", "**", "a/*", "a/**/b", "*é*", "**/b", "!a/**", "!**", "aa", ".wvn/**", "!a!b",
    ];
    let rules = data[5..5 + usize::from(data[10] % 6)]
        .iter()
        .map(|&i| raw(patterns[usize::from(i) % patterns.len()]))
        .collect();
    parity(
        oracle,
        218,
        &[
            Bool(data[11] % 8 == 1),
            Array(rules),
            Array(path.iter().map(|s| raw(s)).collect()),
        ],
    );

    let full = path.join("/");
    let grant = |i: u8| match i % 7 {
        0 => Array(vec![]),
        1 => Array(vec![V::Null]),
        2 => Array(vec![raw(path[0])]),
        3 => Array(vec![raw(&full)]),
        4 => Array(vec![raw("a"), raw("a/b")]),
        _ => Array(vec![raw(name(i))]),
    };
    let mut touched = vec![raw(&full)];
    if data[12] % 2 == 1 {
        touched.push(raw(name(data[13])));
    }
    parity(
        oracle,
        229,
        &[grant(data[14]), grant(data[15]), Array(touched)],
    );
}

// Verify the journal limits by width, including cases where one named
// projection exceeds both the unfiltered and all-foreign projections.
fn projections(oracle: &mut OracleClient, data: &[u8; 32]) {
    use wvn_core::HashAlg;
    use wvn_kernel::frame::ProjectionBudget;
    let alg = HashAlg::from_u8(data[0] % 3 + 1).unwrap();
    let names = ["acme", "payroll", "web", "absent"];
    let mut slots = Vec::new();
    let mut cells = Vec::new();
    let count = usize::from(data[1] % 15) + 1;
    let mut total = 0;
    for i in 0..count {
        let repo = names[..3].get(usize::from(data[2 * i + 2] % 4)).copied();
        let width = usize::from(data[2 * i + 3]) + 3;
        total += 2 + width;
        slots.push((repo, width));
        cells.push(Array(vec![
            repo.map_or(V::Null, |s| Bytes(s.as_bytes().to_vec())),
            Uint(width as u64),
        ]));
    }
    let fixed = (1 << 24) - total + usize::from(data[31]) - 128;
    let budget = ProjectionBudget::from_widths(fixed, alg, &slots).unwrap();
    let mut sizes = vec![
        Uint(budget.full_size() as u64),
        Uint(budget.other_size() as u64),
    ];
    sizes.extend(
        names
            .iter()
            .map(|name| Uint(budget.filtered_size(name).unwrap() as u64)),
    );
    let fields = [
        Uint(fixed as u64),
        Uint(alg.width() as u64),
        Array(cells),
        Array(names.map(|s| Bytes(s.as_bytes().to_vec())).to_vec()),
    ];
    let decision = Array(vec![Bool(budget.finish().is_ok()), Array(sizes)]);
    assert_eq!(
        oracle.call(326, &fields).unwrap(),
        OracleReply::Decision(decision),
        "projection {fields:?}"
    );
}

fn incarnation(oracle: &mut OracleClient, data: &[u8; 32]) {
    use wvn_core::{PositiveSqlInt, decode_fixed_ulid, encode_fixed_ulid};
    let epoch = boundary(data[0], &[0, 1, 2, M_SQL_MAX - 1, u64::from(data[1])]);
    let counter = u64::from_be_bytes(data[2..10].try_into().unwrap());
    let mut key = encode_fixed_ulid(epoch, counter).unwrap().into_bytes();
    if data[10] % 4 == 1 {
        key[usize::from(data[11]) % 26] = b'I';
    }
    let target = offset(epoch, data[12]);
    let serial = std::str::from_utf8(&key).unwrap();
    let expected = decode_fixed_ulid(serial).map_or(V::Null, |(writer, n)| {
        let ok = writer == target
            && PositiveSqlInt::new(writer).is_ok()
            && n != 0
            && encode_fixed_ulid(writer, n).is_ok_and(|s| s == serial);
        Array(vec![Bool(ok), Uint(writer), Uint(n)])
    });
    assert_eq!(
        oracle.call(245, &[Uint(target), Bytes(key)]).unwrap(),
        OracleReply::Decision(expected)
    );
}
fn pages(oracle: &mut OracleClient, data: &[u8; 32]) {
    let mut runs = Vec::new();
    for pair in data[..8].chunks_exact(2) {
        let rows = u64::from(pair[0]) + 1;
        let width = boundary(pair[1], &[1, 14, 1042, 3873, 65536, 99999, 100000, 100001]);
        runs.push(Array(vec![Uint(rows), Uint(width)]));
    }
    parity(oracle, 342, &[Array(runs)]);

    let mut layout = Vec::new();
    for row in data[8..20]
        .chunks_exact(6)
        .take(usize::from(data[20] % 2 + 1))
    {
        let mut columns = Vec::new();
        for pair in row.chunks_exact(2) {
            let count = u64::from(pair[0] % 6);
            let width = boundary(
                pair[1],
                &[1, 47, 160, 209, 4096, 1 << 22, (1 << 24) - 6, 1 << 24],
            );
            columns.push(Array(vec![Bool(true), Uint(count), Uint(width)]));
        }
        layout.push(Array(columns));
    }
    parity(oracle, 362, &[Array(layout)]);
}

fn text(oracle: &mut OracleClient, data: &[u8; 32]) {
    let lines: &[&[u8]] = &[
        b"a\n",
        b"b\n",
        b"~~~\n",
        b"  ```rs\n",
        b"```\n",
        b"\r\n",
        b"\t",
        b"    ",
        b"z",
    ];
    let doc = |slice: &[u8]| {
        slice
            .iter()
            .flat_map(|i| lines[usize::from(*i) % lines.len()])
            .copied()
            .collect::<Vec<_>>()
    };
    let base = doc(&data[..8]);
    let mut left = base.clone();
    let mut right = base.clone();
    left.splice(..usize::from(data[8]) % base.len(), doc(&data[9..13]));
    right.splice(usize::from(data[13]) % base.len().., doc(&data[14..18]));
    parity(oracle, 353, &[Bytes(left.clone())]);
    let args = [Bytes(base), Bytes(left), Bytes(right)];
    parity(oracle, 354, &args);
    let mut budgeted = args.to_vec();
    budgeted.push(Uint(u64::from(data[18])));
    parity(oracle, 374, &budgeted);
}

#[test]
fn generated_decisions_match_native_lean() {
    let binary = std::env::var_os("WVN_SPEC_ORACLE").expect("set WVN_SPEC_ORACLE");
    let mut oracle = OracleClient::spawn(Path::new(&binary)).expect("spawn native Lean");
    // Regression for the counter-domain boundary in LogBounds.claimOK.
    parity(
        &mut oracle,
        208,
        &[
            Uint(M_SQL_MAX + 1),
            Uint(223),
            Uint(0),
            Uint(0),
            Uint(1),
            Uint(10001),
        ],
    );
    let mut cases = 0usize;
    bolero::check!()
        .with_iterations(ITERATIONS)
        .with_type::<[u8; 32]>()
        .for_each(|data| {
            log(&mut oracle, data);
            wire(&mut oracle, data);
            manifest(&mut oracle, data);
            family(&mut oracle, data);
            paths(&mut oracle, data);
            projections(&mut oracle, data);
            incarnation(&mut oracle, data);
            pages(&mut oracle, data);
            text(&mut oracle, data);
            cases += 1;
        });
    assert!(cases >= ITERATIONS, "only ran {cases} generated inputs");
    eprintln!(
        "PASS {cases} Bolero inputs, {} native decisions",
        16 * cases
    );
}
