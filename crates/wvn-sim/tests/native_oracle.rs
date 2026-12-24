//! Compare Rust with the v0.33 Python cases and the compiled Lean oracle in one session.
//! Run from the workspace root with the toolchain described in `formal/README.md`.
//!
//! ```sh
//! oracle=$(mktemp -d)/wvn-spec-oracle
//! python3 -B formal/check.py --build-oracle "$oracle"
//! WVN_SPEC_ORACLE="$oracle" WVN_REQUIRE_PQC=1 cargo test --locked --release -p wvn-sim -- --include-ignored
//! ```

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

use wvn_cas::ChunkManifest;
use wvn_core::{
    BoundedSqlInt, CborValue as V, PositiveSqlInt, cbor_decode, clean_auto_restack_3way,
    clean_auto_restack_3way_budgeted, extract_markdown_code_fences, is_prose_guard_path,
};
use wvn_kernel::{ReadFreshness, ReadLeaseState};
use wvn_sim::{OracleClient, OracleReply};

fn rust_decision(op: u64, fields: &[V]) -> V {
    match (op, fields) {
        (
            207,
            [
                V::Uint(start),
                V::Uint(cursor),
                V::Uint(epoch),
                V::Bool(halted),
                V::Uint(now),
                V::Uint(floor),
                V::Uint(tip),
                V::Uint(active),
            ],
        ) => {
            let mut lease = ReadLeaseState::new(
                BoundedSqlInt::new(*cursor).unwrap(),
                PositiveSqlInt::new(*epoch).unwrap(),
                *start,
                BoundedSqlInt::ZERO,
                None,
            );
            if *halted {
                lease.halt_fenced();
            }
            let read = ReadFreshness::Ordinary {
                min_seen_ordinal: floor.checked_sub(1),
            };
            let eligible = lease.validate_post_refresh_read(read, *now).is_ok();
            let current = eligible
                && lease
                    .record_head_not_found_at(
                        BoundedSqlInt::new(*tip).unwrap(),
                        PositiveSqlInt::new(*active).unwrap(),
                        *start,
                    )
                    .is_ok();
            V::Array(vec![V::Bool(eligible), V::Bool(current)])
        }
        (213, [V::Bytes(raw)]) => V::Bool(ChunkManifest::from_cbor_bytes(raw).is_ok()),
        (353, [V::Bytes(raw)]) => V::Array(
            extract_markdown_code_fences(raw)
                .into_iter()
                .map(V::Bytes)
                .collect(),
        ),
        (
            353,
            [
                V::Bytes(name),
                V::Bool(driver),
                V::Bytes(left),
                V::Bytes(right),
            ],
        ) => {
            let path = std::str::from_utf8(name).unwrap();
            let mut drivers = BTreeSet::new();
            if *driver {
                drivers.insert(path.to_owned());
            }
            V::Bool(
                is_prose_guard_path(path, false, &drivers)
                    && extract_markdown_code_fences(left) == extract_markdown_code_fences(right),
            )
        }
        (354, [V::Bytes(base), V::Bytes(left), V::Bytes(right)]) => {
            clean_auto_restack_3way(base, left, right).map_or(V::Null, V::Bytes)
        }
        (
            374,
            [
                V::Bytes(base),
                V::Bytes(left),
                V::Bytes(right),
                V::Uint(limit),
            ],
        ) => {
            let limit = usize::try_from(*limit).unwrap();
            clean_auto_restack_3way_budgeted(base, left, right, Some(limit)).map_or(
                V::Null,
                |(result, remaining)| {
                    V::Array(vec![V::Uint(remaining.unwrap() as u64), V::Bytes(result)])
                },
            )
        }
        _ => panic!("unexpected case for oracle operation {op}"),
    }
}

#[test]
#[ignore = "requires Python and WVN_SPEC_ORACLE pointing at the built Lean executable"]
fn rust_matches_native_oracle() {
    let binary = std::env::var_os("WVN_SPEC_ORACLE").expect("set WVN_SPEC_ORACLE");
    let output = Command::new("python3")
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
        .args(["-B", "-c", include_str!("oracle_cases.py")])
        .output()
        .expect("run the v0.33 case generator");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let rows = cbor_decode(&output.stdout).unwrap();
    let mut oracle = OracleClient::spawn(Path::new(&binary)).unwrap();
    let mut counts = BTreeMap::new();
    for (i, row) in rows.as_array().unwrap().iter().enumerate() {
        let [V::Uint(op), V::Array(args), expected] = row.as_array().unwrap() else {
            panic!("bad oracle case {i}");
        };
        let rust = rust_decision(*op, args);
        assert_eq!(&rust, expected, "Python disagreement at case {i}, op {op}");
        let reply = oracle.call(*op, args).unwrap();
        assert_eq!(
            reply,
            OracleReply::Decision(rust),
            "Lean disagreement at case {i}, op {op}"
        );
        *counts.entry(*op).or_insert(0) += 1;
    }
    // Detect a missing or silently reduced input family.
    assert_eq!(
        counts,
        BTreeMap::from([(207, 336), (213, 8), (353, 830), (354, 3645), (374, 4998)])
    );
}
