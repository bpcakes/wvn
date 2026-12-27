//! Compare Rust with the v0.34 Python cases and the compiled Lean oracle in one session.
//! Run from the workspace root with the toolchain described in `formal/README.md`.
//!
//! ```sh
//! oracle=$(mktemp -d)/wvn-spec-oracle
//! python3 -B formal/check.py --build-oracle "$oracle"
//! WVN_SPEC_ORACLE="$oracle" WVN_REQUIRE_PQC=1 cargo test --locked --release -p wvn-sim -- --include-ignored
//! ```

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

use wvn_core::{CborValue as V, cbor_decode};
use wvn_sim::{OracleClient, OracleReply};

#[path = "support/decisions.rs"]
mod decisions;
use decisions::rust_decision;

#[test]
#[ignore = "requires Python and WVN_SPEC_ORACLE pointing at the built Lean executable"]
fn rust_matches_native_oracle() {
    let binary = std::env::var_os("WVN_SPEC_ORACLE").expect("set WVN_SPEC_ORACLE");
    let output = Command::new("python3")
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
        .args(["-B", "-c", include_str!("oracle_cases.py")])
        .output()
        .expect("run the v0.34 case generator");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let rows = cbor_decode(&output.stdout).unwrap();
    let mut decisions = Vec::with_capacity(rows.as_array().unwrap().len());
    let mut counts = BTreeMap::new();
    for (i, row) in rows.as_array().unwrap().iter().enumerate() {
        let [V::Uint(op), V::Array(args), expected] = row.as_array().unwrap() else {
            panic!("bad oracle case {i}");
        };
        let rust = rust_decision(*op, args);
        assert_eq!(&rust, expected, "Python disagreement at case {i}, op {op}");
        decisions.push((*op, args, rust));
        *counts.entry(*op).or_insert(0) += 1;
    }
    let mut oracle = OracleClient::spawn(Path::new(&binary)).unwrap();
    for (i, (op, args, rust)) in decisions.into_iter().enumerate() {
        let reply = oracle.call(op, args).unwrap();
        assert_eq!(
            reply,
            OracleReply::Decision(rust),
            "Lean disagreement at case {i}, op {op}"
        );
    }
    // Detect a missing or silently reduced input family.
    assert_eq!(
        counts,
        BTreeMap::from([
            (203, 47),
            (207, 336),
            (208, 160),
            (211, 144),
            (213, 8),
            (215, 4),
            (218, 722),
            (229, 112),
            (342, 19),
            (353, 847),
            (354, 3651),
            (362, 32),
            (374, 5006),
            (391, 328),
        ])
    );
}
