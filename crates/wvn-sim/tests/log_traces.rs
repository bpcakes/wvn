//! Replay the writer decisions in the pinned five-second LogAppenderMachine
//! traces. Python only translates the repository's JSON fixture to CBOR.

use std::{path::Path, process::Command};
use wvn_core::{
    BoundedSqlInt as N, CborValue as V, HashAlg, PositiveSqlInt, SegmentId, cbor_decode,
    digest_bytes,
};
use wvn_kernel::{
    ClockChainState, EntryFootprint, FootprintKey, FrameClockClass, JournalReplayState,
    ReadFreshness, ReadLeaseState, assert_frame_disjoint,
};

const TICK: u64 = 5_000;

fn field<'a>(object: &'a V, name: &str) -> &'a V {
    &object
        .as_map()
        .unwrap()
        .iter()
        .find(|(k, _)| k.as_text() == Ok(name))
        .unwrap()
        .1
}

// Return the first action for which a safe writer diverges from the trace.
// The outgoing reader retains its certificate across the new owner's claim.
fn first_divergence(steps: &[V]) -> Option<&str> {
    let len = N::new(1).unwrap();
    let mut old = ReadLeaseState::new(len, PositiveSqlInt::ONE, 0, N::ZERO, None);
    let mut incoming = old.clone();
    let mut chain = ClockChainState::from_genesis(N::ZERO);
    let mut log_len = 1;
    let mut now = 0;
    for step in &steps[1..] {
        let action = field(step, "action").as_text().unwrap();
        let state = field(step, "state");
        let num = |k| field(state, k).as_u64().unwrap();
        let flag = |k| field(state, k).as_bool().unwrap();
        match action {
            "Tick" => now += TICK,
            "Offer" => {
                let mut a = EntryFootprint::new();
                let mut b = EntryFootprint::new();
                a.write(FootprintKey::RepoSeq("r".into(), "x".into()));
                let key = if flag("overlap") { "x" } else { "y" };
                b.write(FootprintKey::RepoSeq("r".into(), key.into()));
                let width = if assert_frame_disjoint(&[a, b]).is_ok() {
                    2
                } else {
                    1
                };
                if width != num("width") {
                    return Some(action);
                }
                log_len += 1;
                old.record_tip_advanced(N::new(log_len).unwrap(), N::ZERO, now)
                    .unwrap();
                old.record_head_not_found_at(old.applied_log_len, old.held_epoch, now)
                    .unwrap();
            }
            "Claim" => {
                let clock = N::new(num("clock") * TICK).unwrap();
                if let Err(e) =
                    chain.validate_and_advance(clock, FrameClockClass::ClaimWriterEpoch, 0)
                {
                    assert_eq!(e.code(), Some("ERR_TAKEOVER_CLOCK_TOO_SMALL"));
                    return Some(action);
                }
                log_len += 1;
                incoming
                    .record_takeover(
                        N::new(log_len).unwrap(),
                        PositiveSqlInt::new(2).unwrap(),
                        clock,
                        now,
                    )
                    .unwrap();
            }
            "RejectOld" => {
                let mut journal = JournalReplayState::new(None);
                journal.cur_epoch = incoming.held_epoch.get();
                journal.epoch_owner.insert(journal.cur_epoch, "new".into());
                journal.frame_digests =
                    vec![digest_bytes(HashAlg::Blake3_256, b"tip"); log_len as usize];
                let entry = V::Array(vec![V::Null, V::Uint(9), V::Array(vec![])]);
                let err = journal
                    .propose_header(
                        SegmentId::parse("old").unwrap(),
                        chain.prev_clock_ms,
                        &[entry],
                    )
                    .unwrap_err();
                assert_eq!(err.code(), Some("ERR_WRITER_FENCED"));
                if num("len") != log_len {
                    return Some(action);
                }
            }
            "Revoke" => log_len += 1,
            "Refresh" => old.record_head_not_found(now).unwrap(),
            "Halt" => old.halt_fenced(),
            "Acknowledge" => {
                if !incoming.can_acknowledge_security_narrowing(now) {
                    return Some(action);
                }
            }
            "Serve" | "Deny" => {
                let read = ReadFreshness::Ordinary {
                    min_seen_ordinal: flag("minimum").then_some(log_len - 1),
                };
                let can_serve = old.requires_inline_refresh(read, now) == Ok(false);
                assert_eq!(old.validate_post_refresh_read(read, now).is_ok(), can_serve);
                if can_serve != (action == "Serve") {
                    return Some(action);
                }
            }
            other => panic!("missing LogAppenderMachine action {other}"),
        }
        assert_eq!(log_len, num("len"));
        assert_eq!(now, num("tick") * TICK);
        assert_eq!(chain.prev_clock_ms.get(), num("clock") * TICK);
        assert_eq!(old.applied_log_len.get(), num("cursor"));
        assert_eq!(old.halted, flag("halted"));
        assert_eq!(incoming.held_epoch.get(), num("epoch"));
    }
    None
}

#[test]
#[ignore = "requires Python and the checked-in TLC corpus"]
fn log_appender_controls_and_witnesses() {
    let output = Command::new("python3")
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
        .args([
            "-B",
            "-c",
            r#"
from formal.runner.wire import encode
import json, sys
with open("formal/traces/corpus.json", "rb") as source:
    cases = json.load(source)["traces"]
sys.stdout.buffer.write(encode([c for c in cases if c["model"] == "LogAppenderMachine"]))
"#,
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let corpus = cbor_decode(&output.stdout).unwrap();
    let cases = corpus.as_array().unwrap();
    let mut counts = (0, 0);
    for case in cases {
        let id = field(case, "id").as_text().unwrap();
        let expected = match field(case, "mode").as_text().unwrap() {
            "Safe" => None,
            "Expired" | "AtBoundary" | "IgnoreCursor" | "StrictGreater" => Some("Serve"),
            "EarlyAck" => Some("Acknowledge"),
            "IgnoreEpoch" => Some("RejectOld"),
            "ShortClock" => Some("Claim"),
            "SameFrame" => Some("Offer"),
            mode => panic!("unknown mode {mode}"),
        };
        let observed = first_divergence(field(case, "steps").as_array().unwrap());
        assert_eq!(observed, expected, "{id}");
        if observed.is_none() {
            counts.0 += 1;
        } else {
            counts.1 += 1;
        }
    }
    assert_eq!(counts, (7, 8));
}
