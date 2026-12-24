//! Inputs the frozen `v0.33` rules reject, or must survive, that valid vectors alone do not exercise.

use std::collections::{BTreeMap, BTreeSet};

use wvn_cas::{
    MemberKind, PackFooter, PackKind, WVNPACK_FOOTER_LEN, build_raw_pack,
    decode_local_nibble_segment, encode_local_nibble_segment, parse_and_verify_pack,
};
use wvn_core::{
    BoundedSqlInt, CborValue, Digest, FixedUlid, HashAlg, PositiveSqlInt, QueueAdmissionId,
    SegmentId, blake3_hash, cbor_encode, clean_auto_restack_3way, digest_bytes, domain_digest,
    domains, extract_markdown_code_fences, is_prose_guard_path,
};
use wvn_kernel::{
    ChangeRecord, ChangeStatus, CommitLandingItem, CredentialStatus, EnqueueParams, EnqueuedBy,
    FrameHeader, MergeTrainState, RepoCommitLanding, compute_disclosed_entry_commitments,
    compute_entries_root, entry_leaf, verify_projected_bundle_frame,
};

const B3: HashAlg = HashAlg::Blake3_256;

fn d(b: u8) -> Digest {
    Digest::new(B3, vec![b; 32]).unwrap()
}

// ---------------------------------------------------------------------------------------------
// MergeTrain admission and landing
// ---------------------------------------------------------------------------------------------

fn train_with_approved_change() -> MergeTrainState {
    let mut train = MergeTrainState::new();
    train.changes.insert(
        ("acme".into(), "chg".into()),
        ChangeRecord::new_with_head(d(1), ChangeStatus::Approved),
    );
    train
}

fn enqueue(branch: &str, qadm: u64, enqueued_by: Option<EnqueuedBy>) -> EnqueueParams {
    EnqueueParams {
        repo_id: "acme".into(),
        branch: branch.into(),
        change_id: "chg".into(),
        qadm_id: QueueAdmissionId::new(PositiveSqlInt::new(qadm).unwrap()),
        expected_rev: d(1),
        depends_on_change: None,
        co_land_group: None,
        is_writer_autonomous: enqueued_by.is_none(),
        auto_enqueue_enabled: true,
        auto_base_chain_landed: true,
        enqueued_by,
    }
}

fn bob() -> EnqueuedBy {
    EnqueuedBy {
        sponsor_id: "usr_bob".into(),
        actors: vec!["usr_bob".into()],
        key_ids: vec![d(9)],
        token_ids: vec![],
        issuer_ids: vec![],
    }
}

fn landing(is_writer_autonomous: bool, items: &[(&str, Digest)]) -> [RepoCommitLanding; 1] {
    [RepoCommitLanding {
        repo_id: "acme".into(),
        repo_alg: B3,
        branch: "main".into(),
        is_writer_autonomous,
        auto_land_enabled: true,
        items: items
            .iter()
            .map(|(change_id, revision_id)| CommitLandingItem {
                change_id: (*change_id).into(),
                revision_id: revision_id.clone(),
                landed_at_ms: 5_000,
            })
            .collect(),
    }]
}

#[test]
fn live_admission_keeps_its_caller_until_it_leaves_the_queue() {
    let mut train = train_with_approved_change();
    train.enqueue(enqueue("main", 1, Some(bob()))).unwrap();

    // Neither the writer nor a caller may replace the entry, on this branch or another one.
    for params in [
        enqueue("main", 2, None),
        enqueue("main", 2, Some(bob())),
        enqueue("release/1", 2, Some(bob())),
    ] {
        let before = train.clone();
        assert_eq!(
            train.enqueue(params).unwrap_err().code(),
            Some("ERR_CHANGE_ALREADY_QUEUED")
        );
        assert_eq!(train, before, "a rejected Enqueue must not change state");
    }

    let mut revoked = CredentialStatus::default();
    revoked.revoked_principals.insert("usr_bob".into());
    assert_eq!(
        train
            .commit_landing_group(&landing(true, &[("chg", d(1))]), &revoked, 0)
            .unwrap_err()
            .code(),
        Some("ERR_QUEUE_CALLER_REVOKED")
    );

    // A caller may re-admit after withdrawing.
    train.withdraw("acme", "main", "chg", false).unwrap();
    train.enqueue(enqueue("main", 2, Some(bob()))).unwrap();
}

#[test]
fn enqueue_records_a_caller_exactly_when_one_signed_it() {
    let mut caller_without_credentials = enqueue("main", 1, None);
    caller_without_credentials.is_writer_autonomous = false;
    let mut writer_with_credentials = enqueue("main", 1, Some(bob()));
    writer_with_credentials.is_writer_autonomous = true;
    for params in [caller_without_credentials, writer_with_credentials] {
        assert_eq!(
            train_with_approved_change().enqueue(params).unwrap_err().code(),
            Some("ERR_ENQUEUED_BY_MISMATCH")
        );
    }
}

#[test]
fn landing_requires_the_sole_head_of_a_known_change() {
    let divergent = {
        let mut train = train_with_approved_change();
        train.changes.values_mut().next().unwrap().heads.push(d(2));
        train
    };
    let abandoned = {
        let mut train = train_with_approved_change();
        train.on_abandon("acme", "chg").unwrap();
        train
    };
    let approved = train_with_approved_change;
    for (mut train, items, code) in [
        (approved(), vec![("ghost", d(1))], "ERR_CHANGE_NOT_FOUND"),
        (approved(), vec![("chg", d(66))], "ERR_EXPECTED_REV_MISMATCH"),
        (divergent, vec![("chg", d(1))], "ERR_EXPECTED_REV_MISMATCH"),
        (abandoned, vec![("chg", d(1))], "ERR_CHANGE_ABANDONED"),
        (
            approved(),
            vec![("chg", d(1)), ("chg", d(1))],
            "ERR_DUPLICATE_CHANGE_IN_WINDOW",
        ),
    ] {
        let before = train.clone();
        let err = train
            .commit_landing_group(&landing(false, &items), &CredentialStatus::default(), 0)
            .unwrap_err();
        assert_eq!(err.code(), Some(code));
        assert_eq!(train, before, "a rejected landing must not change state");
    }

    let mut train = approved();
    train
        .commit_landing_group(&landing(false, &[("chg", d(1))]), &CredentialStatus::default(), 0)
        .unwrap();
    assert!(train.changes.values().next().unwrap().is_head_landed());
}

// ---------------------------------------------------------------------------------------------
// Packs and local store names
// ---------------------------------------------------------------------------------------------

fn one_member_pack(kind: MemberKind, id: Digest, body: &[u8]) -> Vec<u8> {
    let repo = SegmentId::parse("acme").unwrap();
    let ulid = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, 1).unwrap();
    let alg = id.alg();
    build_raw_pack(&repo, kind.pack_kind(), alg, &ulid, &[(id, kind, body)])
        .unwrap()
        .0
}

/// Rewrite the footer checksum, so only the member's content ID can reveal the edit.
fn reseal(pack: &mut Vec<u8>) {
    let body_len = pack.len() - WVNPACK_FOOTER_LEN;
    let mut footer = PackFooter::parse(&pack[body_len..]).unwrap();
    pack.truncate(body_len);
    footer.pack_blake3_32 = blake3_hash(pack);
    pack.extend_from_slice(&footer.to_bytes());
}

#[test]
fn pack_members_of_every_kind_must_match_their_content_id() {
    let record = cbor_encode(&CborValue::Array(vec![CborValue::Uint(1), CborValue::Uint(7)])).unwrap();
    let signed = cbor_encode(&CborValue::Array(vec![
        CborValue::Bytes(record.clone()),
        CborValue::Array(vec![CborValue::Uint(1), CborValue::Bytes(vec![0; 8])]),
    ]))
    .unwrap();

    for alg in [HashAlg::Blake3_256, HashAlg::Sha384, HashAlg::Sha512] {
        let retired = {
            let pack = one_member_pack(MemberKind::WholeBlob, digest_bytes(alg, b"old"), b"old");
            let footer = PackFooter::parse(&pack[pack.len() - WVNPACK_FOOTER_LEN..]).unwrap();
            pack[footer.index_offset as usize..][..footer.index_len as usize].to_vec()
        };
        for kind in (1..=16).map(|k| MemberKind::from_u8(k).unwrap()) {
            let tagged = |domain: &[u8]| (domain_digest(alg, domain, &record), record.clone());
            let (id, body) = match kind {
                MemberKind::WholeBlob | MemberKind::FastCdcChunk | MemberKind::RawDict0 => {
                    (digest_bytes(alg, b"bytes"), b"bytes".to_vec())
                }
                MemberKind::SignedJobSettlement => (tagged(domains::SETTLEMENT).0, signed.clone()),
                MemberKind::SignedReceipt => (tagged(domains::RECEIPT).0, signed.clone()),
                MemberKind::RetiredWidx => {
                    (domain_digest(alg, domains::WIDX, &retired), retired.clone())
                }
                MemberKind::Tree => tagged(domains::TREE),
                MemberKind::ChunkManifest => tagged(domains::CHUNK_MANIFEST),
                MemberKind::RevisionHeader => tagged(domains::REV),
                MemberKind::IntentRecord => tagged(domains::INTENT),
                MemberKind::ScopeManifest => tagged(domains::SCOPE),
                MemberKind::CheckSpec => tagged(domains::CHECK_SPEC),
                MemberKind::EnvFingerprint => tagged(domains::ENV_FP),
                MemberKind::PolicyConfig => tagged(domains::POLICY),
                MemberKind::ScopeManifestPage => tagged(domains::SCOPE_PAGE),
                MemberKind::FileChangePage => tagged(domains::FC_PAGE),
            };
            let mut pack = one_member_pack(kind, id, &body);
            let (_, _, members) = parse_and_verify_pack(&pack, None, &BTreeMap::new())
                .unwrap_or_else(|e| panic!("{alg:?} {kind:?}: {e}"));
            assert_eq!(members.values().next(), Some(&body));

            // Edit a byte that keeps typed records canonical: the last of `record`, or of the blob.
            let edited = match kind {
                MemberKind::SignedJobSettlement | MemberKind::SignedReceipt => 3 + 2 + record.len() - 1,
                _ => 3 + body.len() - 1,
            };
            pack[edited] ^= 1;
            reseal(&mut pack);
            assert!(
                parse_and_verify_pack(&pack, None, &BTreeMap::new()).is_err(),
                "{alg:?} {kind:?} accepted bytes that do not match member_id"
            );
        }
    }
    assert_eq!(MemberKind::RawDict0.pack_kind(), PackKind::DataPack);
}

#[test]
fn local_store_names_are_a_high_and_a_low_nibble_directory() {
    let acme = SegmentId::parse("acme").unwrap();
    assert_eq!(encode_local_nibble_segment(&acme), ("gggg".into(), "bdnf".into()));

    let longest = SegmentId::parse("z".repeat(128)).unwrap();
    let (high, low) = encode_local_nibble_segment(&longest);
    assert_eq!((high.len(), low.len()), (128, 128));
    assert_eq!(decode_local_nibble_segment(&high, &low).unwrap(), longest);

    for (high, low) in [("gggg", "bdn"), ("", ""), ("gq", "ba"), ("GG", "bd"), ("c", "p")] {
        assert!(decode_local_nibble_segment(high, low).is_err(), "{high:?}/{low:?}");
    }
}

// ---------------------------------------------------------------------------------------------
// Merge and ProseGuard
// ---------------------------------------------------------------------------------------------

fn merge_on_stack(stack_bytes: usize, base: String, left: String, right: String) -> Option<String> {
    std::thread::Builder::new()
        .stack_size(stack_bytes)
        .spawn(move || clean_auto_restack_3way(base.as_bytes(), left.as_bytes(), right.as_bytes()))
        .unwrap()
        .join()
        .unwrap()
        .map(|merged| String::from_utf8(merged).unwrap())
}

#[test]
fn merge_of_many_unique_lines_does_not_exhaust_the_stack() {
    let file = |first: &str, middle: &str, last: &str| {
        let mut lines: Vec<String> = (0..40_000).map(|i| i.to_string()).collect();
        lines[0] = first.into();
        lines[20_000] = middle.into();
        lines[39_999] = last.into();
        lines.join("\n") + "\n"
    };
    let merged = merge_on_stack(
        256 * 1024,
        file("0", "mid", "end"),
        file("left 0", "mid", "left end"),
        file("0", "right mid", "end"),
    );
    assert_eq!(merged, Some(file("left 0", "right mid", "left end")));
}

#[test]
fn merge_of_deeply_nested_anchors_does_not_exhaust_the_stack() {
    // Line `k + 1` is unique only once line `k` has been used as an anchor, so each partition
    // contains exactly one more, nested, partition.
    const LEVELS: usize = 1_000;
    let file = |mark: &str, tail: &str| {
        let mut text = String::new();
        for k in 0..LEVELS {
            text += &format!("{mark}\n{}\n{k}\n", k + 1);
        }
        text += &format!("{LEVELS}\n");
        for i in 0..130 {
            text += &format!("{mark}{}\n", i % 3);
        }
        text + "keep 1\nkeep 2\n" + tail
    };
    let merged = merge_on_stack(256 * 1024, file("p", ""), file("q", ""), file("p", "right\n"));
    assert_eq!(merged, Some(file("q", "right\n")));
}

#[test]
fn prose_guard_excludes_drivers_and_agent_files_at_every_depth() {
    let drivers = BTreeSet::from(["docs/cases.md".to_owned()]);
    assert!(is_prose_guard_path("docs/guide.md", false, &drivers));
    assert!(is_prose_guard_path("docs/agents/guide.md", false, &drivers));
    for blocked in [
        "docs/cases.md",
        "skill.md/guide.md",
        "docs/AGENTS.md/guide.md",
        "docs/\u{17f}kill.md/guide.md", // U+017F folds to `s`
        "docs/Tests/guide.md",
    ] {
        assert!(!is_prose_guard_path(blocked, false, &drivers), "{blocked}");
    }
}

#[test]
fn code_fences_split_at_every_unicode_line_boundary() {
    // Every terminator opens a fence line and closes it, and protects a lone include line.
    for eol in [
        "\n", "\r\n", "\r", "\u{b}", "\u{c}", "\u{1c}", "\u{1d}", "\u{1e}", "\u{85}", "\u{2028}", "\u{2029}",
    ] {
        let md = format!("text{eol}```rust{eol}code{eol}```\nmore{eol}include_str!(\"x\"){eol}end");
        let expected = [
            format!("```rust{eol}code{eol}```\n"),
            format!("include_str!(\"x\"){eol}"),
        ];
        let blocks = extract_markdown_code_fences(md.as_bytes());
        assert_eq!(blocks, expected.map(String::into_bytes), "{eol:?}");
    }
    // Bytes that only resemble a terminator do not end a line.
    let md = b"x\x85```\nx\x80\xa8```\n";
    assert!(extract_markdown_code_fences(md).is_empty());
}

// ---------------------------------------------------------------------------------------------
// Projected bundle frames
// ---------------------------------------------------------------------------------------------

const ORDINAL: u64 = 5;

fn entry(repo: Option<&str>, tag: u64) -> CborValue {
    let scope = repo.map_or(CborValue::Null, |r| CborValue::Text(r.into()));
    CborValue::Array(vec![scope, CborValue::Uint(tag), CborValue::Array(vec![])])
}

fn disclosed(entry: &CborValue) -> CborValue {
    CborValue::Array(vec![CborValue::Uint(0), entry.clone()])
}

fn withheld(scope_tag: &Digest, body_digest: &Digest) -> CborValue {
    let stub = CborValue::Array(vec![scope_tag.to_cbor(), body_digest.to_cbor()]);
    CborValue::Array(vec![CborValue::Uint(1), stub])
}

fn projected_frame(slots: Vec<CborValue>, leaves: &[Digest]) -> Vec<u8> {
    let header = FrameHeader {
        ordinal: BoundedSqlInt::new(ORDINAL).unwrap(),
        prev_frame_digest: Some(d(3)),
        writer_epoch: PositiveSqlInt::ONE,
        writer_node_id: SegmentId::parse("node").unwrap(),
        journal_clock_ms: BoundedSqlInt::new(9).unwrap(),
        entry_count: slots.len() as u16,
        entries_root: compute_entries_root(B3, leaves).unwrap(),
    };
    let sig = CborValue::Array(vec![CborValue::Uint(1), CborValue::Bytes(vec![0; 4_627])]);
    cbor_encode(&CborValue::Array(vec![
        CborValue::Bytes(header.encode_canonical().unwrap()),
        d(4).to_cbor(),
        sig,
        CborValue::Array(slots),
    ]))
    .unwrap()
}

fn seeds() -> BTreeMap<String, [u8; 32]> {
    BTreeMap::from([("acme".into(), [1; 32]), ("web".into(), [2; 32])])
}

#[test]
fn bundle_frames_reject_co_framed_singletons() {
    let leaf = |i, e: &CborValue| {
        compute_disclosed_entry_commitments(B3, ORDINAL, i, e, &seeds()).unwrap().2
    };
    let (claim, enroll) = (entry(None, 1), entry(None, 3));
    let alone = projected_frame(vec![disclosed(&claim)], &[leaf(0, &claim)]);
    assert!(verify_projected_bundle_frame(&alone, None, &seeds()).is_ok());
    let shared = projected_frame(
        vec![disclosed(&claim), disclosed(&enroll)],
        &[leaf(0, &claim), leaf(1, &enroll)],
    );
    assert!(verify_projected_bundle_frame(&shared, None, &seeds()).is_err());

    // A withheld neighbour counts too.
    let (tag, body, web_leaf) =
        compute_disclosed_entry_commitments(B3, ORDINAL, 1, &entry(Some("web"), 11), &seeds()).unwrap();
    let hidden = projected_frame(
        vec![disclosed(&claim), withheld(&tag, &body)],
        &[leaf(0, &claim), web_leaf],
    );
    assert!(verify_projected_bundle_frame(&hidden, Some("acme"), &seeds()).is_err());
}

#[test]
fn withheld_slots_need_the_filter_seed_and_the_frame_hash_algorithm() {
    let (tag, body, leaf) =
        compute_disclosed_entry_commitments(B3, ORDINAL, 0, &entry(Some("web"), 11), &seeds()).unwrap();
    let frame = projected_frame(vec![withheld(&tag, &body)], &[leaf]);
    assert!(verify_projected_bundle_frame(&frame, Some("acme"), &seeds()).is_ok());
    assert!(verify_projected_bundle_frame(&frame, Some("web"), &seeds()).is_err());
    for filter in ["acme", "web"] {
        assert!(
            verify_projected_bundle_frame(&frame, Some(filter), &BTreeMap::new()).is_err(),
            "non-omission of {filter} is unprovable without its seed"
        );
    }

    let foreign = Digest::new(HashAlg::Sha512, vec![7; 64]).unwrap();
    for (tag, body) in [(&foreign, &body), (&tag, &foreign)] {
        let leaf = entry_leaf(B3, 0, tag, body).unwrap();
        let frame = projected_frame(vec![withheld(tag, body)], &[leaf]);
        assert!(verify_projected_bundle_frame(&frame, Some("acme"), &seeds()).is_err());
    }
}
