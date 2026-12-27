//! End-to-end atomic two-pass journal replay (`apply_frame`) and bounded-memory streaming
//! `WVNBNDL1` bundle verification tests (both self-contained Rust PQC histories and live
//! cross-verification against the signed 16-frame reference store and 4 reference bundles).

use std::collections::BTreeMap;
use std::fs::File;
use std::io::{BufReader, Cursor};
use std::path::Path;
use std::process::Command;

use wvn_cas::{
    CatalogedPackMeta, MemberKind, PackKind, ZstdCodec, build_raw_pack,
    encode_local_nibble_segment, partition_bundle_meta_pages,
};
use wvn_core::{
    BoundedSqlInt, CborValue, CoreError, Digest, FixedUlid, HashAlg, PositiveSqlInt, SegmentId,
    SigAlg, blake3_xof, cbor_encode, digest_bytes, domain_digest, domains, hex_decode,
};
use wvn_kernel::{
    FrameHeader, JournalReplayState, compute_disclosed_entry_commitments, compute_entries_root,
    compute_logged_request_hash,
};
use wvn_sim::{OpenSslPqcKeypair, OpenSslPqcVerifier};
use wvn_verify::{SystemZstdCodec, verify_portable_bundle_reader, verify_store_directory};

const B3: HashAlg = HashAlg::Blake3_256;

/// Independently recompute the commitments sent to Lean's KernelEvent.inspect.
fn check_event(
    raw: &[u8],
    previous: &mut BTreeMap<SegmentId, Digest>,
    oracle: Option<&mut wvn_sim::OracleClient>,
) -> wvn_kernel::KernelTraceEvent {
    use CborValue::{Array, Bool, Bytes, Text, Uint};
    use wvn_kernel::{KernelTraceEvent, TraceKind};
    use wvn_sim::OracleReply;

    let event = KernelTraceEvent::decode_canonical(raw).unwrap();
    assert_eq!(event.encode_canonical().unwrap(), raw);
    let projection = event.abstract_projection.as_map().unwrap();
    let get = |field: &str| {
        &projection
            .iter()
            .find(|(k, _)| k == &Text(field.into()))
            .unwrap()
            .1
    };
    let name = event.machine.as_str();
    let cfg = get("cfg_sha256").as_text().unwrap();
    let tla = get("tla_sha256").as_text().unwrap();
    let pin = format!(r#""{name}":{{"cfg_sha256":"{cfg}","tla_sha256":"{tla}""#);
    assert!(
        include_str!("../../../formal/traces/corpus.json")
            .lines()
            .next()
            .unwrap()
            .contains(&pin)
    );
    let before = get("before");
    let after = get("after");
    assert_eq!(
        matches!(event.trace_kind, TraceKind::Action(_)),
        before != after
    );
    if let Some(prior) = previous.insert(event.machine.clone(), event.post_state_digest.clone()) {
        assert_eq!(prior, event.pre_state_digest);
    }
    let mut points = Vec::new();
    for (state, expected) in [
        (before, &event.pre_state_digest),
        (after, &event.post_state_digest),
    ] {
        let bytes = cbor_encode(state).unwrap();
        let digest = digest_bytes(HashAlg::Sha384, &bytes);
        assert_eq!(&digest, expected);
        let point = Array(vec![Uint(2), Bytes(bytes), Bytes(digest.bytes().to_vec())]);
        if !points.contains(&point) {
            points.push(point);
        }
    }
    if let Some(oracle) = oracle {
        let obs = Array(points);
        assert_eq!(
            oracle
                .call(216, &[Bytes(raw.to_vec()), obs.clone()])
                .unwrap(),
            OracleReply::Decision(Bool(true))
        );
        let mut bad = event.clone();
        bad.pre_state_digest = digest_bytes(HashAlg::Sha384, b"wrong cut");
        assert_eq!(
            oracle
                .call(216, &[Bytes(bad.encode_canonical().unwrap()), obs])
                .unwrap(),
            OracleReply::Decision(Bool(false))
        );
    }
    event
}

fn pqc_verifier_or_skip() -> Option<OpenSslPqcVerifier> {
    match OpenSslPqcVerifier::discover() {
        Ok(v) => Some(v),
        Err(err) if std::env::var_os("WVN_REQUIRE_PQC").is_none() => {
            eprintln!("Skipping PQC replay test ({err})");
            None
        }
        Err(err) => panic!("WVN_REQUIRE_PQC=1 set, but OpenSSL PQC unavailable: {err}"),
    }
}

#[allow(clippy::too_many_arguments)]
fn sign_admin_cmd(
    kp: &OpenSslPqcKeypair,
    epoch: u64,
    sponsor: &str,
    idem: &str,
    iat: u64,
    exp: u64,
    ctag: u64,
    cbody: CborValue,
) -> CborValue {
    let cmd_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Uint(epoch),
        CborValue::Text(sponsor.to_owned()),
        CborValue::Text(idem.to_owned()),
        CborValue::Uint(iat),
        CborValue::Uint(exp),
        CborValue::Array(vec![CborValue::Uint(ctag), cbody]),
    ]))
    .unwrap();
    let sig = kp.sign(domains::OP_SIGN, &cmd_cbor).unwrap();
    CborValue::Array(vec![
        CborValue::Bytes(cmd_cbor),
        kp.key_id().to_cbor(),
        sig.to_cbor(),
    ])
}

#[allow(clippy::too_many_arguments)]
fn sign_frame_raw_and_projected(
    ordinal: u64,
    prev: Option<&Digest>,
    epoch: u64,
    node_id: &str,
    clock_ms: u64,
    entries: &[CborValue],
    kp: &OpenSslPqcKeypair,
    repo_seeds: &BTreeMap<String, [u8; 32]>,
    filter_repo: Option<&str>,
) -> (Vec<u8>, Vec<u8>, Digest) {
    let mut leaves = Vec::with_capacity(entries.len());
    let mut proj_slots = Vec::with_capacity(entries.len());
    for (i, entry) in entries.iter().enumerate() {
        let (stag, bdig, leaf) =
            compute_disclosed_entry_commitments(B3, ordinal, i as u16, entry, repo_seeds).unwrap();
        leaves.push(leaf);
        let scope = entry.as_array().unwrap()[0].as_text().ok();
        let disclose = match (filter_repo, scope) {
            (None, _) | (_, None) => true,
            (Some(target), Some(sr)) => target == sr,
        };
        if disclose {
            proj_slots.push(CborValue::Array(vec![CborValue::Uint(0), entry.clone()]));
        } else {
            proj_slots.push(CborValue::Array(vec![
                CborValue::Uint(1),
                CborValue::Array(vec![stag.to_cbor(), bdig.to_cbor()]),
            ]));
        }
    }
    let root = compute_entries_root(B3, &leaves).unwrap();
    let hdr = FrameHeader {
        ordinal: BoundedSqlInt::new(ordinal).unwrap(),
        prev_frame_digest: prev.cloned(),
        writer_epoch: PositiveSqlInt::new(epoch).unwrap(),
        writer_node_id: SegmentId::parse(node_id).unwrap(),
        journal_clock_ms: BoundedSqlInt::new(clock_ms).unwrap(),
        entry_count: entries.len() as u16,
        entries_root: root,
    };
    let hdr_cbor = hdr.encode_canonical().unwrap();
    let fdig = hdr.frame_digest().unwrap();
    let sig = kp.sign(domains::JFRAME_SIG, &hdr_cbor).unwrap();
    let raw_on_disk = cbor_encode(&CborValue::Array(vec![
        CborValue::Bytes(hdr_cbor.clone()),
        kp.key_id().to_cbor(),
        sig.to_cbor(),
        CborValue::Array(entries.to_vec()),
    ]))
    .unwrap();
    let raw_bundle = cbor_encode(&CborValue::Array(vec![
        CborValue::Bytes(hdr_cbor),
        kp.key_id().to_cbor(),
        sig.to_cbor(),
        CborValue::Array(proj_slots),
    ]))
    .unwrap();
    (raw_on_disk, raw_bundle, fdig)
}

#[test]
fn atomic_two_pass_replay_and_streaming_filtered_bundles_round_trip() {
    let Some(verifier) = pqc_verifier_or_skip() else {
        return;
    };

    let alice =
        OpenSslPqcKeypair::from_seed_label(&verifier, SigAlg::SlhDsaShake256s, b"e2e_alice", B3)
            .unwrap();
    let issuer =
        OpenSslPqcKeypair::from_seed_label(&verifier, SigAlg::MlDsa87, b"e2e_issuer", B3).unwrap();
    let node1 =
        OpenSslPqcKeypair::from_seed_label(&verifier, SigAlg::MlDsa87, b"e2e_node1", B3).unwrap();
    let node2 =
        OpenSslPqcKeypair::from_seed_label(&verifier, SigAlg::MlDsa87, b"e2e_node2", B3).unwrap();
    let bob =
        OpenSslPqcKeypair::from_seed_label(&verifier, SigAlg::MlDsa87, b"e2e_bob", B3).unwrap();

    let mut seeds = BTreeMap::new();
    let seed_acme: [u8; 32] = blake3_xof(b"seed-acme", 32).try_into().unwrap();
    let seed_pay: [u8; 32] = blake3_xof(b"seed-payroll", 32).try_into().unwrap();
    seeds.insert("acme".into(), seed_acme);
    seeds.insert("payroll".into(), seed_pay);

    // Frame 0: GenesisBootstrap
    let f0_entries = vec![CborValue::Array(vec![
        CborValue::Null,
        CborValue::Uint(0),
        CborValue::Array(vec![
            CborValue::Text("usr_alice".into()),
            CborValue::Uint(0),
            alice.key_id().to_cbor(),
            alice.verifying_key().to_cbor(),
            CborValue::Text("iss_main".into()),
            issuer.key_id().to_cbor(),
            issuer.verifying_key().to_cbor(),
            CborValue::Text("node_primary".into()),
            node1.key_id().to_cbor(),
            node1.verifying_key().to_cbor(),
        ]),
    ])];

    // Frame 1: CreateRepository(acme, payroll) + EnrollPrincipal(bob) + EnrollWriterNode(node_standby)
    let f1_entries = vec![
        CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Uint(2),
            CborValue::Array(vec![sign_admin_cmd(
                &alice,
                1,
                "usr_alice",
                "idem_r_acme",
                1_000,
                5_000,
                2,
                CborValue::Array(vec![
                    CborValue::Text("acme".into()),
                    CborValue::Uint(1),
                    CborValue::Bytes(seed_acme.to_vec()),
                ]),
            )]),
        ]),
        CborValue::Array(vec![
            CborValue::Text("payroll".into()),
            CborValue::Uint(2),
            CborValue::Array(vec![sign_admin_cmd(
                &alice,
                1,
                "usr_alice",
                "idem_r_pay",
                1_000,
                5_000,
                2,
                CborValue::Array(vec![
                    CborValue::Text("payroll".into()),
                    CborValue::Uint(1),
                    CborValue::Bytes(seed_pay.to_vec()),
                ]),
            )]),
        ]),
        CborValue::Array(vec![
            CborValue::Null,
            CborValue::Uint(3),
            CborValue::Array(vec![sign_admin_cmd(
                &alice,
                1,
                "usr_alice",
                "idem_p_bob",
                1_000,
                5_000,
                3,
                CborValue::Array(vec![
                    CborValue::Text("usr_bob".into()),
                    CborValue::Uint(0),
                    CborValue::Text("usr_bob".into()),
                    CborValue::Array(vec![bob.key_id().to_cbor(), bob.verifying_key().to_cbor()]),
                ]),
            )]),
        ]),
        CborValue::Array(vec![
            CborValue::Null,
            CborValue::Uint(5),
            CborValue::Array(vec![sign_admin_cmd(
                &alice,
                1,
                "usr_alice",
                "idem_n2",
                1_000,
                5_000,
                5,
                CborValue::Array(vec![
                    CborValue::Uint(1),
                    CborValue::Array(vec![
                        CborValue::Text("node_standby".into()),
                        node2.key_id().to_cbor(),
                        node2.verifying_key().to_cbor(),
                    ]),
                ]),
            )]),
        ]),
    ];

    // Frame 2: Grant bob Lead on acme
    let f2_entries = vec![CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(7),
        CborValue::Array(vec![sign_admin_cmd(
            &alice,
            1,
            "usr_alice",
            "idem_role_bob",
            1_010,
            5_000,
            7,
            CborValue::Array(vec![
                CborValue::Uint(0),
                CborValue::Array(vec![
                    CborValue::Bool(true),
                    CborValue::Text("acme".into()),
                    CborValue::Text("usr_bob".into()),
                    CborValue::Uint(2),
                ]),
            ]),
        )]),
    ])];

    // Build real closed DataPack (> 64 KiB payload to exercise multi-chunk streaming Blake3Hasher)
    // + TreePack carrying Tree, IntentRecord, and RevisionHeader for full Pass 2 verification!
    let acme_seg = SegmentId::parse("acme").unwrap();
    let ulid_dp = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, 1).unwrap();
    let ulid_tp = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, 2).unwrap();
    let blob_body = vec![0x5Au8; 100_000];
    let blob_id = digest_bytes(B3, &blob_body);
    let prose_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Bytes(vec![0x22u8; 32]),
        CborValue::Text("Replay E2E closed revision".into()),
        CborValue::Array(vec![]),
        CborValue::Array(vec![]),
        CborValue::Array(vec![]),
    ]))
    .unwrap();
    let prose_id = digest_bytes(B3, &prose_cbor);
    let (dp_bytes, dp_footer, dp_key, dp_widx) = build_raw_pack(
        &acme_seg,
        PackKind::DataPack,
        B3,
        &ulid_dp,
        &[
            (blob_id.clone(), MemberKind::WholeBlob, &blob_body),
            (prose_id.clone(), MemberKind::WholeBlob, &prose_cbor),
        ],
    )
    .unwrap();
    let dp_meta = CatalogedPackMeta {
        physical_key: dp_key.clone(),
        repo_id: acme_seg.clone(),
        pack_digest: Digest::new(B3, dp_footer.pack_blake3_32.to_vec()).unwrap(),
        widx_digest: dp_widx,
        pack_kind: PackKind::DataPack,
        hash_alg: B3,
        pack_size_bytes: dp_bytes.len() as u64,
        entry_count: dp_footer.entry_count,
        index_offset: dp_footer.index_offset,
        index_len: dp_footer.index_len,
    };

    let tree_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Bool(false),
        CborValue::Bool(false),
        CborValue::Array(vec![CborValue::Array(vec![
            CborValue::Text("payload.bin".into()),
            CborValue::Array(vec![
                CborValue::Uint(0),
                CborValue::Array(vec![
                    blob_id.to_cbor(),
                    blob_id.to_cbor(),
                    CborValue::Bool(false),
                    CborValue::Bool(false),
                    CborValue::Uint(blob_body.len() as u64),
                ]),
            ]),
        ])]),
    ]))
    .unwrap();
    let tree1 = domain_digest(B3, domains::TREE, &tree_cbor);
    let intent_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        prose_id.to_cbor(),
        CborValue::Array(vec![]),
        CborValue::Null,
    ]))
    .unwrap();
    let intent1 = domain_digest(B3, domains::INTENT, &intent_cbor);
    let rev_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Text("acme".into()),
        CborValue::Text("chg_1".into()),
        CborValue::Null,
        CborValue::Array(vec![]),
        CborValue::Array(vec![
            CborValue::Uint(0),
            CborValue::Map(vec![(
                CborValue::Text("payload.bin".into()),
                CborValue::Array(vec![
                    CborValue::Uint(0),
                    CborValue::Array(vec![
                        blob_id.to_cbor(),
                        blob_id.to_cbor(),
                        CborValue::Bool(false),
                        CborValue::Bool(false),
                        CborValue::Uint(blob_body.len() as u64),
                        CborValue::Null,
                        CborValue::Null,
                    ]),
                ]),
            )]),
        ]),
        tree1.to_cbor(),
        intent1.to_cbor(),
        CborValue::Bool(false),
        CborValue::Uint(1),
        CborValue::Null,
        CborValue::Array(vec![
            CborValue::Text("usr_bob".into()),
            CborValue::Uint(0),
            CborValue::Text("usr_bob".into()),
            CborValue::Null,
            CborValue::Null,
            CborValue::Text("thr_e2e_1".into()),
            CborValue::Null,
            CborValue::Null,
        ]),
        CborValue::Uint(1_030),
    ]))
    .unwrap();
    let rev1 = domain_digest(B3, domains::REV, &rev_cbor);
    let (tp_bytes, tp_footer, tp_key, tp_widx) = build_raw_pack(
        &acme_seg,
        PackKind::TreePack,
        B3,
        &ulid_tp,
        &[
            (tree1.clone(), MemberKind::Tree, &tree_cbor),
            (intent1.clone(), MemberKind::IntentRecord, &intent_cbor),
            (rev1.clone(), MemberKind::RevisionHeader, &rev_cbor),
        ],
    )
    .unwrap();
    let tp_meta = CatalogedPackMeta {
        physical_key: tp_key.clone(),
        repo_id: acme_seg,
        pack_digest: Digest::new(B3, tp_footer.pack_blake3_32.to_vec()).unwrap(),
        widx_digest: tp_widx,
        pack_kind: PackKind::TreePack,
        hash_alg: B3,
        pack_size_bytes: tp_bytes.len() as u64,
        entry_count: tp_footer.entry_count,
        index_offset: tp_footer.index_offset,
        index_len: tp_footer.index_len,
    };

    let mut acme_packs = vec![(dp_meta.clone(), dp_bytes), (tp_meta.clone(), tp_bytes)];
    acme_packs.sort_by(|a, b| a.0.physical_key.cmp(&b.0.physical_key));

    // Frame 3: PublishRevision in acme attaching dp_meta + tp_meta + IssueSequence in payroll
    let mut pub_body = vec![
        CborValue::Text("chg_1".into()),
        rev1.to_cbor(),
        tree1.to_cbor(),
        intent1.to_cbor(),
        CborValue::Array(vec![]),
        CborValue::Array(vec![rev1.to_cbor()]),
        CborValue::Uint(1),
        CborValue::Array(vec![dp_meta.to_cbor(), tp_meta.to_cbor()]),
        CborValue::Text("usr_bob".into()),
        CborValue::Text("usr_bob".into()),
        CborValue::Text("idem_pub_1".into()),
        CborValue::Null,
        CborValue::Null,
    ];
    let rh_pub = compute_logged_request_hash(B3, Some("acme"), 10, &pub_body).unwrap();
    let ca_pub_pre = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Text("acme".into()),
        CborValue::Uint(10),
        CborValue::Text("usr_bob".into()),
        CborValue::Text("usr_bob".into()),
        CborValue::Text("idem_pub_1".into()),
        rh_pub.to_cbor(),
    ]))
    .unwrap();
    pub_body[11] = rh_pub.to_cbor();
    pub_body[12] = CborValue::Array(vec![
        CborValue::Uint(0),
        CborValue::Array(vec![
            bob.key_id().to_cbor(),
            bob.sign(domains::CALLER_AUTH, &ca_pub_pre)
                .unwrap()
                .to_cbor(),
        ]),
    ]);

    let sequence = |number| {
        let mut seq_inner = vec![
            CborValue::Text("release/build".into()),
            CborValue::Uint(number),
            CborValue::Text("usr_alice".into()),
            CborValue::Text("usr_alice".into()),
            CborValue::Text(format!("idem_seq_{number}")),
            CborValue::Null,
            CborValue::Null,
        ];
        let seq_body_tmp = vec![CborValue::Uint(0), CborValue::Array(seq_inner.clone())];
        let rh_seq = compute_logged_request_hash(B3, Some("payroll"), 19, &seq_body_tmp).unwrap();
        let ca_seq_pre = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Text("payroll".into()),
            CborValue::Uint(19),
            CborValue::Text("usr_alice".into()),
            CborValue::Text("usr_alice".into()),
            CborValue::Text(format!("idem_seq_{number}")),
            rh_seq.to_cbor(),
        ]))
        .unwrap();
        seq_inner[5] = rh_seq.to_cbor();
        seq_inner[6] = CborValue::Array(vec![
            CborValue::Uint(0),
            CborValue::Array(vec![
                alice.key_id().to_cbor(),
                alice
                    .sign(domains::CALLER_AUTH, &ca_seq_pre)
                    .unwrap()
                    .to_cbor(),
            ]),
        ]);

        (
            CborValue::Array(vec![
                CborValue::Text("payroll".into()),
                CborValue::Uint(19),
                CborValue::Array(vec![CborValue::Uint(0), CborValue::Array(seq_inner)]),
            ]),
            rh_seq,
        )
    };
    let (first_sequence, rh_seq) = sequence(1);
    let f3_entries = vec![
        CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Uint(10),
            CborValue::Array(pub_body),
        ]),
        first_sequence,
    ];

    // Frame 4: ClaimWriterEpoch to epoch 2 (node_standby, +10s lease fence)
    let f4_entries = vec![CborValue::Array(vec![
        CborValue::Null,
        CborValue::Uint(1),
        CborValue::Array(vec![
            CborValue::Uint(2),
            CborValue::Text("node_standby".into()),
            CborValue::Text("rolling_upgrade".into()),
        ]),
    ])];

    let spec_frames: Vec<(u64, &str, &OpenSslPqcKeypair, u64, Vec<CborValue>)> = vec![
        (1, "node_primary", &node1, 1_000, f0_entries),
        (1, "node_primary", &node1, 1_010, f1_entries),
        (1, "node_primary", &node1, 1_020, f2_entries),
        (1, "node_primary", &node1, 1_030, f3_entries),
        (2, "node_standby", &node2, 12_000, f4_entries),
    ];

    // Replay raw on-disk frames atomically and verify rollback on an adversarial frame.
    let mut on_disk_frames = Vec::new();
    let mut prev_dig: Option<Digest> = None;
    for (ord, (ep, node, kp, clk, ents)) in spec_frames.iter().enumerate() {
        let (raw, _, fdig) = sign_frame_raw_and_projected(
            ord as u64,
            prev_dig.as_ref(),
            *ep,
            node,
            *clk,
            ents,
            kp,
            &seeds,
            None,
        );
        on_disk_frames.push((raw, fdig.clone()));
        prev_dig = Some(fdig);
    }

    let genesis_anchor = on_disk_frames[0].1.clone();
    let tip_anchor = on_disk_frames.last().unwrap().1.clone();

    let mut replay = JournalReplayState::new(Some(genesis_anchor.clone()));
    let mut prior = BTreeMap::new();
    for (ordinal, (raw, expected_dig)) in on_disk_frames.iter().enumerate() {
        let mut machines = Vec::new();
        let got = replay
            .apply_on_disk_frame_traced(raw, &verifier, None, |wire| {
                let event = check_event(wire, &mut prior, None);
                assert_eq!(event.ordinal.get(), ordinal as u64);
                if event.machine.as_str() == wvn_kernel::machines::LOG_APPENDER {
                    let label = ["Genesis", "Offer", "Offer", "Offer", "Claim"][ordinal];
                    assert_eq!(
                        event.trace_kind,
                        wvn_kernel::TraceKind::Action(SegmentId::parse(label).unwrap())
                    );
                }
                machines.push(event.machine);
            })
            .unwrap();
        assert_eq!(
            machines.iter().map(SegmentId::as_str).collect::<Vec<_>>(),
            [
                wvn_kernel::machines::LOG_APPENDER,
                wvn_kernel::machines::PACK_REDACTION
            ]
        );
        assert_eq!(&got, expected_dig);
    }
    assert_eq!(replay.cur_epoch, 2);
    assert_eq!(
        replay.epoch_owner.get(&2).map(String::as_str),
        Some("node_standby")
    );
    assert_eq!(
        replay.active_pack_metas(None),
        acme_packs
            .iter()
            .map(|(m, _)| m.clone())
            .collect::<Vec<_>>()
    );
    assert_eq!(
        replay
            .sequences
            .get(&("payroll".into(), "release/build".into())),
        Some(&1)
    );

    let seq_key = (
        Some("payroll".into()),
        "usr_alice".into(),
        "idem_seq_1".into(),
    );
    let allocated = &replay.idem_table[&seq_key];
    assert_eq!(allocated.req_hash, rh_seq);
    assert_eq!(allocated.issued_sequence, Some(1));
    assert_eq!(allocated.position.ordinal, 3);
    assert_eq!(allocated.position.slot, 1);
    assert_eq!(replay.storage_epoch.get(), 1);

    // Atomicity check: an invalid frame (bad ordinal / tampered bytes) leaves state unchanged.
    let snap = replay.clone();
    assert!(
        replay
            .apply_on_disk_frame_traced(&on_disk_frames[4].0, &verifier, None, |_| panic!(
                "rejected frame emitted a trace"
            ))
            .is_err()
    );
    assert_eq!(replay, snap);

    // Verify raw on-disk store directory under BOTH logical paths and LocalPackStore nibble layout.
    let store_base = std::env::temp_dir().join(format!("wvn-store-e2e-{}", std::process::id()));
    for nibble_layout in [false, true] {
        let sdir = store_base.join(if nibble_layout { "nibble" } else { "logical" });
        let _ = std::fs::remove_dir_all(&sdir);
        std::fs::create_dir_all(sdir.join("journal")).unwrap();
        for (ord, (raw, _)) in on_disk_frames.iter().enumerate() {
            std::fs::write(sdir.join(format!("journal/{ord}.cbor")), raw).unwrap();
        }
        for (pm, pb) in &acme_packs {
            let dest_pack = if nibble_layout {
                let (hi, lo) = encode_local_nibble_segment(&SegmentId::parse("acme").unwrap());
                let file_name = pm.physical_key.rsplit('/').next().unwrap();
                let sub = pm.pack_kind.subdir();
                sdir.join(format!("packs/{hi}/{lo}/{sub}/{file_name}"))
            } else {
                sdir.join(&pm.physical_key)
            };
            std::fs::create_dir_all(dest_pack.parent().unwrap()).unwrap();
            std::fs::write(&dest_pack, pb).unwrap();
        }

        let store_report =
            verify_store_directory(&sdir, &genesis_anchor, Some(&tip_anchor), &verifier, None)
                .unwrap();
        assert_eq!(store_report.journal_len, 5);
        assert_eq!(store_report.tip_frame_digest, tip_anchor);
        assert_eq!(store_report.verified_active_packs, 2);
        assert_eq!(store_report.verified_unreferenced_packs, 0);

        // Start from the signed prefix. Both packs are still unregistered.
        // The live writer must validate and register them at the publication
        // cut, then produce exactly the state of a cold two-pass fold.
        for ord in [3, 4] {
            std::fs::remove_file(sdir.join(format!("journal/{ord}.cbor"))).unwrap();
        }
        let (prefix, pending, mut catalog) = wvn_verify::store::inspect_writer_store(
            &sdir,
            &genesis_anchor,
            Some(&on_disk_frames[2].1),
            &verifier,
            None,
        )
        .unwrap();
        assert!(pending.is_empty());
        assert_eq!(prefix.verified_unreferenced_packs, 2);
        let mut live = prefix.state;
        // This unregistered copy participates only in the extra-pack audit.
        let paths = wvn_verify::store::discover_pack_files(&sdir).unwrap();
        let original = &paths[&acme_packs[0].0.physical_key];
        let extra = original.with_file_name(format!(
            "{}-{}{}",
            acme_packs[0].0.pack_digest.to_hex(),
            wvn_core::encode_fixed_ulid(1, 9090).unwrap(),
            acme_packs[0].0.pack_kind.extension()
        ));
        std::fs::copy(original, &extra).unwrap();
        let (updates, _) = catalog
            .apply(&mut live, &on_disk_frames[3].0, &verifier)
            .unwrap();
        assert_eq!(updates.packs.len(), 2);
        assert_eq!(updates.requests.len(), 2);
        assert!(updates.requests.contains(&seq_key));
        let (claim, _) = catalog
            .apply(&mut live, &on_disk_frames[4].0, &verifier)
            .unwrap();
        assert!(claim.packs.is_empty() && claim.requests.is_empty());
        assert_eq!(live, store_report.state);

        // The next operation reads no pack itself. A replaced immutable
        // file must still invalidate the cache, even at the original size.
        let (next, _, _) = sign_frame_raw_and_projected(
            5,
            Some(&tip_anchor),
            2,
            "node_standby",
            12_010,
            &[sequence(2).0],
            &node2,
            &seeds,
            None,
        );
        let disk = wvn_verify::store::discover_pack_files(&sdir).unwrap();
        let path = &disk[&acme_packs[0].0.physical_key];
        let saved = std::fs::read(path).unwrap();
        let mut altered = saved.clone();
        altered[0] ^= 1;
        let temp = sdir.join("replacement");
        std::fs::write(&temp, altered).unwrap();
        std::fs::rename(temp, path).unwrap();
        assert!(catalog.apply(&mut live, &next, &verifier).is_err());
        assert_eq!(live, store_report.state);
        std::fs::write(path, saved).unwrap();
        let (retry, _) = catalog.apply(&mut live, &next, &verifier).unwrap();
        assert_eq!(retry.requests.len(), 1);
        assert!(retry.packs.is_empty());
        let mut damaged = std::fs::read(&extra).unwrap();
        damaged[0] ^= 1;
        let temp = sdir.join("replacement-extra");
        std::fs::write(&temp, damaged).unwrap();
        std::fs::rename(temp, extra).unwrap();
        let (third, _, _) = sign_frame_raw_and_projected(
            6,
            live.tip_frame_digest(),
            2,
            "node_standby",
            12_020,
            &[sequence(3).0],
            &node2,
            &seeds,
            None,
        );
        assert!(matches!(
            catalog.apply(&mut live, &third, &verifier),
            Err(CoreError::InvalidPack(_))
        ));
        assert_eq!(live.journal_len(), 6);
        let _ = std::fs::remove_dir_all(&sdir);
    }
    let _ = std::fs::remove_dir_all(&store_base);

    // Build and stream-verify full, acme-filtered, and payroll-filtered WVNBNDL1 bundles!
    for (filter_repo, expected_packs) in [
        (None, acme_packs.clone()),
        (Some("acme"), acme_packs.clone()),
        (Some("payroll"), vec![]),
    ] {
        let mut proj_frames = Vec::new();
        let mut p_prev: Option<Digest> = None;
        for (ord, (ep, node, kp, clk, ents)) in spec_frames.iter().enumerate() {
            let (_, proj, fdig) = sign_frame_raw_and_projected(
                ord as u64,
                p_prev.as_ref(),
                *ep,
                node,
                *clk,
                ents,
                kp,
                &seeds,
                filter_repo,
            );
            proj_frames.push(proj);
            p_prev = Some(fdig);
        }
        let pack_cbors: Vec<CborValue> = expected_packs.iter().map(|(m, _)| m.to_cbor()).collect();
        let pages = partition_bundle_meta_pages(&pack_cbors, &[], &[], B3).unwrap();
        let page_digs: Vec<CborValue> = pages.iter().map(|(_, d)| d.to_cbor()).collect();
        let bid = FixedUlid::from_epoch_seq(PositiveSqlInt::new(2).unwrap(), 77).unwrap();
        let man_cbor = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Text(bid.as_str().to_owned()),
            filter_repo.map_or(CborValue::Null, |r| CborValue::Text(r.to_owned())),
            CborValue::Uint(12_000),
            CborValue::Uint(spec_frames.len() as u64),
            tip_anchor.to_cbor(),
            CborValue::Uint(expected_packs.len() as u64),
            CborValue::Uint(0),
            CborValue::Uint(0),
            CborValue::Array(page_digs),
        ]))
        .unwrap();
        let man_sig = alice.sign(domains::BUNDLE, &man_cbor).unwrap();
        let sm_cbor = cbor_encode(&CborValue::Array(vec![
            CborValue::Bytes(man_cbor),
            alice.key_id().to_cbor(),
            man_sig.to_cbor(),
        ]))
        .unwrap();

        let mut bundle = Vec::new();
        bundle.extend_from_slice(b"WVNBNDL1");
        bundle.extend_from_slice(&(sm_cbor.len() as u32).to_be_bytes());
        bundle.extend_from_slice(&sm_cbor);
        for (pg_cbor, _) in &pages {
            bundle.extend_from_slice(&(pg_cbor.len() as u32).to_be_bytes());
            bundle.extend_from_slice(pg_cbor);
        }
        for pf in &proj_frames {
            bundle.extend_from_slice(&(pf.len() as u32).to_be_bytes());
            bundle.extend_from_slice(pf);
        }
        for (pm, pb) in &expected_packs {
            bundle.extend_from_slice(&(pm.physical_key.len() as u32).to_be_bytes());
            bundle.extend_from_slice(pm.physical_key.as_bytes());
            bundle.extend_from_slice(&(pb.len() as u64).to_be_bytes());
            bundle.extend_from_slice(pb);
        }

        let report = verify_portable_bundle_reader(
            Cursor::new(&bundle),
            &genesis_anchor,
            Some(&tip_anchor),
            &verifier,
            None,
        )
        .unwrap();
        assert_eq!(report.manifest_signer, "usr_alice");
        assert_eq!(report.journal_len, 5);
        assert_eq!(report.tip_frame_digest, tip_anchor);
        assert_eq!(report.verified_packs, expected_packs.len());
        assert_eq!(report.state.cur_epoch, 2);

        // The payroll projection withholds slot 0. Its sequence still
        // belongs to slot 1 of the original journal.
        if filter_repo != Some("acme") {
            assert_eq!(
                report.state.idem_table.get(&seq_key),
                snap.idem_table.get(&seq_key)
            );
        }

        // Wrong genesis anchor must fail closed.
        let bad_anchor = Digest::new(B3, vec![0xFF; 32]).unwrap();
        assert!(matches!(
            verify_portable_bundle_reader(
                Cursor::new(&bundle),
                &bad_anchor,
                Some(&tip_anchor),
                &verifier,
                None,
            ),
            Err(CoreError::InvalidFrame(_))
        ));
    }
}

/// Live end-to-end cross-verification of Rust's atomic `apply_frame` and bounded-memory streaming
/// `verify_portable_bundle_reader` against the real signed 16-frame reference history and all four
/// `WVNBNDL1` bundles (`full`, `acme`, `payroll`, `web`) exported by `verify_ring0_vectors.py`.
#[test]
#[ignore = "exports the full 16-frame signed reference dataset via Python + OpenSSL (~45s)"]
fn rust_replays_reference_16_frame_store_and_4_bundles() {
    let verifier = OpenSslPqcVerifier::discover().expect("OpenSSL PQC verifier required");
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let export_dir = std::env::temp_dir().join(format!("wvn-e2e-export-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&export_dir);
    std::fs::create_dir_all(&export_dir).unwrap();
    let json_path = export_dir.join("summary.json");

    let output = Command::new("python3")
        .current_dir(&repo_root)
        .args([
            "-B",
            "docs/vectors/verify_ring0_vectors.py",
            "--dump-json",
            json_path.to_str().unwrap(),
            "--export-sample",
            export_dir.to_str().unwrap(),
        ])
        .output()
        .expect("run verify_ring0_vectors.py --export-sample");
    assert!(
        output.status.success(),
        "generator failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    // Extract genesis_frame_0_digest and frame15 frame_digest from summary.json without serde.
    let summary_text = std::fs::read_to_string(&json_path).unwrap();
    let extract_hex = |needle: &str| -> Digest {
        let idx = summary_text
            .find(needle)
            .unwrap_or_else(|| panic!("missing {needle} in summary.json"));
        let rest = &summary_text[idx + needle.len()..];
        let q1 = rest.find('"').unwrap();
        let after = &rest[q1 + 1..];
        let q2 = after.find('"').unwrap();
        Digest::new(B3, hex_decode(&after[..q2]).unwrap()).unwrap()
    };
    let genesis_anchor = extract_hex("\"genesis_frame_0_digest\": ");

    // 1. Verify the entire raw on-disk store directory (`store/journal/0..15.cbor` + `store/packs/`).
    let zstd_codec = SystemZstdCodec::discover().expect("zstd CLI required for compressed packs");
    let codec_ref: Option<&dyn ZstdCodec> = Some(&zstd_codec);
    let store_report = verify_store_directory(
        &export_dir.join("store"),
        &genesis_anchor,
        None,
        &verifier,
        codec_ref,
    )
    .unwrap_or_else(|e| panic!("failed verifying exported raw store: {e}"));
    let store_state = &store_report.state;
    assert_eq!(store_report.journal_len, 16);
    assert_eq!(store_report.verified_active_packs, 10);
    assert_eq!(store_report.verified_unreferenced_packs, 0);
    assert_eq!(store_report.verified_retired_widx, 1);
    assert_eq!(store_state.cur_epoch, 2);
    // The two repositories land together in frame 8. Replacing a
    // previously published pack in frame 14 does not erase its traffic.
    assert_eq!(store_state.seed_volumes.len(), 2);
    for repo in ["acme", "payroll"] {
        let volume = store_state.seed_volumes[repo];
        assert_eq!(volume.landings, 1);
        assert!(volume.l0_bytes > 0);
    }
    // The reference history changes the pack catalog in frames 4, 6, 10,
    // 12 and 14. Frames 4 and 6 each contain multiple pack-bearing slots.
    assert_eq!(store_state.storage_epoch.get(), 5);
    if let Some(binary) = std::env::var_os("WVN_SPEC_ORACLE") {
        use CborValue::{Array, Bool, Bytes, Uint};
        use wvn_sim::{OracleClient, OracleReply};
        let mut oracle = OracleClient::spawn(Path::new(&binary)).unwrap();
        let mut prefix = JournalReplayState::new(Some(genesis_anchor.clone()));
        let mut changes = Vec::new();
        let mut frames = Vec::new();
        let mut seed_events = Vec::new();
        let mut trace_tips = BTreeMap::new();
        for ordinal in 0..store_report.journal_len {
            let raw =
                std::fs::read(export_dir.join(format!("store/journal/{ordinal}.cbor"))).unwrap();
            let prior = prefix.storage_epoch;
            prefix
                .apply_on_disk_frame_traced(&raw, &verifier, None, |wire| {
                    let event = check_event(wire, &mut trace_tips, Some(&mut oracle));
                    assert_eq!(event.ordinal.get(), ordinal);
                    if event.machine.as_str() == wvn_kernel::machines::PACK_REDACTION {
                        changes.push(Bool(matches!(
                            event.trace_kind,
                            wvn_kernel::TraceKind::Action(_)
                        )));
                    }
                })
                .unwrap();
            assert_eq!(changes.len(), ordinal as usize + 1);
            assert_eq!(changes.last(), Some(&Bool(prefix.storage_epoch != prior)));
            let frame = wvn_kernel::SignedJournalFrame::decode_on_disk(&raw).unwrap();
            for entry in &frame.entries {
                let (_, tag, _) = wvn_kernel::parse_log_entry_envelope(entry).unwrap();
                if matches!(tag, 10 | 17 | 21) {
                    seed_events.push(Bytes(cbor_encode(entry).unwrap()));
                }
            }
            frames.push(Bytes(raw));
        }
        assert_eq!(prefix.storage_epoch, store_state.storage_epoch);
        assert_eq!(prefix.seed_volumes, store_state.seed_volumes);
        // Give Lean the actual encoded entries so it independently selects
        // physical pack sizes, scopes the traffic and counts landings.
        for repo in ["acme", "payroll", "web"] {
            let volume = prefix.seed_volumes.get(repo).copied().unwrap_or_default();
            let reply = oracle
                .call(
                    335,
                    &[
                        Bytes(repo.as_bytes().to_vec()),
                        Uint(0),
                        Uint(0),
                        Array(seed_events.clone()),
                    ],
                )
                .unwrap();
            assert_eq!(
                reply,
                OracleReply::Decision(Array(vec![
                    Uint(volume.landings),
                    Uint(volume.l0_bytes),
                    Bool(volume.eligible()),
                ])),
                "{repo}"
            );
        }
        let epoch = Uint(prefix.storage_epoch.get());
        // CatalogEpoch on the same signed frame bytes, with a reader pinned
        // at the final epoch. Compare every transition as well as the tip.
        let reply = oracle
            .call(285, &[Uint(0), Array(frames), Array(vec![epoch.clone()])])
            .unwrap();
        assert_eq!(
            reply,
            OracleReply::Decision(Array(vec![epoch, Array(changes), Bool(true)]))
        );
    }
    assert_eq!(store_state.repos.len(), 3);
    assert_eq!(store_state.active_pack_metas(None).len(), 10);
    assert_eq!(store_state.retired_pack_refs(None).len(), 1);
    assert_eq!(store_state.redacted_entries(None).len(), 1);
    assert_eq!(
        store_state
            .releases
            .values()
            .next()
            .expect("1 release")
            .status,
        1
    );
    let tip = store_report.tip_frame_digest.clone();

    // 2. Stream-verify all 4 WVNBNDL1 bundles directly from disk via BufReader<File>!
    for (fname, expected_packs, expected_rrefs, expected_reds) in [
        ("full.wvnbndl", 10usize, 1usize, 1usize),
        ("acme.wvnbndl", 8, 1, 1),
        ("payroll.wvnbndl", 2, 0, 0),
        ("web.wvnbndl", 0, 0, 0),
    ] {
        let bpath = export_dir.join(fname);
        let file = File::open(&bpath).unwrap();
        let report = verify_portable_bundle_reader(
            BufReader::new(file),
            &genesis_anchor,
            Some(&tip),
            &verifier,
            codec_ref,
        )
        .unwrap_or_else(|e| panic!("failed streaming verification of {fname}: {e}"));
        assert_eq!(report.manifest_signer, "usr_alice", "{fname}");
        assert_eq!(report.journal_len, 16, "{fname}");
        assert_eq!(report.tip_frame_digest, tip, "{fname}");
        assert_eq!(report.verified_packs, expected_packs, "{fname}");
        assert_eq!(report.verified_retired_widx, expected_rrefs, "{fname}");
        assert_eq!(
            report.state.redacted_entries(None).len(),
            expected_reds,
            "{fname}"
        );
        assert_eq!(report.state.cur_epoch, 2, "{fname}");
        if let Some(repo) = &report.manifest.manifest.filter_repo {
            assert_eq!(
                report.state.seed_volumes.get(repo.as_str()),
                store_state.seed_volumes.get(repo.as_str()),
                "{fname}"
            );
        }
        if fname == "full.wvnbndl" {
            assert_eq!(
                &report.state, store_state,
                "full store and bundle folds differ"
            );
        }
    }

    let _ = std::fs::remove_dir_all(&export_dir);
}
