//! End-to-end CLI verification tests invoking the compiled `wvn` binary.

use std::collections::BTreeMap;
use std::process::Command;

use wvn_cas::{
    CatalogedPackMeta, MemberKind, PackKind, build_raw_pack, partition_bundle_meta_pages,
};
use wvn_core::{
    BoundedSqlInt, CborValue, Digest, FixedUlid, HashAlg, PositiveSqlInt, SegmentId, SigAlg,
    blake3_xof, cbor_encode, digest_bytes, domain_digest, domains,
};
use wvn_kernel::{
    FrameHeader, compute_disclosed_entry_commitments, compute_entries_root,
    compute_logged_request_hash,
};
use wvn_sim::{OpenSslPqcKeypair, OpenSslPqcVerifier};

const B3: HashAlg = HashAlg::Blake3_256;

#[allow(clippy::too_many_arguments)]
fn build_closed_single_file_packs(
    repo: &SegmentId,
    chg: &str,
    filename: &str,
    blob_body: &[u8],
    actor: &str,
    sponsor: &str,
    thread: &str,
    created_at_ms: u64,
    data_ulid: &FixedUlid,
    tree_ulid: &FixedUlid,
) -> (
    Digest,
    Digest,
    Digest,
    CatalogedPackMeta,
    Vec<u8>,
    CatalogedPackMeta,
    Vec<u8>,
) {
    let blob_id = digest_bytes(B3, blob_body);
    let prose_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Bytes(vec![0x11u8; 32]),
        CborValue::Text("CLI closed revision goal".into()),
        CborValue::Array(vec![]),
        CborValue::Array(vec![]),
        CborValue::Array(vec![]),
    ]))
    .unwrap();
    let prose_id = digest_bytes(B3, &prose_cbor);

    let (dp_bytes, dp_footer, dp_key, dp_widx) = build_raw_pack(
        repo,
        PackKind::DataPack,
        B3,
        data_ulid,
        &[
            (blob_id.clone(), MemberKind::WholeBlob, blob_body),
            (prose_id.clone(), MemberKind::WholeBlob, &prose_cbor),
        ],
    )
    .unwrap();
    let dp_meta = CatalogedPackMeta {
        physical_key: dp_key,
        repo_id: repo.clone(),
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
            CborValue::Text(filename.into()),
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
    let tree_id = domain_digest(B3, domains::TREE, &tree_cbor);

    let intent_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        prose_id.to_cbor(),
        CborValue::Array(vec![]),
        CborValue::Null,
    ]))
    .unwrap();
    let intent_id = domain_digest(B3, domains::INTENT, &intent_cbor);

    let rev_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Text(repo.as_str().into()),
        CborValue::Text(chg.into()),
        CborValue::Null,
        CborValue::Array(vec![]),
        CborValue::Array(vec![
            CborValue::Uint(0),
            CborValue::Map(vec![(
                CborValue::Text(filename.into()),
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
        tree_id.to_cbor(),
        intent_id.to_cbor(),
        CborValue::Bool(false),
        CborValue::Uint(1),
        CborValue::Null,
        CborValue::Array(vec![
            CborValue::Text(actor.into()),
            CborValue::Uint(0),
            CborValue::Text(sponsor.into()),
            CborValue::Null,
            CborValue::Null,
            CborValue::Text(thread.into()),
            CborValue::Null,
            CborValue::Null,
        ]),
        CborValue::Uint(created_at_ms),
    ]))
    .unwrap();
    let rev_id = domain_digest(B3, domains::REV, &rev_cbor);

    let (tp_bytes, tp_footer, tp_key, tp_widx) = build_raw_pack(
        repo,
        PackKind::TreePack,
        B3,
        tree_ulid,
        &[
            (tree_id.clone(), MemberKind::Tree, &tree_cbor),
            (intent_id.clone(), MemberKind::IntentRecord, &intent_cbor),
            (rev_id.clone(), MemberKind::RevisionHeader, &rev_cbor),
        ],
    )
    .unwrap();
    let tp_meta = CatalogedPackMeta {
        physical_key: tp_key,
        repo_id: repo.clone(),
        pack_digest: Digest::new(B3, tp_footer.pack_blake3_32.to_vec()).unwrap(),
        widx_digest: tp_widx,
        pack_kind: PackKind::TreePack,
        hash_alg: B3,
        pack_size_bytes: tp_bytes.len() as u64,
        entry_count: tp_footer.entry_count,
        index_offset: tp_footer.index_offset,
        index_len: tp_footer.index_len,
    };

    (
        rev_id, tree_id, intent_id, dp_meta, dp_bytes, tp_meta, tp_bytes,
    )
}

#[test]
fn wvn_cli_verifies_real_store_and_bundle_and_fails_closed_on_tamper() {
    let wvn_bin = env!("CARGO_BIN_EXE_wvn");

    let ver = Command::new(wvn_bin).arg("version").output().unwrap();
    assert!(ver.status.success());
    assert!(String::from_utf8_lossy(&ver.stdout).contains("Ring 0 v0.34"));

    let verifier = match OpenSslPqcVerifier::discover() {
        Ok(v) => v,
        Err(err) if std::env::var_os("WVN_REQUIRE_PQC").is_none() => {
            eprintln!("Skipping CLI PQC test ({err})");
            return;
        }
        Err(err) => panic!("WVN_REQUIRE_PQC=1 set, but OpenSSL PQC unavailable: {err}"),
    };

    let alice =
        OpenSslPqcKeypair::from_seed_label(&verifier, SigAlg::SlhDsaShake256s, b"cli_alice", B3)
            .unwrap();
    let issuer =
        OpenSslPqcKeypair::from_seed_label(&verifier, SigAlg::MlDsa87, b"cli_iss", B3).unwrap();
    let node1 =
        OpenSslPqcKeypair::from_seed_label(&verifier, SigAlg::MlDsa87, b"cli_node1", B3).unwrap();
    let seed_acme: [u8; 32] = blake3_xof(b"cli-seed-acme", 32).try_into().unwrap();
    let seeds = BTreeMap::from([("acme".to_owned(), seed_acme)]);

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

    let cmd_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Uint(1),
        CborValue::Text("usr_alice".into()),
        CborValue::Text("idem_repo".into()),
        CborValue::Uint(1_000),
        CborValue::Uint(5_000),
        CborValue::Array(vec![
            CborValue::Uint(2),
            CborValue::Array(vec![
                CborValue::Text("acme".into()),
                CborValue::Uint(1),
                CborValue::Bytes(seed_acme.to_vec()),
            ]),
        ]),
    ]))
    .unwrap();
    let cmd_sig = alice.sign(domains::OP_SIGN, &cmd_cbor).unwrap();
    let f1_entries = vec![CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(2),
        CborValue::Array(vec![CborValue::Array(vec![
            CborValue::Bytes(cmd_cbor),
            alice.key_id().to_cbor(),
            cmd_sig.to_cbor(),
        ])]),
    ])];

    let acme_seg = SegmentId::parse("acme").unwrap();
    let ulid_dp = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, 1).unwrap();
    let ulid_tp = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, 2).unwrap();
    let (rev1, tree1, intent1, dp_meta, dp_bytes, tp_meta, tp_bytes) =
        build_closed_single_file_packs(
            &acme_seg,
            "chg_cli",
            "hello.txt",
            b"cli-hello-world",
            "usr_alice",
            "usr_alice",
            "thr_cli_1",
            1_020,
            &ulid_dp,
            &ulid_tp,
        );

    let mut pub_body = vec![
        CborValue::Text("chg_cli".into()),
        rev1.to_cbor(),
        tree1.to_cbor(),
        intent1.to_cbor(),
        CborValue::Array(vec![]),
        CborValue::Array(vec![rev1.to_cbor()]),
        CborValue::Uint(1),
        CborValue::Array(vec![dp_meta.to_cbor(), tp_meta.to_cbor()]),
        CborValue::Text("usr_alice".into()),
        CborValue::Text("usr_alice".into()),
        CborValue::Text("idem_cli_pub".into()),
        CborValue::Null,
        CborValue::Null,
    ];
    let rh = compute_logged_request_hash(B3, Some("acme"), 10, &pub_body).unwrap();
    let ca_pre = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Text("acme".into()),
        CborValue::Uint(10),
        CborValue::Text("usr_alice".into()),
        CborValue::Text("usr_alice".into()),
        CborValue::Text("idem_cli_pub".into()),
        rh.to_cbor(),
    ]))
    .unwrap();
    pub_body[11] = rh.to_cbor();
    pub_body[12] = CborValue::Array(vec![
        CborValue::Uint(0),
        CborValue::Array(vec![
            alice.key_id().to_cbor(),
            alice.sign(domains::CALLER_AUTH, &ca_pre).unwrap().to_cbor(),
        ]),
    ]);
    let f2_entries = vec![CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(10),
        CborValue::Array(pub_body),
    ])];

    let mut raw_frames = Vec::new();
    let mut proj_frames = Vec::new();
    let mut prev: Option<Digest> = None;
    for (ord, (clk, ents)) in [
        (1_000u64, f0_entries.clone()),
        (1_010, f1_entries.clone()),
        (1_020, f2_entries),
    ]
    .into_iter()
    .enumerate()
    {
        let mut leaves = Vec::new();
        let mut slots = Vec::new();
        for (i, e) in ents.iter().enumerate() {
            let (_, _, leaf) =
                compute_disclosed_entry_commitments(B3, ord as u64, i as u16, e, &seeds).unwrap();
            leaves.push(leaf);
            slots.push(CborValue::Array(vec![CborValue::Uint(0), e.clone()]));
        }
        let hdr = FrameHeader {
            ordinal: BoundedSqlInt::new(ord as u64).unwrap(),
            prev_frame_digest: prev.clone(),
            writer_epoch: PositiveSqlInt::ONE,
            writer_node_id: SegmentId::parse("node_primary").unwrap(),
            journal_clock_ms: BoundedSqlInt::new(clk).unwrap(),
            entry_count: ents.len() as u16,
            entries_root: compute_entries_root(B3, &leaves).unwrap(),
        };
        let hdr_cbor = hdr.encode_canonical().unwrap();
        let fdig = hdr.frame_digest().unwrap();
        let sig = node1.sign(domains::JFRAME_SIG, &hdr_cbor).unwrap();
        raw_frames.push((
            cbor_encode(&CborValue::Array(vec![
                CborValue::Bytes(hdr_cbor.clone()),
                node1.key_id().to_cbor(),
                sig.to_cbor(),
                CborValue::Array(ents),
            ]))
            .unwrap(),
            fdig.clone(),
        ));
        proj_frames.push(
            cbor_encode(&CborValue::Array(vec![
                CborValue::Bytes(hdr_cbor),
                node1.key_id().to_cbor(),
                sig.to_cbor(),
                CborValue::Array(slots),
            ]))
            .unwrap(),
        );
        prev = Some(fdig);
    }

    let genesis_hex = raw_frames[0].1.to_hex();
    let tip = raw_frames.last().unwrap().1.clone();
    let tip_hex = tip.to_hex();

    let tmp = std::env::temp_dir().join(format!("wvn-cli-e2e-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let store_dir = tmp.join("store");
    std::fs::create_dir_all(store_dir.join("journal")).unwrap();
    for (ord, (raw, _)) in raw_frames.iter().enumerate() {
        std::fs::write(store_dir.join(format!("journal/{ord}.cbor")), raw).unwrap();
    }
    let mut sorted_packs = vec![(dp_meta.clone(), dp_bytes), (tp_meta.clone(), tp_bytes)];
    sorted_packs.sort_by(|a, b| a.0.physical_key.cmp(&b.0.physical_key));
    for (meta, bytes) in &sorted_packs {
        let pack_path = store_dir.join(&meta.physical_key);
        std::fs::create_dir_all(pack_path.parent().unwrap()).unwrap();
        std::fs::write(&pack_path, bytes).unwrap();
    }

    // 1. CLI verify-store succeeds with full Pass 2 semantic verification and emits JSON report.
    let out_store = Command::new(wvn_bin)
        .args([
            "verify-store",
            store_dir.to_str().unwrap(),
            "--trust-genesis",
            &genesis_hex,
            "--expect-tip",
            &tip_hex,
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        out_store.status.success(),
        "verify-store failed: {}",
        String::from_utf8_lossy(&out_store.stderr)
    );
    let stdout_store = String::from_utf8_lossy(&out_store.stdout);
    assert!(stdout_store.contains("\"ok\":true"));
    assert!(stdout_store.contains("\"journal_len\":3"));
    assert!(stdout_store.contains("\"verified_active_packs\":2"));

    // Exercise the standalone producer and the two-word verifier with pinned
    // anchors. A failed retry must leave the complete original artifact intact.
    let output_path = tmp.join("acme.wvnbndl");
    let mut export = Command::new(wvn_bin);
    export
        .args(["bundle", "export"])
        .arg(&store_dir)
        .arg("--output")
        .arg(&output_path)
        .arg("--signing-key")
        .arg(alice.work_dir().join("sk.pem"))
        .args([
            "--repo",
            "acme",
            "--trust-genesis",
            &genesis_hex,
            "--expect-tip",
            &tip_hex,
            "--json",
        ]);
    let exported = export.output().unwrap();
    assert!(
        exported.status.success(),
        "{}",
        String::from_utf8_lossy(&exported.stderr)
    );
    let verified = Command::new(wvn_bin)
        .args(["bundle", "verify"])
        .arg(&output_path)
        .args([
            "--trust-genesis",
            &genesis_hex,
            "--expect-tip",
            &tip_hex,
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        verified.status.success(),
        "{}",
        String::from_utf8_lossy(&verified.stderr)
    );
    assert_eq!(verified.stdout, exported.stdout);
    assert!(String::from_utf8_lossy(&verified.stdout).contains("\"filter_repo\":\"acme\""));
    let original = std::fs::read(&output_path).unwrap();
    assert!(!export.output().unwrap().status.success());
    assert_eq!(std::fs::read(&output_path).unwrap(), original);
    let extra_scope = Command::new(wvn_bin)
        .args(["bundle", "verify"])
        .arg(&output_path)
        .args(["--trust-genesis", &genesis_hex, "--repo", "payroll"])
        .output()
        .unwrap();
    assert!(!extra_scope.status.success());
    // 2. Build a WVNBNDL1 bundle and verify via CLI verify-bundle.
    let pack_cbors: Vec<CborValue> = sorted_packs.iter().map(|(m, _)| m.to_cbor()).collect();
    let pages = partition_bundle_meta_pages(&pack_cbors, &[], &[], B3).unwrap();
    let bid = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, 55).unwrap();
    let man_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Text(bid.as_str().to_owned()),
        CborValue::Null,
        CborValue::Uint(1_020),
        CborValue::Uint(3),
        tip.to_cbor(),
        CborValue::Uint(sorted_packs.len() as u64),
        CborValue::Uint(0),
        CborValue::Uint(0),
        CborValue::Array(vec![pages[0].1.to_cbor()]),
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
    bundle.extend_from_slice(&(pages[0].0.len() as u32).to_be_bytes());
    bundle.extend_from_slice(&pages[0].0);
    for pf in &proj_frames {
        bundle.extend_from_slice(&(pf.len() as u32).to_be_bytes());
        bundle.extend_from_slice(pf);
    }
    for (meta, bytes) in &sorted_packs {
        bundle.extend_from_slice(&(meta.physical_key.len() as u32).to_be_bytes());
        bundle.extend_from_slice(meta.physical_key.as_bytes());
        bundle.extend_from_slice(&(bytes.len() as u64).to_be_bytes());
        bundle.extend_from_slice(bytes);
    }

    let bundle_path = tmp.join("test.wvnbndl");
    std::fs::write(&bundle_path, &bundle).unwrap();

    let out_bundle = Command::new(wvn_bin)
        .args([
            "verify-bundle",
            bundle_path.to_str().unwrap(),
            "--trust-genesis",
            &genesis_hex,
            "--expect-tip",
            &tip_hex,
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        out_bundle.status.success(),
        "verify-bundle failed: {}",
        String::from_utf8_lossy(&out_bundle.stderr)
    );
    let stdout_bundle = String::from_utf8_lossy(&out_bundle.stdout);
    assert!(stdout_bundle.contains("\"ok\":true"));
    assert!(stdout_bundle.contains("\"manifest_signer\":\"usr_alice\""));
    assert!(stdout_bundle.contains("\"verified_packs\":2"));

    // 3. Wrong expected tip fails closed with non-zero exit code.
    let bad_tip = "ff".repeat(32);
    let out_bad = Command::new(wvn_bin)
        .args([
            "verify-bundle",
            bundle_path.to_str().unwrap(),
            "--trust-genesis",
            &genesis_hex,
            "--expect-tip",
            &bad_tip,
        ])
        .output()
        .unwrap();
    assert!(!out_bad.status.success());

    // 4. Negative PS-CORE-05 control: inventing a RevisionHeader/Tree/IntentRecord digest absent
    //    from the attached DataPack MUST fail closed in Pass 2!
    let fake_rev = domain_digest(B3, domains::REV, b"fabricated_rev_missing_from_packs");
    let fake_tree = domain_digest(B3, domains::TREE, b"fabricated_tree_missing_from_packs");
    let fake_intent = domain_digest(B3, domains::INTENT, b"fabricated_intent_missing_from_packs");
    let mut bad_pub_body = vec![
        CborValue::Text("chg_fake".into()),
        fake_rev.to_cbor(),
        fake_tree.to_cbor(),
        fake_intent.to_cbor(),
        CborValue::Array(vec![]),
        CborValue::Array(vec![fake_rev.to_cbor()]),
        CborValue::Uint(1),
        CborValue::Array(vec![dp_meta.to_cbor()]),
        CborValue::Text("usr_alice".into()),
        CborValue::Text("usr_alice".into()),
        CborValue::Text("idem_cli_fake".into()),
        CborValue::Null,
        CborValue::Null,
    ];
    let bad_rh = compute_logged_request_hash(B3, Some("acme"), 10, &bad_pub_body).unwrap();
    let bad_ca_pre = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Text("acme".into()),
        CborValue::Uint(10),
        CborValue::Text("usr_alice".into()),
        CborValue::Text("usr_alice".into()),
        CborValue::Text("idem_cli_fake".into()),
        bad_rh.to_cbor(),
    ]))
    .unwrap();
    bad_pub_body[11] = bad_rh.to_cbor();
    bad_pub_body[12] = CborValue::Array(vec![
        CborValue::Uint(0),
        CborValue::Array(vec![
            alice.key_id().to_cbor(),
            alice
                .sign(domains::CALLER_AUTH, &bad_ca_pre)
                .unwrap()
                .to_cbor(),
        ]),
    ]);
    let bad_f2_entries = vec![CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(10),
        CborValue::Array(bad_pub_body),
    ])];
    let (_, _, bad_leaf) =
        compute_disclosed_entry_commitments(B3, 2, 0, &bad_f2_entries[0], &seeds).unwrap();
    let bad_hdr = FrameHeader {
        ordinal: BoundedSqlInt::new(2).unwrap(),
        prev_frame_digest: Some(raw_frames[1].1.clone()),
        writer_epoch: PositiveSqlInt::ONE,
        writer_node_id: SegmentId::parse("node_primary").unwrap(),
        journal_clock_ms: BoundedSqlInt::new(1_020).unwrap(),
        entry_count: 1,
        entries_root: compute_entries_root(B3, &[bad_leaf]).unwrap(),
    };
    let bad_hdr_cbor = bad_hdr.encode_canonical().unwrap();
    let bad_sig = node1.sign(domains::JFRAME_SIG, &bad_hdr_cbor).unwrap();
    let bad_f2_raw = cbor_encode(&CborValue::Array(vec![
        CborValue::Bytes(bad_hdr_cbor),
        node1.key_id().to_cbor(),
        bad_sig.to_cbor(),
        CborValue::Array(bad_f2_entries),
    ]))
    .unwrap();

    let bad_store_dir = tmp.join("bad_store");
    std::fs::create_dir_all(bad_store_dir.join("journal")).unwrap();
    std::fs::write(bad_store_dir.join("journal/0.cbor"), &raw_frames[0].0).unwrap();
    std::fs::write(bad_store_dir.join("journal/1.cbor"), &raw_frames[1].0).unwrap();
    std::fs::write(bad_store_dir.join("journal/2.cbor"), &bad_f2_raw).unwrap();
    let bad_dp_path = bad_store_dir.join(&dp_meta.physical_key);
    std::fs::create_dir_all(bad_dp_path.parent().unwrap()).unwrap();
    std::fs::write(
        &bad_dp_path,
        &sorted_packs
            .iter()
            .find(|(m, _)| m.physical_key == dp_meta.physical_key)
            .unwrap()
            .1,
    )
    .unwrap();

    let out_missing_closure = Command::new(wvn_bin)
        .args([
            "verify-store",
            bad_store_dir.to_str().unwrap(),
            "--trust-genesis",
            &genesis_hex,
        ])
        .output()
        .unwrap();
    assert!(
        !out_missing_closure.status.success(),
        "verify-store must reject fabricated RevisionHeader absent from pack closure"
    );
    let err_txt = String::from_utf8_lossy(&out_missing_closure.stderr);
    assert!(
        err_txt.contains("RevisionHeader") || err_txt.contains("missing .widx closure"),
        "unexpected error: {err_txt}"
    );

    let _ = std::fs::remove_dir_all(&tmp);
}
