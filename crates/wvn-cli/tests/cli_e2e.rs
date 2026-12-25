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
    let ulid_p1 = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, 1).unwrap();
    let blob_body = b"cli-hello-world";
    let blob_id = digest_bytes(B3, blob_body);
    let (pack_bytes, pack_footer, pack_key, widx_dig) = build_raw_pack(
        &acme_seg,
        PackKind::DataPack,
        B3,
        &ulid_p1,
        &[(blob_id, MemberKind::WholeBlob, blob_body)],
    )
    .unwrap();
    let pack_meta = CatalogedPackMeta {
        physical_key: pack_key.clone(),
        repo_id: acme_seg,
        pack_digest: Digest::new(B3, pack_footer.pack_blake3_32.to_vec()).unwrap(),
        widx_digest: widx_dig,
        pack_kind: PackKind::DataPack,
        hash_alg: B3,
        pack_size_bytes: pack_bytes.len() as u64,
        entry_count: pack_footer.entry_count,
        index_offset: pack_footer.index_offset,
        index_len: pack_footer.index_len,
    };

    let rev1 = domain_digest(B3, domains::REV, b"cli_rev1");
    let tree1 = domain_digest(B3, domains::TREE, b"cli_tree1");
    let intent1 = domain_digest(B3, domains::INTENT, b"cli_intent1");
    let mut pub_body = vec![
        CborValue::Text("chg_cli".into()),
        rev1.to_cbor(),
        tree1.to_cbor(),
        intent1.to_cbor(),
        CborValue::Array(vec![]),
        CborValue::Array(vec![rev1.to_cbor()]),
        CborValue::Uint(1),
        CborValue::Array(vec![pack_meta.to_cbor()]),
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
        (1_000u64, f0_entries),
        (1_010, f1_entries),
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
    let pack_path = store_dir.join(&pack_key);
    std::fs::create_dir_all(pack_path.parent().unwrap()).unwrap();
    std::fs::write(&pack_path, &pack_bytes).unwrap();

    // 1. CLI verify-store succeeds and emits JSON report.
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
    assert!(stdout_store.contains("\"verified_active_packs\":1"));

    // 2. Build a WVNBNDL1 bundle and verify via CLI verify-bundle.
    let pages = partition_bundle_meta_pages(&[pack_meta.to_cbor()], &[], &[], B3).unwrap();
    let bid = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, 55).unwrap();
    let man_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Text(bid.as_str().to_owned()),
        CborValue::Null,
        CborValue::Uint(1_020),
        CborValue::Uint(3),
        tip.to_cbor(),
        CborValue::Uint(1),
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
    bundle.extend_from_slice(&(pack_key.len() as u32).to_be_bytes());
    bundle.extend_from_slice(pack_key.as_bytes());
    bundle.extend_from_slice(&(pack_bytes.len() as u64).to_be_bytes());
    bundle.extend_from_slice(&pack_bytes);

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
    assert!(stdout_bundle.contains("\"verified_packs\":1"));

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

    let _ = std::fs::remove_dir_all(&tmp);
}
