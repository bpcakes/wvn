//! Comprehensive Stage 2 conformance & regression suite verifying `wvn-core`, `wvn-cas`,
//! and `wvn-kernel` byte-for-byte against every frozen `v0.33` vector in `docs/protocol-spec.md`.

use std::collections::{BTreeMap, BTreeSet};

use wvn_cas::{
    ChunkManifest, MemberKind, PackFooter, PackKind, build_raw_pack, decode_local_nibble_segment,
    encode_local_nibble_segment, fastcdc_cut, parse_and_verify_pack, parse_pack_physical_key,
    parse_portable_bundle_stream, partition_bundle_meta_pages,
};
use wvn_core::{
    BoundedSqlInt, CborValue, Digest, FixedUlid, HashAlg, PositiveSqlInt, PqcVerifier,
    QueueAdmissionId, RepoPath, RoleId, SegmentId, SigAlg, blake3_hash, blake3_xof, cbor_decode,
    cbor_encode, clean_auto_restack_3way, clean_auto_restack_3way_budgeted, digest_bytes,
    domain_digest, domains, extract_markdown_code_fences, hex_decode, hex_encode, is_nfc_u17,
    is_prose_guard_path, sha384, sha512, simple_casefold_u17, validate_repo_path,
    validate_scoped_id, validate_segment_id, validate_slash_id,
};
use wvn_kernel::{
    BundleSlot, ChangeRecord, ChangeStatus, ClockChainState, CoLandGroupSpec, CommitLandingItem,
    CredentialStatus, EnqueueParams, EnqueuedBy, EntryFootprint, FootprintKey, FrameClockClass,
    FrameHeader, KernelTraceEvent, MergeTrainState, ReadFreshness, ReadLeaseState,
    RepoCommitLanding, TokenChainGrantLink, TraceKind, TreeFileVersion, assert_frame_disjoint,
    body_digest, compute_coland_group_commit, compute_coland_member_tag, compute_entries_root,
    delegated_caller_grant_reads, direct_caller_grant_reads, entry_leaf,
    frame_digest_from_header_bytes, frame_signature_preimage, has_evict_merge_conflict, machines,
    retract_is_full_rollback, scope_tag_global, scope_tag_repo, verify_projected_bundle_frame,
};
use wvn_sim::{
    OpenSslPqcKeypair, OpenSslPqcVerifier, OracleReply, decode_oracle_reply, encode_oracle_request,
};

#[test]
fn domain_separators_are_37_pairwise_prefix_free_and_null_terminated() {
    assert_eq!(domains::ALL.len(), 37);
    let mut unique = BTreeSet::new();
    for (i, d) in domains::ALL.iter().enumerate() {
        assert!(d.ends_with(b"\0"), "domain {i} missing NUL terminator");
        assert!(unique.insert(*d), "duplicate domain separator");
        for (j, other) in domains::ALL.iter().enumerate() {
            if i != j {
                assert!(
                    !d.starts_with(other),
                    "domain {d:?} is prefixed by {other:?}"
                );
            }
        }
    }
}

#[test]
fn pure_rust_hash_primitives_match_official_test_vectors() {
    // Official BLAKE3 empty-input vector
    assert_eq!(
        hex_encode(&blake3_hash(b"")),
        "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
    );
    // Official NIST FIPS 180-4 SHA-384("abc")
    assert_eq!(
        hex_encode(&sha384(b"abc")),
        "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7"
    );
    // Official NIST FIPS 180-4 SHA-512("abc")
    assert_eq!(
        hex_encode(&sha512(b"abc")),
        "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
    );
}

#[test]
fn canonical_cbor_rejects_non_deterministic_inputs_fail_closed() {
    // Non-minimal uint: 0x18 0x05 encodes 5 in 2 bytes instead of 0x05
    assert!(cbor_decode(&[0x18, 0x05]).is_err());
    // Indefinite array 0x9f ... 0xff
    assert!(cbor_decode(&[0x9f, 0xff]).is_err());
    // Negative int -1 (0x20)
    assert!(cbor_decode(&[0x20]).is_err());
    // CBOR tag 0 (0xc0)
    assert!(cbor_decode(&[0xc0, 0x00]).is_err());
    // Float 0xf9 0x00 0x00
    assert!(cbor_decode(&[0xf9, 0x00, 0x00]).is_err());
    // Unsorted map keys: {"b": 1, "a": 2}
    assert!(cbor_decode(&[0xa2, 0x61, b'b', 0x01, 0x61, b'a', 0x02]).is_err());
    // Duplicate map keys: {"a": 1, "a": 2}
    assert!(cbor_decode(&[0xa2, 0x61, b'a', 0x01, 0x61, b'a', 0x02]).is_err());
    // Trailing byte
    assert!(cbor_decode(&[0x01, 0x00]).is_err());
    // Map encoding sorts keys canonically by encoded CBOR key bytes (shorter key first!)
    let encoded = cbor_encode(&CborValue::Map(vec![
        (CborValue::Text("aa".into()), CborValue::Uint(1)),
        (CborValue::Text("z".into()), CborValue::Uint(2)),
    ]))
    .expect("encode map");
    assert_eq!(hex_encode(&encoded), "a2617a0262616101");
    assert!(cbor_decode(&encoded).is_ok());
}

#[test]
fn ps_wire_vec_01_fastcdc_300k_boundary_and_chunk_manifest() {
    let mut data = Vec::with_capacity(300 * 1024);
    for j in 0u32..300 {
        let mut inp = Vec::with_capacity(18);
        inp.extend_from_slice(b"wvn-cdc-vec-8-");
        inp.extend_from_slice(&j.to_le_bytes());
        data.extend_from_slice(&blake3_xof(&inp, 1024));
    }
    data.truncate(300_000);

    let whole_id = digest_bytes(HashAlg::Blake3_256, &data);
    assert_eq!(
        whole_id.to_hex(),
        "b1c283d1f493ec687253c543286545731d6cdc865498e6c247b8358ee3deb203"
    );

    let cuts = fastcdc_cut(&data);
    assert_eq!(cuts, vec![(0, 294_263), (294_263, 300_000)]);

    let c0_id = digest_bytes(HashAlg::Blake3_256, &data[0..294_263]);
    let c1_id = digest_bytes(HashAlg::Blake3_256, &data[294_263..300_000]);
    assert_eq!(
        c0_id.to_hex(),
        "9a7b2d93132b025d734ef778710e090f207b4f1a9fd0ab35b7546396f0f020de"
    );
    assert_eq!(
        c1_id.to_hex(),
        "7fc66902259a328e5b13f6169f6f941ac3bf090a5f1f410de98c5cbf87fbffd5"
    );

    let (manifest, chunks) =
        ChunkManifest::from_bytes(HashAlg::Blake3_256, &data).expect("chunk manifest");
    assert_eq!(chunks.len(), 2);
    let manifest_cbor = manifest.to_cbor_bytes().expect("encode manifest");
    assert_eq!(manifest_cbor.len(), 126);
    assert_eq!(
        hex_encode(&manifest_cbor),
        "840182015820b1c283d1f493ec687253c543286545731d6cdc865498e6c247b8358ee3deb2031a000493e08282820158209a7b2d93132b025d734ef778710e090f207b4f1a9fd0ab35b7546396f0f020de1a00047d7782820158207fc66902259a328e5b13f6169f6f941ac3bf090a5f1f410de98c5cbf87fbffd5191669"
    );
    let manifest_id = manifest.manifest_id().expect("manifest id");
    assert_eq!(
        manifest_id.to_hex(),
        "a8c2ce6c443eb2a095e6606aaa6316de86668b5f2ca09f75145944cd26b9ba3c"
    );
}

#[test]
fn ps_wire_vec_01_pack_footers_trees_intent_revision_policy_and_conflicts() {
    // DataPack 64-B footer
    let dp_footer_bytes = hex_decode(
        "57564e5041434b31020101000a0000003d9d040000000000ea05000000000000e0e2c6f0d65e721dd86e45704a797b30206d623aa4c6bec797a842d0f1f0094d",
    )
    .expect("dp hex");
    let dp_footer = PackFooter::parse(&dp_footer_bytes).expect("parse dp footer");
    assert_eq!(dp_footer.pack_kind, PackKind::DataPack);
    assert_eq!(dp_footer.hash_alg, HashAlg::Blake3_256);
    assert_eq!(dp_footer.entry_count, 10);
    assert_eq!(dp_footer.index_offset + dp_footer.index_len + 64, 303_975);

    // TreePack 64-B footer
    let tp_footer_bytes = hex_decode(
        "57564e5041434b3101010100080000003d060000000000008805000000000000c4b7d5644594903c60e92161ef5a81666f251dc9b5a9d6bc005233e6adadb735",
    )
    .expect("tp hex");
    let tp_footer = PackFooter::parse(&tp_footer_bytes).expect("parse tp footer");
    assert_eq!(tp_footer.pack_kind, PackKind::TreePack);
    assert_eq!(tp_footer.hash_alg, HashAlg::Blake3_256);
    assert_eq!(tp_footer.entry_count, 8);
    assert_eq!(tp_footer.index_offset + tp_footer.index_len + 64, 3_077);

    // Canonical CBOR round-trip + domain digest verification across all frozen objects
    let cases: [(&str, &[u8], &str, &str); 7] = [
        (
            "empty_tree",
            domains::TREE,
            "8401f4f480",
            "927744d5f6731a6adaa6cfe76317f30e815062429ae293f25f389b2fcb3965f8",
        ),
        (
            "tree_1",
            domains::TREE,
            "8401f4f48482642e77766e82028382015820bb5d8fe2d2d26dcf7fc53dc430f30512834f9924872ee6fefc73c9620324e8b5f4f4826961737365742e62696e82008582015820b1c283d1f493ec687253c543286545731d6cdc865498e6c247b8358ee3deb20382015820a8c2ce6c443eb2a095e6606aaa6316de86668b5f2ca09f75145944cd26b9ba3cf5f41a000493e082666c69622e727382008582015820c993c038ae3e190aa2098be2891f10d5e100c560bdb69e9dd8e31e81a362e3b782015820c993c038ae3e190aa2098be2891f10d5e100c560bdb69e9dd8e31e81a362e3b7f4f4190af082676d61696e2e7273820085820158202d1ebfa706ba230165250f744796a92accba5e1b6fa357983b65319da33f8e93820158202d1ebfa706ba230165250f744796a92accba5e1b6fa357983b65319da33f8e93f4f40d",
            "5d7727a1143f6cf0cfd5362ce0b1db595a7334befdbc0dc8c22763ed497517a9",
        ),
        (
            "intent_1",
            domains::INTENT,
            "840182015820c775de8cb142b06701e95cfef9c6437b3546cb5e78a3868519a41f519241a99281826377766e656170702d3182015820723d97ec533091b8e78a5eb8fb36233b2cc7281b6f00395629d62896d4f69f9e",
            "313c8f26b25af0e7df06fe866efb33d6e55e5a1b17aca2aa27d1e5746c4f2f7d",
        ),
        (
            "rev_1",
            domains::REV,
            "8d016461636d65656368675f31f68082018182015820e7d2b3e33298d2a3a1d28a866445e60f1406fb337923858b4c20076b9122cdca820158205d7727a1143f6cf0cfd5362ce0b1db595a7334befdbc0dc8c22763ed497517a982015820313c8f26b25af0e7df06fe866efb33d6e55e5a1b17aca2aa27d1e5746c4f2f7df5018201582079d8b0b021e884e7e5bb102c0737d522fc0612e5231813ac8bbbc2dc9a96456588677573725f626f6200677573725f626f62f6f6697468725f626f625f31f6656170702d311904ba",
            "a84ffc951f661850dc4a81c0e5c0abece624dccd75a5be3e2a4092a8ea80e3ff",
        ),
        (
            "policy_1",
            domains::POLICY,
            "8b018100018080a36a736d6f6b653a626f6f7487820158206ef5a3b1378e6a8d99ec8aa6013d9b154ddd48cac08ed5bca6f88e73ebdfd52b656c696e757801816764656661756c748182015820edc8ccc377569131adcbb38c80a112b3f5324f73059b07d712b42873b4467ea4f6016c727573743a636f6d70696c65878201582003f47c837e4e07c8cb302424424c328d70bf50c2b4113fedb18c0202de42e71e656c696e757801816764656661756c748182015820e66556f2326d60923fc3c78b4f170e2810ef62123d81850b1b1fc139a998a483f6f66e72656c656173653a6d6f62696c658782015820fc281ef7baa8b2a3e75f57baf8ce8d50479d563cc5b21761afa5f65d121f272e656c696e757801816764656661756c748182015820fb46e9729435a75f626fa36e0e40bf545c251788911645567d74a031e2838675f6f6a0a1646d61696e8bf5f508040183000102f5f5816c727573743a636f6d70696c65816c727573743a636f6d70696c6581766173743a6d61726b646f776e5f646f63735f6f6e6c79a163696f738481646d61696e6e72656c656173653a6d6f62696c65816a736d6f6b653a626f6f74008080",
            "71817b38a54a118dcbffca38ab4575804ed5078ce8132eaf45cb441555ddd708",
        ),
        (
            "conflict_a_o1_b_o2",
            domains::TREE,
            "8401f5f48182686c696e6b2e747874820482f68282820181487461726765745f6184686368675f6c6566748201582031313131313131313131313131313131313131313131313131313131313131310a68666e20616c70686182820181487461726765745f6284696368675f7269676874820158203232323232323232323232323232323232323232323232323232323232323232181967666e2062657461",
            "034990f72492b385e3d55f2aff17d803521cb3d20ec65fc3034e7f3265d8a744",
        ),
        (
            "conflict_a_o2_b_o1",
            domains::TREE,
            "8401f5f48182686c696e6b2e747874820482f68282820181487461726765745f6184696368675f7269676874820158203232323232323232323232323232323232323232323232323232323232323232181967666e206265746182820181487461726765745f6284686368675f6c6566748201582031313131313131313131313131313131313131313131313131313131313131310a68666e20616c706861",
            "a22880f2605d3a912f7fe0ea339ce3d41beaa48e6cb1ab5d674892e3642c3646",
        ),
    ];

    for (name, domain, cbor_hex, expected_digest_hex) in cases {
        let raw = hex_decode(cbor_hex).expect(name);
        let decoded = cbor_decode(&raw).expect(name);
        let reencoded = cbor_encode(&decoded).expect(name);
        assert_eq!(raw, reencoded, "canonical CBOR mismatch for {name}");
        let digest = domain_digest(HashAlg::Blake3_256, domain, &reencoded);
        assert_eq!(
            digest.to_hex(),
            expected_digest_hex,
            "digest mismatch for {name}"
        );
    }
}

#[test]
fn ps_wire_vec_01_clean_auto_restack_myers_and_patience_swap_vectors() {
    // 1. Myers downward-shift tie-break vector
    let base = b"a\nb\na\na\na\n";
    let approved = b"a\nb\na\na\n";
    let target = b"a\nb\ny\na\na\n";
    assert_eq!(
        digest_bytes(HashAlg::Blake3_256, base).to_hex(),
        "8d64c7748a49c318aa026968024dff64e014bad5d6495ded825d30c7f29654eb"
    );
    assert_eq!(
        digest_bytes(HashAlg::Blake3_256, approved).to_hex(),
        "4ba0d8e1c220bc5a30b99ab914f7f297ce5989678925793601f2ee051c16d0cd"
    );
    assert_eq!(
        digest_bytes(HashAlg::Blake3_256, target).to_hex(),
        "c301e4ecc649135a12d426b4294f6e13ee9938b09037f833d056cd9ee010d8c9"
    );
    let merged = clean_auto_restack_3way(base, approved, target).expect("myers clean merge");
    assert_eq!(merged, b"a\nb\ny\na\n");
    assert_eq!(
        digest_bytes(HashAlg::Blake3_256, &merged).to_hex(),
        "c24b9994bf5d93ef63adac8269530ec4614bdaaa256a21c842e5401501480a65"
    );

    // 2. Patience >128-line swapped-block tie-break vector
    let ps_head: Vec<String> = (0..70).map(|i| format!("head {i}\n")).collect();
    let ps_tail: Vec<String> = (0..70).map(|i| format!("tail {i}\n")).collect();
    let ps_blk_a = vec![
        "block A 1\n".to_owned(),
        "block A 2\n".to_owned(),
        "block A 3\n".to_owned(),
    ];
    let ps_blk_b = vec![
        "block B 1\n".to_owned(),
        "block B 2\n".to_owned(),
        "block B 3\n".to_owned(),
    ];

    let join = |parts: &[&[String]]| -> Vec<u8> {
        let mut s = String::new();
        for p in parts {
            for line in *p {
                s.push_str(line);
            }
        }
        s.into_bytes()
    };

    let swap_base = join(&[&ps_head, &ps_blk_a, &ps_blk_b, &ps_tail]);
    let swap_left = join(&[
        &["head 0 left\n".to_owned()],
        &ps_head[1..],
        &ps_blk_b,
        &ps_blk_a,
        &ps_tail[..69],
        &["tail 69 left\n".to_owned()],
    ]);
    let swap_edit_a = join(&[
        &ps_head,
        &[
            "block A 1\n".to_owned(),
            "block A 2 EDITED\n".to_owned(),
            "block A 3\n".to_owned(),
        ],
        &ps_blk_b,
        &ps_tail,
    ]);
    let swap_edit_b = join(&[
        &ps_head,
        &ps_blk_a,
        &[
            "block B 1\n".to_owned(),
            "block B 2 EDITED\n".to_owned(),
            "block B 3\n".to_owned(),
        ],
        &ps_tail,
    ]);

    assert_eq!(
        digest_bytes(HashAlg::Blake3_256, &swap_base).to_hex(),
        "5bdf12b08373985d400248bb64d329e164e97754200f94a7c92340f9bdc31003"
    );
    assert_eq!(
        digest_bytes(HashAlg::Blake3_256, &swap_left).to_hex(),
        "c62a3d970d2270c78897eb5904ceaabb23cba40dc71bfaf50aba0d8c9c258b78"
    );
    assert_eq!(
        digest_bytes(HashAlg::Blake3_256, &swap_edit_a).to_hex(),
        "3cdf89f94f42b3ba7f064bb6bad4604ebd041c6040e067f779174282b8b6a94e"
    );
    assert_eq!(
        digest_bytes(HashAlg::Blake3_256, &swap_edit_b).to_hex(),
        "b45469d20cff62630f41de40a9b3e526475e930ee9f9c3200c9f97a3452546c4"
    );

    assert_eq!(
        clean_auto_restack_3way(&swap_base, &swap_left, &swap_edit_a),
        None
    );
    let merged_b = clean_auto_restack_3way(&swap_base, &swap_left, &swap_edit_b)
        .expect("stationary block B must merge cleanly");
    assert_eq!(
        digest_bytes(HashAlg::Blake3_256, &merged_b).to_hex(),
        "3b876f4bdb085d3baccbd441cd51327341fcd46843d2777e3caa79b3b0a148a6"
    );

    // NUL-containing binary blobs and exhausted budgets fail closed.
    assert_eq!(
        clean_auto_restack_3way(b"a\x00b", b"a\x00c", b"a\x00d"),
        None
    );
    assert_eq!(
        clean_auto_restack_3way_budgeted(base, approved, target, Some(1)),
        None
    );
}

#[test]
fn prose_guard_blocks_agent_instructions_and_extracts_fences() {
    let no_drivers = BTreeSet::new();
    assert!(is_prose_guard_path("docs/guide.md", false, &no_drivers));
    assert!(is_prose_guard_path("README.md", false, &no_drivers));
    assert!(!is_prose_guard_path("README.md", true, &no_drivers));
    for blocked in [
        "AGENTS.md",
        "AGENTSv2.md",
        "AGENTStips.md",
        "CLAUDE.md",
        "CLAUDEfoo.md",
        "GEMINI.md",
        "SKILL.md",
        "copilotinstructions.md",
        "cursorrules.md",
        ".claude/notes.md",
        ".codex/prompt.md",
        ".agents/role.md",
        ".github/ISSUE_TEMPLATE.md",
        ".cursor/rules.md",
        ".wvn/doc.md",
        "tests/spec.md",
        "__tests__/snap.md",
        "docs/foo.test.md",
        ".md",
        "src/lib.rs",
    ] {
        assert!(
            !is_prose_guard_path(blocked, false, &no_drivers),
            "{blocked} must NOT pass ProseGuard"
        );
    }

    let md = b"# Title\n```rust\nlet x = 1;\n```\n~~~~sh\n```not_closing\necho ok\n~~~~\n";
    let fences = extract_markdown_code_fences(md);
    assert_eq!(fences.len(), 2);
    assert!(String::from_utf8_lossy(&fences[0]).contains("let x = 1;"));
    assert!(String::from_utf8_lossy(&fences[1]).contains("```not_closing"));
    assert!(String::from_utf8_lossy(&fences[1]).contains("echo ok"));
}

#[test]
fn ps_wire_vec_02_journal_headers_and_queue_target_settlement() {
    // journal/0.cbor FrameHeader -> genesis_frame_0_digest
    let f0_hdr_bytes = hex_decode(
        "880100f6016c6e6f64655f7072696d6172791903e80182015820bc2a9c8094ccb77b267510f542f1c6fc14ff95fb4dd49f6456f7edd0c83ce0f4",
    )
    .expect("f0 hex");
    let f0_hdr = FrameHeader::decode_canonical(&f0_hdr_bytes).expect("decode f0 header");
    assert_eq!(f0_hdr.ordinal.get(), 0);
    assert_eq!(f0_hdr.prev_frame_digest, None);
    assert_eq!(f0_hdr.writer_epoch.get(), 1);
    assert_eq!(f0_hdr.writer_node_id.as_str(), "node_primary");
    assert_eq!(f0_hdr.journal_clock_ms.get(), 1_000);
    assert_eq!(f0_hdr.entry_count, 1);
    assert_eq!(f0_hdr.encode_canonical().expect("re-encode"), f0_hdr_bytes);
    assert_eq!(
        f0_hdr.frame_digest().expect("f0 digest").to_hex(),
        "9b6a6dfdee9e9fd69217458709cef3a0163423c7dbe87b5016ab6a8ba16a724b"
    );

    // journal/15.cbor FrameHeader -> ClaimWriterEpoch(2) digest
    let f15_hdr_bytes = hex_decode(
        "88010f820158209484c72ae8d121e9c09a9fc9dc8a6f1469d24b1865c836152c65cb78389a2575026c6e6f64655f7374616e646279192ee00182015820f98a03afc9194467a07e78e2c8b6af9405a9667d279e5fc16296611772cd095f",
    )
    .expect("f15 hex");
    let f15_hdr = FrameHeader::decode_canonical(&f15_hdr_bytes).expect("decode f15 header");
    assert_eq!(f15_hdr.ordinal.get(), 15);
    assert_eq!(f15_hdr.writer_epoch.get(), 2);
    assert_eq!(f15_hdr.writer_node_id.as_str(), "node_standby");
    assert_eq!(f15_hdr.journal_clock_ms.get(), 12_000);
    assert_eq!(
        f15_hdr.frame_digest().expect("f15 digest").to_hex(),
        "64743f14017ae926b529af431ca5cde755e132f0542596e0f43ad73e6bb22adb"
    );
    assert_eq!(
        frame_digest_from_header_bytes(HashAlg::Blake3_256, &f15_hdr_bytes).to_hex(),
        "64743f14017ae926b529af431ca5cde755e132f0542596e0f43ad73e6bb22adb"
    );

    // 831-B JobLeaseInputs-bound QueueTarget Settlement -> SettlementId
    let settlement_bytes = hex_decode(
        "8401886461636d65006c727573743a636f6d70696c65066572756e5f3182015820c4fad948919321c8ce4a63c6927193d86678dffbd1dabf8f1a33a78b8451a79482015820ad83979ad17b53cc50d3d4bc6625445786bbacd4fdf050b7bf79169cd0b17a2a018a820158208686868686868686868686868686868686868686868686868686868686868686820158205d7727a1143f6cf0cfd5362ce0b1db595a7334befdbc0dc8c22763ed497517a9820158205d7727a1143f6cf0cfd5362ce0b1db595a7334befdbc0dc8c22763ed497517a98201582087878787878787878787878787878787878787878787878787878787878787878201582003f47c837e4e07c8cb302424424c328d70bf50c2b4113fedb18c0202de42e71ef5008b6461636d65646d61696e656368675f32018201582085858585858585858585858585858585858585858585858585858585858585858201582086868686868686868686868686868686868686868686868686868686868686866c727573743a636f6d70696c658201582003f47c837e4e07c8cb302424424c328d70bf50c2b4113fedb18c0202de42e71e820158208787878787878787878787878787878787878787878787878787878787878787f606f6f682018c01820158208686868686868686868686868686868686868686868686868686868686868686820158205d7727a1143f6cf0cfd5362ce0b1db595a7334befdbc0dc8c22763ed497517a98201582003f47c837e4e07c8cb302424424c328d70bf50c2b4113fedb18c0202de42e71e8201582087878787878787878787878787878787878787878787878787878787878787878b6461636d65646d61696e656368675f32018201582085858585858585858585858585858585858585858585858585858585858585858201582086868686868686868686868686868686868686868686868686868686868686866c727573743a636f6d70696c658201582003f47c837e4e07c8cb302424424c328d70bf50c2b4113fedb18c0202de42e71e820158208787878787878787878787878787878787878787878787878787878787878787f6061865f5f500f6820158202eaf735f762abe18b1d373d84454176a5266770fc6110f66faedf6d85af598c1",
    )
    .expect("settlement hex");
    assert_eq!(settlement_bytes.len(), 831);
    let val = cbor_decode(&settlement_bytes).expect("decode settlement");
    assert_eq!(cbor_encode(&val).expect("re-encode"), settlement_bytes);
    let sid = domain_digest(HashAlg::Blake3_256, domains::SETTLEMENT, &settlement_bytes);
    assert_eq!(
        sid.to_hex(),
        "20101c9a2f46f749f7fc8ea1f07fec50b79c3fd169afc0575078c9d54f398aaa"
    );
}

#[test]
fn unicode17_nfc_simple_casefold_and_identifier_grammars() {
    // Simple 1-to-1 case-folding preserves 'ß' (unlike full folding to "ss")
    assert_eq!(simple_casefold_u17("straße.txt"), "straße.txt");
    assert_ne!(
        simple_casefold_u17("straße.txt"),
        simple_casefold_u17("strasse.txt")
    );
    assert_eq!(
        simple_casefold_u17("README.md"),
        simple_casefold_u17("readme.md")
    );

    // NFC normalization & Unicode 17.0.0 parity across Hangul, multi-CCC, Kelvin, long-s, final sigma
    let u17_cases: [(&str, bool, &str); 12] = [
        ("caf\u{00e9}.txt", true, "caf\u{00e9}.txt"),
        ("cafe\u{0301}.txt", false, "cafe\u{0301}.txt"),
        (
            "\u{1100}\u{1161}\u{11a8}",
            false,
            "\u{1100}\u{1161}\u{11a8}",
        ),
        ("\u{ac01}", true, "\u{ac01}"),
        ("a\u{0323}\u{0302}", false, "a\u{0323}\u{0302}"),
        ("\u{1ead}", true, "\u{1ead}"),
        ("q\u{0307}\u{0323}", false, "q\u{0307}\u{0323}"),
        ("q\u{0323}\u{0307}", true, "q\u{0323}\u{0307}"),
        ("stra\u{00df}e.txt", true, "stra\u{00df}e.txt"),
        ("\u{017f}", true, "s"),
        ("\u{03c2}", true, "\u{03c3}"),
        ("\u{212a}", false, "k"),
    ];
    for (sample, exp_nfc, exp_fold) in u17_cases {
        assert_eq!(
            is_nfc_u17(sample),
            exp_nfc,
            "is_nfc_u17 mismatch for {sample:?}"
        );
        assert_eq!(
            simple_casefold_u17(sample),
            exp_fold,
            "simple_casefold_u17 mismatch for {sample:?}"
        );
    }
    assert!(validate_repo_path("src/caf\u{00e9}.rs").is_ok());
    assert!(validate_repo_path("src/cafe\u{0301}.rs").is_err());
    assert!(validate_repo_path("packages/@acme/web/bun.lock").is_ok());
    assert!(validate_repo_path("../escape").is_err());
    assert!(validate_repo_path("/leading").is_err());
    assert!(RepoPath::parse("a/b/c").is_ok());

    // Identifier grammars
    assert!(validate_segment_id("acme_repo-1.0").is_ok());
    assert!(validate_segment_id("..").is_err());
    assert!(validate_segment_id("a/b").is_err());
    assert!(validate_slash_id("release/v1.0").is_ok());
    assert!(validate_slash_id("release/../v1").is_err());
    assert!(validate_scoped_id("rust:compile/unit").is_ok());
    assert!(validate_scoped_id("a:b:c").is_err());
}

#[test]
fn wvnpack1_build_parse_nibble_bijection_and_bundle_stream() {
    let repo_id = SegmentId::parse("acme").unwrap();
    let ulid = FixedUlid::from_epoch_seq(PositiveSqlInt::new(1).unwrap(), 7).expect("ulid");
    assert_eq!(ulid.decode_epoch_seq().unwrap(), (1, 7));

    let blob_a = b"hello world".to_vec();
    let id_a = digest_bytes(HashAlg::Blake3_256, &blob_a);
    let blob_b = b"another raw payload".to_vec();
    let id_b = digest_bytes(HashAlg::Blake3_256, &blob_b);

    let (pack_bytes, footer, key, widx_digest) = build_raw_pack(
        &repo_id,
        PackKind::DataPack,
        HashAlg::Blake3_256,
        &ulid,
        &[
            (id_a.clone(), MemberKind::WholeBlob, blob_a.as_slice()),
            (id_b.clone(), MemberKind::WholeBlob, blob_b.as_slice()),
        ],
    )
    .expect("build pack");

    let (parsed_ulid_str, ep, seq) =
        parse_pack_physical_key(&key, "acme", PackKind::DataPack, &footer.pack_blake3_32)
            .expect("parse key");
    assert_eq!(parsed_ulid_str, ulid.as_str());
    assert_eq!((ep, seq), (1, 7));

    let (p_footer, p_widx, members) =
        parse_and_verify_pack(&pack_bytes, None, &BTreeMap::new()).expect("verify pack");
    assert_eq!(p_footer, footer);
    assert_eq!(p_widx, widx_digest);
    assert_eq!(
        members.get(&(id_a.bytes().to_vec(), MemberKind::WholeBlob)),
        Some(&blob_a)
    );
    assert_eq!(
        members.get(&(id_b.bytes().to_vec(), MemberKind::WholeBlob)),
        Some(&blob_b)
    );

    // Bijective LocalPackStore nibble encoding
    for seg_str in ["acme", "Repo.Name-01", "a", "Z_9"] {
        let seg = SegmentId::parse(seg_str).unwrap();
        let (high, low) = encode_local_nibble_segment(&seg);
        let decoded = decode_local_nibble_segment(&high, &low).expect("decode nibble");
        assert_eq!(decoded, seg);
    }

    // Greedy BundleMetaPage partitioner
    let pages = partition_bundle_meta_pages(
        &[
            CborValue::Bytes(vec![1u8; 100]),
            CborValue::Bytes(vec![2u8; 100]),
        ],
        &[CborValue::Bytes(vec![3u8; 50])],
        &[CborValue::Bytes(vec![4u8; 50])],
        HashAlg::Blake3_256,
    )
    .expect("partition");
    assert_eq!(pages.len(), 1);
    let (page0_cbor, page0_digest) = pages[0].clone();

    // WVNBNDL1 stream parse round-trip with valid 10-field PortableBundleManifest
    let tip = Digest::new(HashAlg::Blake3_256, vec![0x55; 32]).unwrap();
    let signer_kid = Digest::new(HashAlg::Blake3_256, vec![0x66; 32]).unwrap();
    let inner_manifest = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Text(ulid.as_str().to_owned()),
        CborValue::Null,
        CborValue::Uint(10_000),
        CborValue::Uint(1), // journal_len
        tip.to_cbor(),
        CborValue::Uint(1), // total_packs
        CborValue::Uint(1), // total_redactions
        CborValue::Uint(1), // total_retired_refs
        CborValue::Array(vec![page0_digest.to_cbor()]),
    ]))
    .unwrap();
    let signed_manifest = cbor_encode(&CborValue::Array(vec![
        CborValue::Bytes(inner_manifest),
        signer_kid.to_cbor(),
        CborValue::Array(vec![CborValue::Uint(1), CborValue::Bytes(vec![0u8; 4_627])]),
    ]))
    .unwrap();
    let frame0 = cbor_encode(&CborValue::Array(vec![CborValue::Uint(0)])).unwrap();

    let mut stream = Vec::new();
    stream.extend_from_slice(b"WVNBNDL1");
    stream.extend_from_slice(&(signed_manifest.len() as u32).to_be_bytes());
    stream.extend_from_slice(&signed_manifest);
    stream.extend_from_slice(&(page0_cbor.len() as u32).to_be_bytes());
    stream.extend_from_slice(&page0_cbor);
    stream.extend_from_slice(&(frame0.len() as u32).to_be_bytes());
    stream.extend_from_slice(&frame0);
    stream.extend_from_slice(&(key.len() as u32).to_be_bytes());
    stream.extend_from_slice(key.as_bytes());
    stream.extend_from_slice(&(pack_bytes.len() as u64).to_be_bytes());
    stream.extend_from_slice(&pack_bytes);

    let parsed_stream = parse_portable_bundle_stream(&stream).expect("parse stream");
    assert_eq!(parsed_stream.signed_manifest_cbor, signed_manifest);
    assert_eq!(parsed_stream.meta_pages_cbor, vec![page0_cbor]);
    assert_eq!(parsed_stream.frames_cbor, vec![frame0]);
    assert_eq!(parsed_stream.packs.len(), 1);
    assert_eq!(parsed_stream.packs[0].0, key);
}

#[test]
fn openssl_pqc_mldsa87_and_slhdsa256s_sign_verify_and_filtered_bundle_frame() {
    let verifier = match OpenSslPqcVerifier::discover() {
        Ok(verifier) => verifier,
        Err(err) if std::env::var_os("WVN_REQUIRE_PQC").is_none() => {
            eprintln!("Skipping the optional OpenSSL test ({err})");
            return;
        }
        Err(err) => panic!("WVN_REQUIRE_PQC is set but OpenSSL discovery failed ({err})"),
    };
    let node_kp = OpenSslPqcKeypair::from_seed_label(
        &verifier,
        SigAlg::MlDsa87,
        b"node_primary_mldsa",
        HashAlg::Blake3_256,
    )
    .expect("ML-DSA-87 keygen");
    let root_kp = OpenSslPqcKeypair::from_seed_label(
        &verifier,
        SigAlg::SlhDsaShake256s,
        b"root_alice_slhdsa",
        HashAlg::Blake3_256,
    )
    .expect("SLH-DSA-SHAKE-256s keygen");

    // Verify both PQC algorithms sign and verify, and fail closed on message tampering.
    let root_payload = b"test-root-command";
    let root_sig = root_kp
        .sign(domains::OP_SIGN, root_payload)
        .expect("slh-dsa sign");
    verifier
        .verify(
            root_kp.verifying_key(),
            domains::OP_SIGN,
            root_payload,
            &root_sig,
        )
        .expect("slh-dsa verify");
    assert!(
        verifier
            .verify(
                root_kp.verifying_key(),
                domains::OP_SIGN,
                b"tampered",
                &root_sig
            )
            .is_err()
    );
    // Algorithm downgrade / cross-key rejection
    assert!(
        verifier
            .verify(
                node_kp.verifying_key(),
                domains::OP_SIGN,
                root_payload,
                &root_sig
            )
            .is_err()
    );

    // Build a real 2-entry frame (slot 0: global, slot 1: repo "payroll"), sign with ML-DSA-87,
    // and verify filtered bundle non-omission rules for Filter::Repo("acme").
    let mut seeds: BTreeMap<String, [u8; 32]> = BTreeMap::new();
    seeds.insert("acme".into(), [0x11; 32]);
    seeds.insert("payroll".into(), [0x22; 32]);

    // PublishCheckpoint without advance_votes, so it may share a frame.
    let e0 = CborValue::Array(vec![
        CborValue::Null,
        CborValue::Uint(9),
        CborValue::Array(vec![
            CborValue::Uint(1),
            Digest::new(HashAlg::Blake3_256, vec![0xaa; 32])
                .unwrap()
                .to_cbor(),
            Digest::new(HashAlg::Blake3_256, vec![0xbb; 32])
                .unwrap()
                .to_cbor(),
            Digest::new(HashAlg::Blake3_256, vec![0xcc; 32])
                .unwrap()
                .to_cbor(),
            CborValue::Uint(2_000),
            CborValue::Array(vec![]),
        ]),
    ]);
    let e1 = CborValue::Array(vec![
        CborValue::Text("payroll".into()),
        CborValue::Uint(11),
        CborValue::Array(vec![]),
    ]);
    let e0_cbor = cbor_encode(&e0).unwrap();
    let e1_cbor = cbor_encode(&e1).unwrap();

    let st0 = scope_tag_global(HashAlg::Blake3_256, 1, 0);
    let bd0 = body_digest(HashAlg::Blake3_256, None, 1, 0, &e0_cbor);
    let leaf0 = entry_leaf(HashAlg::Blake3_256, 0, &st0, &bd0).unwrap();

    let st1 = scope_tag_repo(HashAlg::Blake3_256, &seeds["payroll"], 1, 1, "payroll").unwrap();
    let bd1 = body_digest(HashAlg::Blake3_256, Some(&seeds["payroll"]), 1, 1, &e1_cbor);
    let leaf1 = entry_leaf(HashAlg::Blake3_256, 1, &st1, &bd1).unwrap();

    let entries_root = compute_entries_root(HashAlg::Blake3_256, &[leaf0, leaf1]).unwrap();
    let prev = Digest::new(HashAlg::Blake3_256, vec![0xaa; 32]).unwrap();
    let hdr = FrameHeader {
        ordinal: BoundedSqlInt::new(1).unwrap(),
        prev_frame_digest: Some(prev),
        writer_epoch: PositiveSqlInt::new(1).unwrap(),
        writer_node_id: SegmentId::parse("node_primary").unwrap(),
        journal_clock_ms: BoundedSqlInt::new(2_000).unwrap(),
        entry_count: 2,
        entries_root,
    };
    let hdr_cbor = hdr.encode_canonical().unwrap();
    assert!(frame_signature_preimage(&hdr_cbor).starts_with(domains::JFRAME_SIG));
    let writer_sig = node_kp.sign(domains::JFRAME_SIG, &hdr_cbor).unwrap();

    // Valid filtered bundle frame for "acme": slot 0 disclosed (global), slot 1 withheld ("payroll")
    let acme_bundle_frame = cbor_encode(&CborValue::Array(vec![
        CborValue::Bytes(hdr_cbor.clone()),
        node_kp.key_id().to_cbor(),
        writer_sig.to_cbor(),
        CborValue::Array(vec![
            CborValue::Array(vec![CborValue::Uint(0), e0]),
            CborValue::Array(vec![
                CborValue::Uint(1),
                CborValue::Array(vec![st1.to_cbor(), bd1.to_cbor()]),
            ]),
        ]),
    ]))
    .unwrap();
    let (vhdr, _vkid, vsig, slots) =
        verify_projected_bundle_frame(&acme_bundle_frame, Some("acme"), &seeds)
            .expect("valid acme filtered frame");
    assert_eq!(vhdr, hdr);
    assert!(matches!(slots[0], BundleSlot::Disclosed(_)));
    assert!(matches!(slots[1], BundleSlot::Withheld { .. }));
    verifier
        .verify(
            node_kp.verifying_key(),
            domains::JFRAME_SIG,
            &hdr_cbor,
            &vsig,
        )
        .expect("verify writer sig");

    // Attack: try withholding slot 1 in a "payroll" bundle — ScopeTag non-omission MUST catch it!
    assert!(
        verify_projected_bundle_frame(&acme_bundle_frame, Some("payroll"), &seeds).is_err(),
        "withholding a payroll entry in a payroll bundle must fail closed"
    );
}

#[test]
fn read_lease_clock_chain_and_footprint_disjointness() {
    // 1. ReadLeaseState continuous clock & inclusive min_seen_ordinal
    let mut lease = ReadLeaseState::new(
        BoundedSqlInt::new(5).unwrap(), // covers ordinals 0..=4
        PositiveSqlInt::new(1).unwrap(),
        10_000,
        BoundedSqlInt::new(10_000).unwrap(),
        None,
    );
    assert!(
        !lease
            .requires_inline_refresh(
                ReadFreshness::Ordinary {
                    min_seen_ordinal: Some(4)
                },
                19_999
            )
            .unwrap()
    );
    // min_seen_ordinal == 5 == applied_log_len => MUST refresh inline!
    assert!(
        lease
            .requires_inline_refresh(
                ReadFreshness::Ordinary {
                    min_seen_ordinal: Some(5)
                },
                15_000
            )
            .unwrap()
    );
    // Exact 10,000 ms lease expiry => MUST refresh inline!
    assert!(
        lease
            .requires_inline_refresh(
                ReadFreshness::Ordinary {
                    min_seen_ordinal: None
                },
                20_000
            )
            .unwrap()
    );
    // Post-takeover security-narrowing drain: 11,000 ms blocked, 11,001 ms allowed!
    lease
        .record_takeover(
            BoundedSqlInt::new(6).unwrap(),
            PositiveSqlInt::new(2).unwrap(),
            BoundedSqlInt::new(20_000).unwrap(),
            50_000,
        )
        .unwrap();
    assert!(!lease.can_acknowledge_security_narrowing(61_000));
    assert!(lease.can_acknowledge_security_narrowing(61_001));

    // 2. ClockChainState consecutive >12h guard
    let mut clk = ClockChainState::from_genesis(BoundedSqlInt::new(1_000).unwrap());
    // 1h autonomous OK, 1h + 1ms autonomous rejected
    assert!(
        clk.validate_and_advance(
            BoundedSqlInt::new(1_000 + 3_600_001).unwrap(),
            FrameClockClass::WriterAutonomousOnly,
            0
        )
        .is_err()
    );
    // First 13h signed jump OK
    let t1 = 1_000 + 13 * 3_600_000;
    clk.validate_and_advance(
        BoundedSqlInt::new(t1).unwrap(),
        FrameClockClass::ClientOrAdminSigned {
            has_live_global_admin_cmd: false,
        },
        0,
    )
    .expect("first 13h jump allowed");
    // Second consecutive 13h jump without GlobalAdmin rejected in full store
    let t2 = t1 + 13 * 3_600_000;
    assert_eq!(
        clk.validate_and_advance(
            BoundedSqlInt::new(t2).unwrap(),
            FrameClockClass::ClientOrAdminSigned {
                has_live_global_admin_cmd: false,
            },
            0
        )
        .unwrap_err()
        .code(),
        Some("ERR_CONSECUTIVE_CLOCK_JUMP")
    );
    // Allowed with a live GlobalAdmin command
    clk.validate_and_advance(
        BoundedSqlInt::new(t2).unwrap(),
        FrameClockClass::ClientOrAdminSigned {
            has_live_global_admin_cmd: true,
        },
        0,
    )
    .expect("second 13h jump allowed with GlobalAdmin");

    // 3. PS-MUT-00 footprint disjointness & global QueueAdmissionFence.consumed
    let gid = FixedUlid::from_epoch_seq(PositiveSqlInt::new(1).unwrap(), 99).unwrap();
    let mut s_enq = EntryFootprint::new();
    s_enq.write(FootprintKey::RepoQueueSeq("repo_a".into()));
    s_enq.enqueued_coland_groups.push(gid.clone());

    let mut s_land = EntryFootprint::new();
    s_land.read(FootprintKey::RepoQueueSeq("repo_b".into()));
    s_land.consumed_coland_groups.push(gid);

    // Even across distinct repositories, co-framing Enqueue(gid) with CommitLanding consuming gid MUST fail!
    assert!(assert_frame_disjoint(&[s_enq.clone(), s_land.clone()]).is_err());
    assert!(assert_frame_disjoint(&[s_land, s_enq]).is_err());

    // Direct & delegated CallerGrantReads propagate resolved_issuer_owner across child links
    let k0 = Digest::new(HashAlg::Blake3_256, vec![1; 32]).unwrap();
    let k1 = Digest::new(HashAlg::Blake3_256, vec![2; 32]).unwrap();
    let direct = direct_caller_grant_reads(Some("acme"), "usr_bob", &k0, &[RoleId::Lead]);
    assert!(direct.contains(&FootprintKey::Principal("usr_bob".into())));
    let delegated = delegated_caller_grant_reads(
        Some("acme"),
        "usr_bob",
        &[RoleId::Lead],
        &[
            TokenChainGrantLink {
                token_id: [1; 16],
                ancestor_token_ids: vec![],
                actor_id: "agt_1".into(),
                issuer_key_id: k0,
                enrolled_issuer_id: Some("iss_1".into()),
                holder_key_id: Some(k1.clone()),
            },
            TokenChainGrantLink {
                token_id: [2; 16],
                ancestor_token_ids: vec![[1; 16]],
                actor_id: "agt_2".into(),
                issuer_key_id: k1,
                enrolled_issuer_id: None, // inherits iss_1
                holder_key_id: None,
            },
        ],
    )
    .expect("delegated grant reads");
    assert!(delegated.contains(&FootprintKey::KeyOwner(1, "iss_1".into())));
    assert!(delegated.contains(&FootprintKey::Principal("agt_2".into())));
}

#[test]
fn v033_merge_train_constrained_auto_enqueue_coland_retract_and_evict_conflict() {
    let d = |b: u8| Digest::new(HashAlg::Blake3_256, vec![b; 32]).unwrap();
    let mut train = MergeTrainState::new();

    // Seed changes: parent chg_p and child chg_c in repo "acme"
    train.changes.insert(
        ("acme".into(), "chg_p".into()),
        ChangeRecord::new_with_head(d(1), ChangeStatus::Approved),
    );
    train.changes.insert(
        ("acme".into(), "chg_c".into()),
        ChangeRecord::new_with_head(d(2), ChangeStatus::Approved),
    );

    let cred = EnqueuedBy {
        sponsor_id: "usr_bob".into(),
        actors: vec!["usr_bob".into()],
        key_ids: vec![d(9)],
        token_ids: vec![],
        issuer_ids: vec![],
    };

    // Enqueue chg_p, then chg_c depending on chg_p
    train
        .enqueue(EnqueueParams {
            repo_id: "acme".into(),
            branch: "main".into(),
            change_id: "chg_p".into(),
            qadm_id: QueueAdmissionId::new(PositiveSqlInt::new(1).unwrap()),
            expected_rev: d(1),
            depends_on_change: None,
            co_land_group: None,
            is_writer_autonomous: false,
            auto_enqueue_enabled: true,
            auto_base_chain_landed: true,
            enqueued_by: Some(cred.clone()),
        })
        .expect("enqueue parent");

    train
        .enqueue(EnqueueParams {
            repo_id: "acme".into(),
            branch: "main".into(),
            change_id: "chg_c".into(),
            qadm_id: QueueAdmissionId::new(PositiveSqlInt::new(2).unwrap()),
            expected_rev: d(2),
            depends_on_change: Some("chg_p".into()),
            co_land_group: None,
            is_writer_autonomous: false,
            auto_enqueue_enabled: true,
            auto_base_chain_landed: true,
            enqueued_by: Some(cred.clone()),
        })
        .expect("enqueue dependent child");

    // N60 (v0.33): Caller publishes a new revision on chg_c -> pops chg_c from queue,
    // clears auto_enq_blocked, MUST NOT clear constrained_auto_enq_blocked!
    train
        .on_publish_revision(
            "acme",
            "chg_c",
            &[d(2)],
            vec![d(3)],
            ChangeStatus::Ready,
            false,
        )
        .expect("publish rev on chg_c");

    let auto_err = train
        .enqueue(EnqueueParams {
            repo_id: "acme".into(),
            branch: "main".into(),
            change_id: "chg_c".into(),
            qadm_id: QueueAdmissionId::new(PositiveSqlInt::new(3).unwrap()),
            expected_rev: d(3),
            depends_on_change: None,
            co_land_group: None,
            is_writer_autonomous: true,
            auto_enqueue_enabled: true,
            auto_base_chain_landed: true,
            enqueued_by: None,
        })
        .expect_err(
            "v0.33 N60: WriterAutonomous auto_enqueue MUST be blocked after depends_on_change",
        );
    assert_eq!(auto_err.code(), Some("ERR_AUTO_ENQUEUE_BLOCKED"));

    // Caller unconstrained solo Enqueue clears constrained_auto_enq_blocked
    train
        .enqueue(EnqueueParams {
            repo_id: "acme".into(),
            branch: "main".into(),
            change_id: "chg_c".into(),
            qadm_id: QueueAdmissionId::new(PositiveSqlInt::new(3).unwrap()),
            expected_rev: d(3),
            depends_on_change: None,
            co_land_group: None,
            is_writer_autonomous: false,
            auto_enqueue_enabled: true,
            auto_base_chain_landed: true,
            enqueued_by: Some(cred.clone()),
        })
        .expect("caller unconstrained enqueue succeeds");
    assert!(!train.constrained_auto_enq_blocked.contains(&(
        "acme".into(),
        "main".into(),
        "chg_c".into()
    )));

    // Revoked enqueued_by sponsor MUST block WriterAutonomous CommitLanding
    let mut live_creds = CredentialStatus::default();
    live_creds
        .queue_manage_sponsors
        .insert(("acme".into(), "usr_bob".into()));
    let mut revoked_creds = live_creds.clone();
    revoked_creds.revoked_principals.insert("usr_bob".into());
    let land_err = train
        .commit_landing_group(
            &[RepoCommitLanding {
                repo_id: "acme".into(),
                repo_alg: HashAlg::Blake3_256,
                branch: "main".into(),
                is_writer_autonomous: true,
                auto_land_enabled: true,
                items: vec![CommitLandingItem {
                    change_id: "chg_p".into(),
                    revision_id: d(1),
                    landed_at_ms: 5_000,
                }],
            }],
            &revoked_creds,
            5_000,
            0,
        )
        .expect_err("revoked sponsor blocks autonomous landing");
    assert_eq!(land_err.code(), Some("ERR_QUEUE_CALLER_REVOKED"));

    // Atomic 2-repo CoLandGroupSpec commit verification
    let gid = FixedUlid::from_epoch_seq(PositiveSqlInt::new(1).unwrap(), 42).unwrap();
    let nonce_a = [0xaa; 32];
    let nonce_b = [0xbb; 32];
    let tag_a =
        compute_coland_member_tag(HashAlg::Blake3_256, &nonce_a, "acme", "main", "chg_pair_a")
            .unwrap();
    let tag_b =
        compute_coland_member_tag(HashAlg::Blake3_256, &nonce_b, "web", "main", "chg_pair_b")
            .unwrap();
    let gcommit = compute_coland_group_commit(HashAlg::Blake3_256, &gid, &[tag_a, tag_b]).unwrap();

    train.changes.insert(
        ("acme".into(), "chg_pair_a".into()),
        ChangeRecord::new_with_head(d(10), ChangeStatus::Approved),
    );
    train.changes.insert(
        ("web".into(), "chg_pair_b".into()),
        ChangeRecord::new_with_head(d(20), ChangeStatus::Approved),
    );
    live_creds
        .queue_manage_sponsors
        .insert(("web".into(), "usr_bob".into()));

    train
        .enqueue(EnqueueParams {
            repo_id: "acme".into(),
            branch: "main".into(),
            change_id: "chg_pair_a".into(),
            qadm_id: QueueAdmissionId::new(PositiveSqlInt::new(4).unwrap()),
            expected_rev: d(10),
            depends_on_change: None,
            co_land_group: Some(CoLandGroupSpec {
                group_id: gid.clone(),
                member_nonce: nonce_a,
                expected_repos: 2,
                group_commit: gcommit.clone(),
            }),
            is_writer_autonomous: false,
            auto_enqueue_enabled: true,
            auto_base_chain_landed: true,
            enqueued_by: Some(cred.clone()),
        })
        .unwrap();
    train
        .enqueue(EnqueueParams {
            repo_id: "web".into(),
            branch: "main".into(),
            change_id: "chg_pair_b".into(),
            qadm_id: QueueAdmissionId::new(PositiveSqlInt::new(1).unwrap()),
            expected_rev: d(20),
            depends_on_change: None,
            co_land_group: Some(CoLandGroupSpec {
                group_id: gid.clone(),
                member_nonce: nonce_b,
                expected_repos: 2,
                group_commit: gcommit,
            }),
            is_writer_autonomous: false,
            auto_enqueue_enabled: true,
            auto_base_chain_landed: true,
            enqueued_by: Some(cred),
        })
        .unwrap();

    // Landing only 1 of 2 co-land repos fails with ERR_INCOMPLETE_COLAND_GROUP
    let incomplete = train
        .commit_landing_group(
            &[RepoCommitLanding {
                repo_id: "acme".into(),
                repo_alg: HashAlg::Blake3_256,
                branch: "main".into(),
                is_writer_autonomous: true,
                auto_land_enabled: true,
                items: vec![CommitLandingItem {
                    change_id: "chg_pair_a".into(),
                    revision_id: d(10),
                    landed_at_ms: 6_000,
                }],
            }],
            &live_creds,
            6_000,
            0,
        )
        .expect_err("solo landing of co-land pair must fail");
    assert_eq!(incomplete.code(), Some("ERR_INCOMPLETE_COLAND_GROUP"));

    // Co-framed 2-repo landing succeeds atomically!
    train
        .commit_landing_group(
            &[
                RepoCommitLanding {
                    repo_id: "acme".into(),
                    repo_alg: HashAlg::Blake3_256,
                    branch: "main".into(),
                    is_writer_autonomous: true,
                    auto_land_enabled: true,
                    items: vec![CommitLandingItem {
                        change_id: "chg_pair_a".into(),
                        revision_id: d(10),
                        landed_at_ms: 6_000,
                    }],
                },
                RepoCommitLanding {
                    repo_id: "web".into(),
                    repo_alg: HashAlg::Blake3_256,
                    branch: "main".into(),
                    is_writer_autonomous: true,
                    auto_land_enabled: true,
                    items: vec![CommitLandingItem {
                        change_id: "chg_pair_b".into(),
                        revision_id: d(20),
                        landed_at_ms: 6_000,
                    }],
                },
            ],
            &live_creds,
            6_000,
            0,
        )
        .expect("atomic 2-repo co-landing succeeds");
    assert!(train.landed_co_land_groups.contains(&gid));

    // v0.32 Merkle-only retract_is_full_rollback = shape1_ok && !shape3_ok
    assert!(retract_is_full_rollback(true, false));
    assert!(!retract_is_full_rollback(true, true));
    assert!(!retract_is_full_rollback(false, false));

    // v0.32 erasure- and chunk-safe EvictReason::MergeConflict
    let mut base = BTreeMap::new();
    let mut tip = BTreeMap::new();
    let mut cand = BTreeMap::new();
    base.insert(
        "f.txt".into(),
        TreeFileVersion {
            exists: true,
            is_regular: true,
            is_chunked: false,
            executable: false,
            blob_id: Some(d(1)),
            bytes: Some(b"line1\n".to_vec()),
        },
    );
    tip.insert(
        "f.txt".into(),
        TreeFileVersion {
            exists: true,
            is_regular: true,
            is_chunked: false,
            executable: false,
            blob_id: Some(d(2)),
            bytes: None, // erased via RedactContent!
        },
    );
    cand.insert(
        "f.txt".into(),
        TreeFileVersion {
            exists: true,
            is_regular: true,
            is_chunked: false,
            executable: false,
            blob_id: Some(d(3)),
            bytes: Some(b"line1\nedit\n".to_vec()),
        },
    );
    assert!(
        has_evict_merge_conflict(&base, &tip, &cand),
        "erased competing blob must count as MergeConflict, never silently fall back to empty bytes"
    );

    // Chunked competing file must also count as MergeConflict!
    tip.get_mut("f.txt").unwrap().bytes = Some(b"line1\nother\n".to_vec());
    tip.get_mut("f.txt").unwrap().is_chunked = true;
    assert!(has_evict_merge_conflict(&base, &tip, &cand));
}

#[test]
fn kernel_trace_event_and_oracle_wire_framing() {
    let d = |b: u8| Digest::new(HashAlg::Blake3_256, vec![b; 32]).unwrap();
    let ev = KernelTraceEvent {
        ordinal: BoundedSqlInt::new(3).unwrap(),
        writer_epoch: PositiveSqlInt::new(1).unwrap(),
        machine: SegmentId::parse(machines::PARALLEL_MERGE_TRAIN).unwrap(),
        trace_kind: TraceKind::Action(SegmentId::parse("Enqueue").unwrap()),
        pre_state_digest: d(1),
        post_state_digest: d(2),
        abstract_projection: CborValue::Array(vec![CborValue::Uint(1)]),
    };
    let encoded = ev.encode_canonical().expect("encode trace event");
    let decoded = KernelTraceEvent::decode_canonical(&encoded).expect("decode trace event");
    assert_eq!(decoded, ev);

    // Oracle framing matches formal/runner/ORACLE.md example:
    // [1, 203, 0, h'80'] => 00 00 00 07 84 01 18 cb 00 41 80
    let req = encode_oracle_request(203, &[CborValue::Uint(0), CborValue::Bytes(vec![0x80])])
        .expect("encode oracle req");
    assert_eq!(hex_encode(&req), "00000007840118cb004180");

    // Expected reply payload 83 01 00 f5 => [1, 0, true]
    let reply = decode_oracle_reply(&hex_decode("830100f5").unwrap()).expect("decode oracle reply");
    assert_eq!(reply, OracleReply::Decision(CborValue::Bool(true)));
}
