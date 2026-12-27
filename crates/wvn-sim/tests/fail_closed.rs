//! Inputs the frozen `v0.33` rules reject, or must survive, that valid vectors alone do not exercise.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Cursor;

use wvn_cas::{
    BundleStreamReader, CatalogedPackMeta, ChunkManifest, FastCdcSplitter, MemberKind, PackFooter,
    PackKind, WVNPACK_FOOTER_LEN, ZSTD_MAX_WINDOW_BYTES, ZstdCodec, build_raw_pack,
    decode_local_nibble_segment, encode_local_nibble_segment, fastcdc_cut, parse_and_verify_pack,
    parse_pack_frame_envelope, parse_pack_physical_key, partition_bundle_meta_pages,
    read_verified_member_seek_for_repo, verify_pack_seek_streaming, verify_rfc8878_header,
};
use wvn_core::{
    Blake3Hasher, BoundedSqlInt, CborValue, CoreError, Digest, DigestHasher, FixedUlid, HashAlg,
    M_SQL_MAX, PositiveSqlInt, PqcVerifier, QueueAdmissionId, SegmentId, SigAlg, Signature,
    VerifyingKey, blake3_hash, blake3_xof, cbor_encode, clean_auto_restack_3way, digest_bytes,
    domain_digest, domains, extract_markdown_code_fences, is_prose_guard_path,
};
use wvn_kernel::{
    ChangeRecord, ChangeStatus, CoLandGroupSpec, CommitLandingItem, CredentialStatus,
    EnqueueParams, EnqueuedBy, FrameHeader, JournalReplayState, MergeTrainState, ReadFreshness,
    ReadLeaseState, RepoCommitLanding, TokenChainGrantLink, compute_coland_group_commit,
    compute_coland_member_tag, compute_disclosed_entry_commitments, compute_entries_root,
    content::pack_scope_manifest_digest, delegated_caller_grant_reads, entry_leaf,
    scan_bundle_frame_repo_seeds, verify_projected_bundle_frame,
};
use wvn_verify::HistoricalPackStore;

const B3: HashAlg = HashAlg::Blake3_256;

fn d(b: u8) -> Digest {
    Digest::new(B3, vec![b; 32]).unwrap()
}

fn n(value: u64) -> BoundedSqlInt {
    BoundedSqlInt::new(value).unwrap()
}

#[test]
fn tip_progress_and_takeover_cannot_renew_a_read_lease() {
    let read = ReadFreshness::Ordinary {
        min_seen_ordinal: None,
    };
    let mut lease = ReadLeaseState::new(n(5), PositiveSqlInt::ONE, 10_000, n(10_000), None);
    assert!(lease.requires_inline_refresh(read, 20_000).unwrap());
    lease.record_tip_advanced(n(6), n(20_000), 20_000).unwrap();
    assert!(lease.requires_inline_refresh(read, 20_001).unwrap());
    assert!(lease.validate_post_refresh_read(read, 20_001).is_err());
    lease.record_head_not_found(20_001).unwrap();
    assert!(!lease.requires_inline_refresh(read, 20_002).unwrap());

    // Even an unexpired lease from the old epoch cannot authorize the new writer.
    lease
        .record_takeover(n(7), PositiveSqlInt::new(2).unwrap(), n(30_000), 20_003)
        .unwrap();
    assert!(lease.requires_inline_refresh(read, 20_004).unwrap());
    lease.record_head_not_found(20_004).unwrap();
    assert!(lease.is_ordinary_lease_valid(30_003));
    assert!(!lease.is_ordinary_lease_valid(30_004));
    assert!(!lease.can_acknowledge_security_narrowing(31_003));
    assert!(lease.can_acknowledge_security_narrowing(31_004));
}

#[test]
fn delayed_head_for_an_old_cursor_or_epoch_cannot_refresh_the_tip() {
    let mut lease = ReadLeaseState::new(n(5), PositiveSqlInt::ONE, 10_000, n(10_000), None);
    lease.record_tip_advanced(n(6), n(10_001), 15_000).unwrap();
    assert_eq!(lease.last_uncontested_tip_ms, 10_000);
    for start in [14_999, 15_000] {
        let before = lease.clone();
        assert!(lease.record_head_not_found(start).is_err());
        assert_eq!(lease, before);
    }
    // At the same timestamp only the probed key disambiguates the two cursors.
    assert!(
        lease
            .record_head_not_found_at(n(5), PositiveSqlInt::ONE, 15_000)
            .is_err()
    );
    lease
        .record_head_not_found_at(n(6), PositiveSqlInt::ONE, 15_000)
        .unwrap();
    assert!(lease.is_ordinary_lease_valid(15_000));
    lease
        .record_takeover(n(7), PositiveSqlInt::new(2).unwrap(), n(20_001), 16_000)
        .unwrap();
    assert!(lease.record_head_not_found(15_999).is_err());
    assert!(
        lease
            .record_head_not_found_at(n(7), PositiveSqlInt::ONE, 16_000)
            .is_err()
    );
    assert!(!lease.is_ordinary_lease_valid(16_001));
    lease.record_head_not_found(16_001).unwrap();
    assert!(lease.is_ordinary_lease_valid(16_001));
    lease.halt_fenced();
    assert!(lease.record_head_not_found(16_002).is_err());
    assert!(!lease.is_ordinary_lease_valid(16_002));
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
            .commit_landing_group(&landing(true, &[("chg", d(1))]), &revoked, 6_000, 0)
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
            train_with_approved_change()
                .enqueue(params)
                .unwrap_err()
                .code(),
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
        (
            approved(),
            vec![("chg", d(66))],
            "ERR_EXPECTED_REV_MISMATCH",
        ),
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
            .commit_landing_group(
                &landing(false, &items),
                &CredentialStatus::default(),
                6_000,
                0,
            )
            .unwrap_err();
        assert_eq!(err.code(), Some(code));
        assert_eq!(train, before, "a rejected landing must not change state");
    }

    let mut train = approved();
    train
        .commit_landing_group(
            &landing(false, &[("chg", d(1))]),
            &CredentialStatus::default(),
            6_000,
            0,
        )
        .unwrap();
    let landed = train.changes.values().next().unwrap();
    assert!(landed.is_head_landed());
    // Approvals signed up to the landing frame's clock are spent, not just those up to `landed_at_ms`.
    assert_eq!(landed.last_landed_ms, 6_000);

    for clock in [0, 4_999] {
        let result = approved().commit_landing_group(
            &landing(false, &[("chg", d(1))]),
            &CredentialStatus::default(),
            clock,
            0,
        );
        assert!(
            matches!(result, Err(CoreError::BoundsViolation(_))),
            "clock {clock}"
        );
    }
}

#[test]
fn each_landing_window_must_have_one_to_64_items_before_the_group_commits() {
    for count in [0u8, 1, 64, 65] {
        let mut train = train_with_approved_change();
        let [first] = landing(false, &[("chg", d(1))]);
        let [mut second] = landing(false, &[]);
        second.repo_id = "web".into();
        for id in 1..=count {
            let change_id = format!("chg{id}");
            train.changes.insert(
                (second.repo_id.clone(), change_id.clone()),
                ChangeRecord::new_with_head(d(id), ChangeStatus::Approved),
            );
            second.items.push(CommitLandingItem {
                change_id,
                revision_id: d(id),
                landed_at_ms: 5_000,
            });
        }
        let before = train.clone();
        let result =
            train.commit_landing_group(&[first, second], &CredentialStatus::default(), 6_000, 0);
        if matches!(count, 1 | 64) {
            result.unwrap();
            assert!(
                train
                    .changes
                    .values()
                    .all(|c| c.status == ChangeStatus::Landed)
            );
        } else {
            assert!(
                matches!(result, Err(CoreError::BoundsViolation(_))),
                "window size {count}"
            );
            assert_eq!(
                train, before,
                "invalid sibling window must abort the whole group"
            );
        }
    }
}

#[test]
fn publication_compares_heads_before_changing_the_queue() {
    let mut train = train_with_approved_change();
    train.enqueue(enqueue("main", 1, Some(bob()))).unwrap();
    for autonomous in [false, true] {
        let before = train.clone();
        let err = train
            .on_publish_revision(
                "acme",
                "chg",
                &[d(2)],
                vec![d(3)],
                ChangeStatus::Ready,
                autonomous,
            )
            .unwrap_err();
        assert_eq!(err.code(), Some("ERR_EXPECTED_HEADS_MISMATCH"));
        assert_eq!(train, before);
    }

    train
        .on_publish_revision(
            "acme",
            "chg",
            &[d(1)],
            vec![d(3)],
            ChangeStatus::Ready,
            true,
        )
        .unwrap();
    let change = train.changes.values().next().unwrap();
    assert_eq!(change.heads, [d(3)]);
    assert_eq!(change.status, ChangeStatus::Queued);
    assert_eq!(
        train.queue_entries.values().next().unwrap().expected_rev,
        d(3)
    );
}

#[test]
fn publication_must_match_every_head_in_order() {
    let mut train = train_with_approved_change();
    train
        .on_publish_revision(
            "acme",
            "chg",
            &[d(1)],
            vec![d(1), d(2)],
            ChangeStatus::Divergent,
            false,
        )
        .unwrap();
    let before = train.clone();
    for stale in [vec![d(1)], vec![d(2), d(1)], vec![d(1), d(3)]] {
        let err = train
            .on_publish_revision(
                "acme",
                "chg",
                &stale,
                vec![d(4)],
                ChangeStatus::Ready,
                false,
            )
            .unwrap_err();
        assert_eq!(err.code(), Some("ERR_EXPECTED_HEADS_MISMATCH"));
        assert_eq!(train, before);
    }
    train
        .on_publish_revision(
            "acme",
            "chg",
            &[d(1), d(2)],
            vec![d(4)],
            ChangeStatus::Ready,
            false,
        )
        .unwrap();
}

#[test]
fn missing_and_abandoned_changes_start_with_empty_heads() {
    let mut train = train_with_approved_change();
    train.on_abandon("acme", "chg").unwrap();
    for id in ["new", "chg"] {
        let before = train.clone();
        assert!(
            train
                .on_publish_revision("acme", id, &[d(1)], vec![d(2)], ChangeStatus::Ready, false)
                .is_err()
        );
        assert_eq!(train, before);
        train
            .on_publish_revision("acme", id, &[], vec![d(2)], ChangeStatus::Ready, false)
            .unwrap();
    }
}

#[test]
fn autonomous_publication_cannot_replace_a_landed_head() {
    let mut train = train_with_approved_change();
    train
        .commit_landing_group(
            &landing(false, &[("chg", d(1))]),
            &CredentialStatus::default(),
            6_000,
            0,
        )
        .unwrap();
    let before = train.clone();
    let err = train
        .on_publish_revision(
            "acme",
            "chg",
            &[d(1)],
            vec![d(2)],
            ChangeStatus::Ready,
            true,
        )
        .unwrap_err();
    assert_eq!(err.code(), Some("ERR_CHANGE_ALREADY_LANDED"));
    assert_eq!(train, before);
}

#[test]
fn publish_revision_bounds_heads_and_status() {
    use ChangeStatus::{Abandoned, Approved, Divergent, Landed, NeedsRepair, Queued, Ready, Wip};
    let publish = |heads: u8, status, autonomous| {
        let mut train = train_with_approved_change();
        // A divergent publication adds one revision alongside the surviving heads.
        let previous: Vec<_> = (1..heads.max(2)).map(d).collect();
        let change = train.changes.values_mut().next().unwrap();
        change.heads = previous.clone();
        if previous.len() > 1 {
            change.status = Divergent;
        }
        let before = train.clone();
        let result = train.on_publish_revision(
            "acme",
            "chg",
            &previous,
            (1..=heads)
                .map(|h| if h == heads { d(100) } else { d(h) })
                .collect(),
            status,
            autonomous,
        );
        assert!(
            result.is_ok() || train == before,
            "a rejected publication must not change state"
        );
        result
    };
    for (heads, status) in [
        (1, Wip),
        (1, Ready),
        (2, Wip),
        (2, Ready),
        (2, Divergent),
        (16, Ready),
    ] {
        assert!(
            publish(heads, status, false).is_ok(),
            "{heads} heads, {status:?}"
        );
    }
    for (heads, status) in [(0, Ready), (17, Ready), (1, Divergent)] {
        assert!(
            publish(heads, status, false).is_err(),
            "{heads} heads, {status:?}"
        );
    }
    for status in [Approved, Queued, Landed, NeedsRepair, Abandoned] {
        for autonomous in [false, true] {
            assert!(publish(1, status, autonomous).is_err(), "{status:?}");
        }
        assert!(publish(2, status, false).is_err(), "{status:?}");
    }
    assert!(publish(1, Ready, true).is_ok());
}

#[test]
fn abandon_drops_every_head() {
    let mut train = train_with_approved_change();
    train.on_abandon("acme", "chg").unwrap();
    let change = train.changes.values().next().unwrap();
    assert_eq!(
        (change.heads.as_slice(), change.status),
        (&[][..], ChangeStatus::Abandoned)
    );
}

#[test]
fn delegated_token_chains_hold_one_to_nine_links() {
    let link = TokenChainGrantLink {
        token_id: [1; 16],
        ancestor_token_ids: vec![],
        actor_id: "agt".into(),
        issuer_key_id: d(1),
        enrolled_issuer_id: Some("iss".into()),
        holder_key_id: None,
    };
    for (links, accepted) in [(0, false), (1, true), (9, true), (10, false)] {
        let chain = vec![link.clone(); links];
        let reads = delegated_caller_grant_reads(Some("acme"), "usr_bob", &[], &chain);
        assert_eq!(reads.is_ok(), accepted, "{links} links");
    }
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

/// Decodes the stand-in "zstd" frames below: a real RFC 8878 header, then the member repeated from one byte.
struct RepeatCodec;

impl ZstdCodec for RepeatCodec {
    fn decompress(
        &self,
        frame: &[u8],
        len: usize,
        _dict: Option<&[u8]>,
    ) -> wvn_core::Result<Vec<u8>> {
        Ok(vec![frame[9]; len])
    }
}

/// A pack holding `len` copies of `z`, compressed to exactly `stored` bytes after the 3-byte frame header.
fn compressed_pack(len: usize, stored: usize, with_dict: bool) -> Vec<u8> {
    let dict = b"dictionary";
    let dict_id = digest_bytes(B3, dict);
    let body = vec![b'z'; len];
    let mut frame = if with_dict {
        dict_id.bytes().to_vec()
    } else {
        Vec::new()
    };
    frame.extend_from_slice(b"\x28\xb5\x2f\xfd\xa0"); // single segment, 4-byte Frame_Content_Size
    frame.extend_from_slice(&(len as u32).to_le_bytes());
    frame.resize(stored, b'z');

    // Build the pack around a raw member of the stored length, then relabel it as compressed.
    let repo = SegmentId::parse("acme").unwrap();
    let ulid = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, 1).unwrap();
    let id = digest_bytes(B3, &body);
    let (mut pack, footer, ..) = build_raw_pack(
        &repo,
        PackKind::DataPack,
        B3,
        &ulid,
        &[
            (id.clone(), MemberKind::WholeBlob, &frame),
            (dict_id.clone(), MemberKind::RawDict0, dict),
        ],
    )
    .unwrap();
    let row = usize::from(id.bytes() > dict_id.bytes());
    let record = footer.index_offset as usize + 1024 + 2 * 32 + row * 17;
    let offset = u64::from_le_bytes(pack[record..record + 8].try_into().unwrap()) as usize;
    pack[offset + 1] = if with_dict { 0x03 } else { 0x01 };
    pack[record + 12..record + 16].copy_from_slice(&(len as u32).to_le_bytes());
    reseal(&mut pack);
    pack
}

#[test]
fn compressed_members_must_be_over_64_bytes_and_shrink() {
    for (len, stored, with_dict, accepted) in [
        (65, 64, false, true),
        (65, 65, false, false),
        (65, 66, false, false),
        (64, 20, false, false),
        (300, 299, true, true), // the 32-byte dictionary ID counts towards the stored size
        (300, 300, true, false),
        (64, 50, true, false),
    ] {
        let pack = compressed_pack(len, stored, with_dict);
        let result = parse_and_verify_pack(&pack, Some(&RepeatCodec), &BTreeMap::new());
        assert_eq!(
            result.is_ok(),
            accepted,
            "{len} B stored as {stored}, dict {with_dict}: {result:?}"
        );
    }
}

/// Refresh the checksum so that verification reaches the directory and member checks.
fn reseal(pack: &mut Vec<u8>) {
    let body_len = pack.len() - WVNPACK_FOOTER_LEN;
    let mut footer = PackFooter::parse(&pack[body_len..]).unwrap();
    pack.truncate(body_len);
    footer.pack_blake3_32 = blake3_hash(pack);
    pack.extend_from_slice(&footer.to_bytes());
}

#[test]
fn directory_must_cover_the_payload_exactly() {
    for kind in [MemberKind::WholeBlob, MemberKind::RawDict0] {
        // The last byte matches the first fanout byte. A cross-boundary read would
        // therefore still satisfy the content digest in the shorter payload case.
        let body = b"bytes\0";
        let pack = one_member_pack(kind, digest_bytes(B3, body), body);
        let end = pack.len() - WVNPACK_FOOTER_LEN;
        let footer = PackFooter::parse(&pack[end..]).unwrap();
        let offset = footer.index_offset as usize;
        let directory = &pack[offset..end];
        assert_eq!(body.last(), directory.first());
        for size in [offset - 1, offset, offset + 1] {
            let mut altered = pack[..offset].to_vec();
            altered.resize(size, 0);
            altered.extend_from_slice(directory);
            let mut updated = footer.clone();
            updated.index_offset = size as u64;
            updated.pack_blake3_32 = blake3_hash(&altered);
            altered.extend_from_slice(&updated.to_bytes());
            let result = parse_and_verify_pack(&altered, None, &BTreeMap::new());
            if size == offset {
                result.unwrap();
            } else {
                assert!(
                    matches!(result, Err(CoreError::InvalidPack(_))),
                    "{kind:?}, payload {size}"
                );
            }
        }
    }
}

#[test]
fn only_the_final_fastcdc_chunk_may_be_short() {
    use wvn_core::bounds::{FASTCDC_MAX, FASTCDC_MIN};
    let min = FASTCDC_MIN as u32;
    let max = FASTCDC_MAX as u32;
    for (lengths, valid) in [
        (vec![min + 1], true),
        (vec![min, 1], true),
        (vec![min, min], true),
        (vec![max, max, 1], true),
        (vec![1, min], false),
        (vec![min - 1, 2], false),
        (vec![min, min - 1, 1], false),
        (vec![min, 0], false),
        (vec![min, max + 1], false),
    ] {
        let manifest = ChunkManifest {
            whole_blob_id: d(1),
            total_size_bytes: lengths.iter().copied().map(u64::from).sum(),
            chunks: lengths.iter().map(|&len| (d(2), len)).collect(),
        };
        let raw = manifest.to_cbor_bytes().unwrap();
        assert_eq!(
            ChunkManifest::from_cbor_bytes(&raw).is_ok(),
            valid,
            "{lengths:?}"
        );
    }
}

#[test]
fn pack_members_of_every_kind_must_match_their_content_id() {
    let record = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Uint(7),
    ]))
    .unwrap();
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
                MemberKind::SignedJobSettlement | MemberKind::SignedReceipt => {
                    3 + 2 + record.len() - 1
                }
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
    assert_eq!(
        encode_local_nibble_segment(&acme),
        ("gggg".into(), "bdnf".into())
    );

    let longest = SegmentId::parse("z".repeat(128)).unwrap();
    let (high, low) = encode_local_nibble_segment(&longest);
    assert_eq!((high.len(), low.len()), (128, 128));
    assert_eq!(decode_local_nibble_segment(&high, &low).unwrap(), longest);

    for (high, low) in [
        ("gggg", "bdn"),
        ("", ""),
        ("gq", "ba"),
        ("GG", "bd"),
        ("c", "p"),
    ] {
        assert!(
            decode_local_nibble_segment(high, low).is_err(),
            "{high:?}/{low:?}"
        );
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
    let build = |levels: usize, mark: &str, tail: &str| {
        let mut text = String::new();
        for k in 0..levels {
            text += &format!("{mark}\n{}\n{k}\n", k + 1);
        }
        text += &format!("{levels}\n");
        for i in 0..130 {
            text += &format!("{mark}{}\n", i % 3);
        }
        text + "keep 1\nkeep 2\n" + tail
    };
    // 500 nested levels (~882k line scans <= MAX_PATIENCE_WORK_UNITS = 1_048_576) merge cleanly
    // on a small 256 KiB stack without recursion overflow.
    let merged = merge_on_stack(
        256 * 1024,
        build(500, "p", ""),
        build(500, "q", ""),
        build(500, "p", "right\n"),
    );
    assert_eq!(merged, Some(build(500, "q", "right\n")));

    // Crafted quadratic Patience bombs (1,000 levels ~16 KB and 7,500 levels ~135 KB) exhaust
    // MAX_PATIENCE_WORK_UNITS and fail closed quickly instead of stalling for seconds.
    assert_eq!(
        merge_on_stack(
            256 * 1024,
            build(1_000, "p", ""),
            build(1_000, "q", ""),
            build(1_000, "p", "right\n"),
        ),
        None
    );
    assert_eq!(
        clean_auto_restack_3way(
            build(7_500, "p", "").as_bytes(),
            build(7_500, "q", "").as_bytes(),
            build(7_500, "p", "right\n").as_bytes(),
        ),
        None
    );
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
        "docs/AGENTS\nnotes.md",
        "docs/claude\nrules.md",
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
        "\n", "\r\n", "\r", "\u{b}", "\u{c}", "\u{1c}", "\u{1d}", "\u{1e}", "\u{85}", "\u{2028}",
        "\u{2029}",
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
        compute_disclosed_entry_commitments(B3, ORDINAL, i, e, &seeds())
            .unwrap()
            .2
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
        compute_disclosed_entry_commitments(B3, ORDINAL, 1, &entry(Some("web"), 11), &seeds())
            .unwrap();
    let hidden = projected_frame(
        vec![disclosed(&claim), withheld(&tag, &body)],
        &[leaf(0, &claim), web_leaf],
    );
    assert!(verify_projected_bundle_frame(&hidden, Some("acme"), &seeds()).is_err());
}

#[test]
fn full_bundle_checks_projection_size_even_when_every_slot_is_disclosed() {
    use CborValue::{Array, Bytes, Text, Uint};
    use wvn_core::bounds::MAX_JOURNAL_FRAME_BYTES;
    // Test the framing layer independently of the semantics of the opaque body.
    let frame = |size| {
        let large = Array(vec![
            Text("acme".into()),
            Uint(11),
            Array(vec![Bytes(vec![0; size])]),
        ]);
        let small = entry(Some("web"), 11);
        let leaves = [
            compute_disclosed_entry_commitments(B3, ORDINAL, 0, &large, &seeds())
                .unwrap()
                .2,
            compute_disclosed_entry_commitments(B3, ORDINAL, 1, &small, &seeds())
                .unwrap()
                .2,
        ];
        projected_frame(
            vec![Array(vec![Uint(0), large]), disclosed(&small)],
            &leaves,
        )
    };
    // Both sizes use a five-byte CBOR length header. The full view just fits.
    // Filtering for acme expands the tiny web entry into a digest pair.
    let overhead = frame(65_536).len() - 65_536;
    let full = frame(MAX_JOURNAL_FRAME_BYTES - overhead);
    assert_eq!(full.len(), MAX_JOURNAL_FRAME_BYTES);
    let err = verify_projected_bundle_frame(&full, None, &seeds()).unwrap_err();
    assert_eq!(err.code(), Some("ERR_JOURNAL_FRAME_TOO_LARGE"));
}

#[test]
fn withheld_slots_need_the_filter_seed_and_the_frame_hash_algorithm() {
    let (tag, body, leaf) =
        compute_disclosed_entry_commitments(B3, ORDINAL, 0, &entry(Some("web"), 11), &seeds())
            .unwrap();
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

// ---------------------------------------------------------------------------------------------
// Regression tests: mixed-alg co-landings, zstd 8 MiB single-segment window, boundary guards
// ---------------------------------------------------------------------------------------------

#[test]
fn mixed_algorithm_coland_group_uses_each_partners_own_algorithm() {
    let gid = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, 988).unwrap();
    let members = [
        ("team0", HashAlg::Blake3_256, "main", "c0", [0x11u8; 32]),
        ("team1", HashAlg::Sha384, "main", "c1", [0x22u8; 32]),
        ("team2", HashAlg::Sha512, "main", "c2", [0x33u8; 32]),
    ];

    // Each partner computes its own MemberTag using THAT partner's own repo hash algorithm.
    let tags: Vec<Digest> = members
        .iter()
        .map(|(repo, alg, branch, chg, nonce)| {
            compute_coland_member_tag(*alg, nonce, repo, branch, chg).unwrap()
        })
        .collect();

    let mut train = MergeTrainState::new();
    let mut windows = Vec::new();
    for (idx, (repo, alg, branch, chg, nonce)) in members.iter().enumerate() {
        let rev = Digest::new(*alg, vec![(idx + 1) as u8; alg.width()]).unwrap();
        train.changes.insert(
            ((*repo).into(), (*chg).into()),
            ChangeRecord::new_with_head(rev.clone(), ChangeStatus::Approved),
        );
        let group_commit = compute_coland_group_commit(*alg, &gid, &tags).unwrap();
        train
            .enqueue(EnqueueParams {
                repo_id: (*repo).into(),
                branch: (*branch).into(),
                change_id: (*chg).into(),
                qadm_id: QueueAdmissionId::new(PositiveSqlInt::ONE),
                expected_rev: rev.clone(),
                depends_on_change: None,
                co_land_group: Some(CoLandGroupSpec {
                    group_id: gid.clone(),
                    member_nonce: *nonce,
                    expected_repos: 3,
                    group_commit,
                }),
                is_writer_autonomous: false,
                auto_enqueue_enabled: true,
                auto_base_chain_landed: true,
                enqueued_by: Some(bob()),
            })
            .unwrap();
        windows.push(RepoCommitLanding {
            repo_id: (*repo).into(),
            repo_alg: *alg,
            branch: (*branch).into(),
            is_writer_autonomous: false,
            auto_land_enabled: true,
            items: vec![CommitLandingItem {
                change_id: (*chg).into(),
                revision_id: rev,
                landed_at_ms: 5_000,
            }],
        });
    }

    // Valid mixed-algorithm atomic co-landing must succeed cleanly.
    train
        .commit_landing_group(&windows, &CredentialStatus::default(), 6_000, 0)
        .unwrap();
    assert!(train.landed_co_land_groups.contains(&gid));

    // Enqueue must reject a CoLandGroupSpec whose group_commit algorithm disagrees with repo_alg.
    let mut bad_alg_train = MergeTrainState::new();
    let rev_b3 = Digest::new(HashAlg::Blake3_256, vec![1; 32]).unwrap();
    bad_alg_train.changes.insert(
        ("team0".into(), "c0".into()),
        ChangeRecord::new_with_head(rev_b3.clone(), ChangeStatus::Approved),
    );
    let wrong_commit = compute_coland_group_commit(HashAlg::Sha384, &gid, &tags).unwrap();
    let err = bad_alg_train
        .enqueue(EnqueueParams {
            repo_id: "team0".into(),
            branch: "main".into(),
            change_id: "c0".into(),
            qadm_id: QueueAdmissionId::new(PositiveSqlInt::ONE),
            expected_rev: rev_b3,
            depends_on_change: None,
            co_land_group: Some(CoLandGroupSpec {
                group_id: gid.clone(),
                member_nonce: [0x11; 32],
                expected_repos: 3,
                group_commit: wrong_commit,
            }),
            is_writer_autonomous: false,
            auto_enqueue_enabled: true,
            auto_base_chain_landed: true,
            enqueued_by: Some(bob()),
        })
        .unwrap_err();
    assert_eq!(err.code(), Some("ERR_COLAND_GROUP_MISMATCH"));

    // Computing all partner tags with m_i.repo_alg instead of m_j.repo_alg must fail verification.
    let mut wrong_tags_train = MergeTrainState::new();
    for (idx, (repo, alg, branch, chg, nonce)) in members.iter().enumerate() {
        let rev = Digest::new(*alg, vec![(idx + 1) as u8; alg.width()]).unwrap();
        wrong_tags_train.changes.insert(
            ((*repo).into(), (*chg).into()),
            ChangeRecord::new_with_head(rev.clone(), ChangeStatus::Approved),
        );
        let hom_tags: Vec<Digest> = members
            .iter()
            .map(|(r, _, b, c, n)| compute_coland_member_tag(*alg, n, r, b, c).unwrap())
            .collect();
        let bad_commit = compute_coland_group_commit(*alg, &gid, &hom_tags).unwrap();
        wrong_tags_train
            .enqueue(EnqueueParams {
                repo_id: (*repo).into(),
                branch: (*branch).into(),
                change_id: (*chg).into(),
                qadm_id: QueueAdmissionId::new(PositiveSqlInt::ONE),
                expected_rev: rev,
                depends_on_change: None,
                co_land_group: Some(CoLandGroupSpec {
                    group_id: gid.clone(),
                    member_nonce: *nonce,
                    expected_repos: 3,
                    group_commit: bad_commit,
                }),
                is_writer_autonomous: false,
                auto_enqueue_enabled: true,
                auto_base_chain_landed: true,
                enqueued_by: Some(bob()),
            })
            .unwrap();
    }
    let err = wrong_tags_train
        .commit_landing_group(&windows, &CredentialStatus::default(), 6_000, 0)
        .unwrap_err();
    assert_eq!(err.code(), Some("ERR_COLAND_GROUP_MISMATCH"));
}

#[test]
fn zstd_single_segment_and_window_descriptor_enforce_8_mib_cap() {
    let cap = ZSTD_MAX_WINDOW_BYTES as u32;

    // Single-segment (fhd = 0xA0: FCS_Flag=2, Single_Segment=1) sets Window_Size = Frame_Content_Size.
    let single_frame = |ulen: u32, trailing: usize| {
        let mut z = Vec::new();
        z.extend_from_slice(b"\x28\xb5\x2f\xfd\xa0");
        z.extend_from_slice(&ulen.to_le_bytes());
        z.resize(z.len() + trailing, 0);
        z
    };

    // Exact 8 MiB passes, 8 MiB + 1 is rejected even for a 50 MiB-capable Tree member.
    let ok_single = single_frame(cap, 3);
    verify_rfc8878_header(&ok_single, cap as usize).unwrap();
    let mut env_ok = vec![1, 0x01, MemberKind::Tree as u8];
    env_ok.extend_from_slice(&ok_single);
    assert!(
        parse_pack_frame_envelope(PackKind::TreePack, B3, MemberKind::Tree, cap, &env_ok).is_ok()
    );

    let bad_single = single_frame(cap + 1, 3);
    assert!(matches!(
        verify_rfc8878_header(&bad_single, (cap + 1) as usize),
        Err(CoreError::InvalidPack(_))
    ));
    let mut env_bad = vec![1, 0x01, MemberKind::Tree as u8];
    env_bad.extend_from_slice(&bad_single);
    assert!(matches!(
        parse_pack_frame_envelope(PackKind::TreePack, B3, MemberKind::Tree, cap + 1, &env_bad),
        Err(CoreError::InvalidPack(_))
    ));

    // A non-single-segment frame (fhd = 0x80) with explicit 8 MiB window descriptor (0x68: exp=13, man=0)
    // CAN carry a 50 MiB-capable Tree payload > 8 MiB, while window > 8 MiB (0x69: 9 MiB) is rejected.
    let multi_frame = |win_byte: u8, ulen: u32| {
        let mut z = vec![0x28, 0xb5, 0x2f, 0xfd, 0x80, win_byte];
        z.extend_from_slice(&ulen.to_le_bytes());
        z.extend_from_slice(&[0x01, 0x00, 0x00]);
        z
    };
    verify_rfc8878_header(&multi_frame(0x68, cap + 1), (cap + 1) as usize).unwrap();
    assert!(matches!(
        verify_rfc8878_header(&multi_frame(0x69, cap + 1), (cap + 1) as usize),
        Err(CoreError::InvalidPack(_))
    ));

    // Header-only frames with fewer than 3 trailing block-header bytes fail closed (`ZstdHeader.parse`).
    for trailing in [0usize, 1, 2] {
        assert!(matches!(
            verify_rfc8878_header(&single_frame(256, trailing), 256),
            Err(CoreError::InvalidPack(_))
        ));
    }

    // FastCdcChunk (`kind = 4`) forbids 0-byte members (`CorePack.rowAt`).
    let empty_chunk_env = [1u8, 0x00, MemberKind::FastCdcChunk as u8];
    assert!(matches!(
        parse_pack_frame_envelope(
            PackKind::DataPack,
            B3,
            MemberKind::FastCdcChunk,
            0,
            &empty_chunk_env,
        ),
        Err(CoreError::InvalidPack(_))
    ));
}

#[test]
fn enqueue_counter_exhaustion_leaves_block_sets_unchanged() {
    let mut train = train_with_approved_change();
    let key = ("acme".to_owned(), "main".to_owned(), "chg".to_owned());
    train.auto_enq_blocked.insert(key.clone());
    train.constrained_auto_enq_blocked.insert(key);
    train.next_qadm_id.insert("acme".into(), M_SQL_MAX - 1);

    let before = train.clone();
    let res = train.enqueue(enqueue("main", M_SQL_MAX - 1, Some(bob())));
    assert!(matches!(res, Err(CoreError::BoundsViolation(_))));
    assert_eq!(
        train, before,
        "counter exhaustion on Enqueue must not partially mutate auto_enq block sets"
    );
}

#[test]
fn pack_physical_key_and_builder_reject_epoch_at_i64_max() {
    // `3ZZZZZZZZZZZZG000000000001` decodes to (epoch = i64::MAX = M_SQL_MAX, seq = 1), which is
    // outside the legal writer epoch range `1 <= epoch < M_SQL_MAX` (`IncarnationCode.validFor`).
    let ulid_at_max = FixedUlid::parse("3ZZZZZZZZZZZZG000000000001").unwrap();
    assert_eq!(ulid_at_max.decode_epoch_seq().unwrap(), (M_SQL_MAX, 1));

    let repo = SegmentId::parse("acme").unwrap();
    let body = b"hello";
    let id = digest_bytes(B3, body);
    assert!(matches!(
        build_raw_pack(
            &repo,
            PackKind::DataPack,
            B3,
            &ulid_at_max,
            &[(id.clone(), MemberKind::WholeBlob, body)]
        ),
        Err(CoreError::InvalidPack(_))
    ));

    let p_b3 = [0xABu8; 32];
    let bad_key = format!(
        "packs/acme/data/{}-{}.wdpack",
        wvn_core::hex_encode(&p_b3),
        ulid_at_max.as_str()
    );
    assert!(matches!(
        parse_pack_physical_key(&bad_key, "acme", PackKind::DataPack, &p_b3),
        Err(CoreError::InvalidPack(_))
    ));

    // One below M_SQL_MAX (`M_SQL_MAX - 1`, seq = 1) is the maximum legal writer epoch.
    let max_legal =
        FixedUlid::from_epoch_seq(PositiveSqlInt::new(M_SQL_MAX - 1).unwrap(), 1).unwrap();
    let (_, footer, key, _) = build_raw_pack(
        &repo,
        PackKind::DataPack,
        B3,
        &max_legal,
        &[(id, MemberKind::WholeBlob, body)],
    )
    .unwrap();
    let (parsed_ulid, ep, seq) =
        parse_pack_physical_key(&key, "acme", PackKind::DataPack, &footer.pack_blake3_32).unwrap();
    assert_eq!(
        (parsed_ulid.as_str(), ep, seq),
        (max_legal.as_str(), M_SQL_MAX - 1, 1)
    );
}

#[test]
fn canonical_cbor_enforces_u17_nfc_and_exact_depth_32_limit() {
    // Non-NFC UTF-8 ("a" + U+0308 combining diaeresis) must be rejected on both decode and encode.
    let nfd = "a\u{0308}";
    let raw_nfd = [0x63u8, b'a', 0xCC, 0x88];
    assert!(wvn_core::cbor_decode(&raw_nfd).is_err());
    assert!(cbor_encode(&CborValue::Text(nfd.into())).is_err());
    // NFC precomposed "ä" (U+00E4) is accepted.
    let nfc = "\u{00E4}";
    let encoded = cbor_encode(&CborValue::Text(nfc.into())).unwrap();
    assert_eq!(
        wvn_core::cbor_decode(&encoded).unwrap(),
        CborValue::Text(nfc.into())
    );

    // 31 nested arrays wrapping a scalar (32 total levels) is the exact maximum; 32 nested arrays fails.
    let mut depth_31 = vec![0x81u8; 31];
    depth_31.push(0x01);
    assert!(wvn_core::cbor_decode(&depth_31).is_ok());

    let mut depth_32 = vec![0x81u8; 32];
    depth_32.push(0x01);
    assert!(wvn_core::cbor_decode(&depth_32).is_err());
}

#[test]
fn streaming_blake3_hasher_matches_one_shot_across_chunk_boundaries() {
    for len in [
        0usize, 1, 63, 64, 65, 1023, 1024, 1025, 2047, 2048, 2049, 3072, 4096, 10_000, 131_073,
    ] {
        let data: Vec<u8> = (0..len).map(|i| ((i * 31 + 17) & 0xff) as u8).collect();
        let expected = blake3_hash(&data);
        for step in [1usize, 7, 64, 500, 1024, 4096] {
            let mut h = Blake3Hasher::new();
            for chunk in data.chunks(step) {
                h.update(chunk);
            }
            assert_eq!(h.finalize(), expected, "len={len} step={step}");
        }
    }
}

#[test]
fn streaming_bundle_reader_verifies_packs_incrementally_and_rejects_violations() {
    use std::io::Cursor;

    let repo = SegmentId::parse("acme").unwrap();
    let ulid = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, 1).unwrap();
    // > 64 KiB payload exercises multiple 64 KiB streaming hash chunks.
    let body = vec![0x42u8; 150_000];
    let bid = digest_bytes(B3, &body);
    let (pack_bytes, footer, pkey, widx_dig) = build_raw_pack(
        &repo,
        PackKind::DataPack,
        B3,
        &ulid,
        &[(bid, MemberKind::WholeBlob, &body)],
    )
    .unwrap();
    let meta = CatalogedPackMeta {
        physical_key: pkey.clone(),
        repo_id: repo,
        pack_digest: Digest::new(B3, footer.pack_blake3_32.to_vec()).unwrap(),
        widx_digest: widx_dig,
        pack_kind: PackKind::DataPack,
        hash_alg: B3,
        pack_size_bytes: pack_bytes.len() as u64,
        entry_count: footer.entry_count,
        index_offset: footer.index_offset,
        index_len: footer.index_len,
    };
    let pages = partition_bundle_meta_pages(&[meta.to_cbor()], &[], &[], B3).unwrap();
    let (page0_cbor, page0_dig) = pages[0].clone();

    let bundle_id = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, 99).unwrap();
    let make_stream = |filter_repo: Option<&str>, trailing: &[u8]| {
        let inner = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Text(bundle_id.as_str().to_owned()),
            filter_repo.map_or(CborValue::Null, |r| CborValue::Text(r.to_owned())),
            CborValue::Uint(10_000),
            CborValue::Uint(1),
            d(5).to_cbor(),
            CborValue::Uint(1),
            CborValue::Uint(0),
            CborValue::Uint(0),
            CborValue::Array(vec![page0_dig.to_cbor()]),
        ]))
        .unwrap();
        let sm = cbor_encode(&CborValue::Array(vec![
            CborValue::Bytes(inner),
            d(6).to_cbor(),
            CborValue::Array(vec![CborValue::Uint(1), CborValue::Bytes(vec![0u8; 4_627])]),
        ]))
        .unwrap();
        let frame0 = cbor_encode(&CborValue::Array(vec![CborValue::Uint(0)])).unwrap();
        let mut out = Vec::new();
        out.extend_from_slice(b"WVNBNDL1");
        out.extend_from_slice(&(sm.len() as u32).to_be_bytes());
        out.extend_from_slice(&sm);
        out.extend_from_slice(&(page0_cbor.len() as u32).to_be_bytes());
        out.extend_from_slice(&page0_cbor);
        out.extend_from_slice(&(frame0.len() as u32).to_be_bytes());
        out.extend_from_slice(&frame0);
        out.extend_from_slice(&(pkey.len() as u32).to_be_bytes());
        out.extend_from_slice(pkey.as_bytes());
        out.extend_from_slice(&(pack_bytes.len() as u64).to_be_bytes());
        out.extend_from_slice(&pack_bytes);
        out.extend_from_slice(trailing);
        out
    };

    // Valid full stream: verify page, frame, and pack incrementally without buffering the pack payload.
    let valid = make_stream(None, b"");
    let mut reader = BundleStreamReader::open(Cursor::new(&valid)).unwrap();
    // Phase order enforced: frames cannot be read before pages are consumed.
    assert!(reader.next_frame().is_err());
    let (page, _) = reader.next_meta_page().unwrap().unwrap();
    assert_eq!(page.packs, vec![meta.clone()]);
    assert!(reader.next_meta_page().unwrap().is_none());
    let frame = reader.next_frame().unwrap().unwrap();
    assert!(!frame.is_empty());
    assert!(reader.next_frame().unwrap().is_none());
    let (got_key, got_footer, got_widx) = reader.stream_verify_next_pack(&meta).unwrap().unwrap();
    assert_eq!(got_key, pkey);
    assert_eq!(got_footer, footer);
    assert_eq!(got_widx.len(), footer.index_len as usize);
    assert!(reader.stream_verify_next_pack(&meta).unwrap().is_none());
    reader.finish().unwrap();

    // Foreign-repo disclosure inside a filtered bundle fails closed on page decode.
    let foreign = make_stream(Some("payroll"), b"");
    let mut freader = BundleStreamReader::open(Cursor::new(&foreign)).unwrap();
    assert!(matches!(
        freader.next_meta_page(),
        Err(CoreError::InvalidBundle(_))
    ));

    // Trailing byte after stream EOF fails closed in finish().
    let extra = make_stream(None, b"\x00");
    let mut ereader = BundleStreamReader::open(Cursor::new(&extra)).unwrap();
    assert!(ereader.next_meta_page().unwrap().is_some());
    assert!(ereader.next_frame().unwrap().is_some());
    assert!(ereader.stream_verify_next_pack(&meta).unwrap().is_some());
    assert!(matches!(ereader.finish(), Err(CoreError::InvalidBundle(_))));

    // Single-bit corruption inside the streamed >64 KiB pack payload fails BLAKE3 verification.
    let mut corrupt = make_stream(None, b"");
    let payload_byte = corrupt.len() - pack_bytes.len() + 100_000;
    corrupt[payload_byte] ^= 0x01;
    let mut creader = BundleStreamReader::open(Cursor::new(&corrupt)).unwrap();
    assert!(creader.next_meta_page().unwrap().is_some());
    assert!(creader.next_frame().unwrap().is_some());
    assert!(matches!(
        creader.stream_verify_next_pack(&meta),
        Err(CoreError::InvalidPack(_))
    ));
}

// =============================================================================================
// P1 #5: Pack-level repository ownership isolation (`PS-WIRE-REL-01`)
// =============================================================================================

#[test]
fn pack_ingestion_rejects_cross_repo_unreferenced_records_ps_wire_rel_01() {
    let repo_a = SegmentId::parse("repo_a").unwrap();
    let fake_sig = CborValue::Array(vec![CborValue::Uint(1), CborValue::Bytes(vec![0u8; 8])]);
    let zero_d = Digest::new(B3, vec![0x11; 32]).unwrap();

    let make_rev_hdr = |repo: &str| -> (Digest, Vec<u8>) {
        let raw = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Text(repo.into()),
            CborValue::Text("chg_1".into()),
            CborValue::Null,
            CborValue::Array(vec![]),
            CborValue::Array(vec![CborValue::Uint(0), CborValue::Map(vec![])]),
            zero_d.to_cbor(),
            zero_d.to_cbor(),
            CborValue::Bool(false),
            CborValue::Uint(1),
            CborValue::Null,
            CborValue::Array(vec![]),
            CborValue::Uint(1000),
        ]))
        .unwrap();
        (domain_digest(B3, domains::REV, &raw), raw)
    };

    let make_settlement = |origin_repo: &str, qt_repo: Option<&str>| -> (Digest, Vec<u8>) {
        let qt = match qt_repo {
            None => CborValue::Null,
            Some(qr) => CborValue::Array(vec![
                CborValue::Text(qr.into()),
                CborValue::Text("main".into()),
                CborValue::Text("chg_1".into()),
            ]),
        };
        let pay = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Array(vec![
                CborValue::Text(origin_repo.into()),
                CborValue::Uint(0),
                CborValue::Text("chk:a".into()),
                CborValue::Uint(1),
                CborValue::Uint(1),
                CborValue::Text("run_1".into()),
                zero_d.to_cbor(),
                zero_d.to_cbor(),
            ]),
            CborValue::Array(vec![
                zero_d.to_cbor(),
                CborValue::Null,
                zero_d.to_cbor(),
                zero_d.to_cbor(),
                zero_d.to_cbor(),
                CborValue::Bool(true),
                CborValue::Uint(0),
                qt,
                CborValue::Null,
                CborValue::Null,
            ]),
            CborValue::Array(vec![CborValue::Uint(0), CborValue::Null]),
        ]))
        .unwrap();
        let outer = cbor_encode(&CborValue::Array(vec![
            CborValue::Bytes(pay.clone()),
            fake_sig.clone(),
        ]))
        .unwrap();
        (domain_digest(B3, domains::SETTLEMENT, &pay), outer)
    };

    let make_receipt = |repo: &str| -> (Digest, Vec<u8>) {
        let pay = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Text(repo.into()),
            CborValue::Uint(0),
            CborValue::Text("chk:a".into()),
        ]))
        .unwrap();
        let outer = cbor_encode(&CborValue::Array(vec![
            CborValue::Bytes(pay.clone()),
            fake_sig.clone(),
        ]))
        .unwrap();
        (domain_digest(B3, domains::RECEIPT, &pay), outer)
    };

    let build_and_check = |ulid_seq: u64, members: &[(Digest, MemberKind, &[u8])]| -> bool {
        let ulid = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, ulid_seq).unwrap();
        let (bytes, footer, pkey, widx) =
            build_raw_pack(&repo_a, PackKind::TreePack, B3, &ulid, members).unwrap();
        let dir =
            std::env::temp_dir().join(format!("wvn-iso-test-{}-{ulid_seq}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let ppath = dir.join("pack.bin");
        std::fs::write(&ppath, &bytes).unwrap();
        let meta = CatalogedPackMeta {
            physical_key: pkey.clone(),
            repo_id: repo_a.clone(),
            pack_digest: Digest::new(B3, footer.pack_blake3_32.to_vec()).unwrap(),
            widx_digest: widx,
            pack_kind: PackKind::TreePack,
            hash_alg: B3,
            pack_size_bytes: bytes.len() as u64,
            entry_count: footer.entry_count,
            index_offset: footer.index_offset,
            index_len: footer.index_len,
        };
        let mut cursor = Cursor::new(&bytes);
        let (f_chk, _, entries) = verify_pack_seek_streaming(&mut cursor).unwrap();
        let seek_ok = entries.iter().all(|e| {
            read_verified_member_seek_for_repo(
                &mut cursor,
                &f_chk,
                e,
                None,
                &BTreeMap::new(),
                Some("repo_a"),
            )
            .is_ok()
        });
        let store_ok = HistoricalPackStore::build_and_verify(
            &[meta],
            &BTreeMap::from([(pkey, ppath)]),
            &[],
            &BTreeMap::new(),
            BTreeMap::new(),
            BTreeMap::new(),
            None,
        )
        .is_ok();
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(seek_ok, store_ok);
        store_ok
    };

    // Valid pack where every record belongs to repo_a -> ACCEPTED.
    let (rh_ok_d, rh_ok_b) = make_rev_hdr("repo_a");
    let (st_ok_d, st_ok_b) = make_settlement("repo_a", Some("repo_a"));
    let (rc_ok_d, rc_ok_b) = make_receipt("repo_a");
    assert!(build_and_check(
        1,
        &[
            (rh_ok_d, MemberKind::RevisionHeader, &rh_ok_b),
            (st_ok_d, MemberKind::SignedJobSettlement, &st_ok_b),
            (rc_ok_d, MemberKind::SignedReceipt, &rc_ok_b),
        ]
    ));

    // Foreign RevisionHeader (`kind = 6`) -> REJECTED.
    let (rh_bad_d, rh_bad_b) = make_rev_hdr("repo_b");
    assert!(!build_and_check(
        2,
        &[(rh_bad_d, MemberKind::RevisionHeader, &rh_bad_b)]
    ));

    // Foreign SignedJobSettlement origin (`kind = 8`) -> REJECTED.
    let (st_bad1_d, st_bad1_b) = make_settlement("repo_b", None);
    assert!(!build_and_check(
        3,
        &[(st_bad1_d, MemberKind::SignedJobSettlement, &st_bad1_b)]
    ));

    // Matching origin but foreign queue_target (`kind = 8`) -> REJECTED.
    let (st_bad2_d, st_bad2_b) = make_settlement("repo_a", Some("repo_b"));
    assert!(!build_and_check(
        4,
        &[(st_bad2_d, MemberKind::SignedJobSettlement, &st_bad2_b)]
    ));

    // Foreign SignedReceipt (`kind = 9`) -> REJECTED.
    let (rc_bad_d, rc_bad_b) = make_receipt("repo_b");
    assert!(!build_and_check(
        5,
        &[(rc_bad_d, MemberKind::SignedReceipt, &rc_bad_b)]
    ));
}

// =============================================================================================
// P1 #6: Panic-safe malformed / truncated CBOR decoding across all entry tags
// =============================================================================================

#[test]
fn truncated_malformed_cbor_entries_never_panic_across_all_tags() {
    struct StubVerifier;
    impl PqcVerifier for StubVerifier {
        fn verify(
            &self,
            _vk: &VerifyingKey,
            _domain: &[u8],
            _msg: &[u8],
            _sig: &Signature,
        ) -> wvn_core::Result<()> {
            Ok(())
        }
    }

    let make_vk = |lbl: &[u8]| {
        let mut pk = vec![0u8; SigAlg::MlDsa87.pk_len()];
        pk[..32].copy_from_slice(&blake3_xof(lbl, 32));
        let vk = VerifyingKey::new(SigAlg::MlDsa87, pk).unwrap();
        let kid = vk.key_id(B3).unwrap();
        (kid, vk)
    };
    let (a_kid, a_vk) = make_vk(b"trunc_alice");
    let (i_kid, i_vk) = make_vk(b"trunc_iss");
    let (n_kid, n_vk) = make_vk(b"trunc_node");
    let dummy_sig = Signature::new(SigAlg::MlDsa87, vec![0u8; SigAlg::MlDsa87.sig_len()]).unwrap();

    let acme_seed: [u8; 32] = blake3_xof(b"trunc_seed_acme", 32).try_into().unwrap();
    let sign_on_disk =
        |ord: u64, prev: Option<&Digest>, clk: u64, entries: &[CborValue]| -> Vec<u8> {
            let seeds = BTreeMap::from([("acme".to_owned(), acme_seed)]);
            let leaves: Vec<Digest> = entries
                .iter()
                .enumerate()
                .map(|(i, e)| {
                    compute_disclosed_entry_commitments(B3, ord, i as u16, e, &seeds)
                        .unwrap()
                        .2
                })
                .collect();
            let hdr = FrameHeader {
                ordinal: n(ord),
                prev_frame_digest: prev.cloned(),
                writer_epoch: PositiveSqlInt::ONE,
                writer_node_id: SegmentId::parse("node_1").unwrap(),
                journal_clock_ms: n(clk),
                entry_count: entries.len() as u16,
                entries_root: compute_entries_root(B3, &leaves).unwrap(),
            };
            let hdr_cbor = hdr.encode_canonical().unwrap();
            cbor_encode(&CborValue::Array(vec![
                CborValue::Bytes(hdr_cbor),
                n_kid.to_cbor(),
                dummy_sig.to_cbor(),
                CborValue::Array(entries.to_vec()),
            ]))
            .unwrap()
        };

    // Bootstrap valid genesis at ordinal 0 and CreateRepository("acme") at ordinal 1 so every
    // subsequent truncated entry reaches classify_frame_clock, derive_entry_footprint, and Pass 2.
    let mut state = JournalReplayState::new(None);
    let f0 = sign_on_disk(
        0,
        None,
        1_000,
        &[CborValue::Array(vec![
            CborValue::Null,
            CborValue::Uint(0),
            CborValue::Array(vec![
                CborValue::Text("usr_alice".into()),
                CborValue::Uint(0),
                a_kid.to_cbor(),
                a_vk.to_cbor(),
                CborValue::Text("iss_1".into()),
                i_kid.to_cbor(),
                i_vk.to_cbor(),
                CborValue::Text("node_1".into()),
                n_kid.to_cbor(),
                n_vk.to_cbor(),
            ]),
        ])],
    );
    let g_dig = state.apply_on_disk_frame(&f0, &StubVerifier).unwrap();
    let create_acme_cmd = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Uint(1),
        CborValue::Text("usr_alice".into()),
        CborValue::Text("cr_acme".into()),
        CborValue::Uint(1_010),
        CborValue::Uint(61_010),
        CborValue::Array(vec![
            CborValue::Uint(2),
            CborValue::Array(vec![
                CborValue::Text("acme".into()),
                CborValue::Uint(1),
                CborValue::Bytes(acme_seed.to_vec()),
            ]),
        ]),
    ]))
    .unwrap();
    let f1 = sign_on_disk(
        1,
        Some(&g_dig),
        1_010,
        &[CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Uint(2),
            CborValue::Array(vec![CborValue::Array(vec![
                CborValue::Bytes(create_acme_cmd),
                a_kid.to_cbor(),
                dummy_sig.to_cbor(),
            ])]),
        ])],
    );
    let f1_dig = state.apply_on_disk_frame(&f1, &StubVerifier).unwrap();

    // 1. Truncated CreateRepository command in `scan_bundle_frame_repo_seeds` must return Err, not panic.
    let trunc_cmd = cbor_encode(&CborValue::Array(vec![CborValue::Uint(1)])).unwrap();
    let valid_header = wvn_core::cbor_decode(&f1).unwrap().as_array().unwrap()[0].clone();
    let bad_bundle_frame = cbor_encode(&CborValue::Array(vec![
        valid_header,
        n_kid.to_cbor(),
        dummy_sig.to_cbor(),
        CborValue::Array(vec![CborValue::Array(vec![
            CborValue::Uint(0),
            CborValue::Array(vec![
                CborValue::Text("acme".into()),
                CborValue::Uint(2),
                CborValue::Array(vec![CborValue::Array(vec![
                    CborValue::Bytes(trunc_cmd.clone()),
                    a_kid.to_cbor(),
                    dummy_sig.to_cbor(),
                ])]),
            ]),
        ])]),
    ]))
    .unwrap();
    let mut scan_seeds = BTreeMap::new();
    let err = scan_bundle_frame_repo_seeds(&bad_bundle_frame, &mut scan_seeds).unwrap_err();
    assert!(
        err.to_string()
            .contains("CreateRepository RootOperatorCommand"),
        "{err}"
    );

    // 2. Adversarial truncated/empty bodies across EVERY tag 2..=21 in `apply_on_disk_frame`!
    let mut bad_entries: Vec<CborValue> = Vec::new();
    for tag in 2u64..=21 {
        let scope = if tag >= 10 && tag != 21 {
            CborValue::Text("acme".into())
        } else {
            CborValue::Null
        };
        // Completely empty body
        bad_entries.push(CborValue::Array(vec![
            scope.clone(),
            CborValue::Uint(tag),
            CborValue::Array(vec![]),
        ]));
    }
    // Specific nested truncation hazards:
    // - tag 10 / 16 / 17 with right outer length but empty CallerAuth `[]` (classify_frame_clock)
    bad_entries.push(CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(10),
        CborValue::Array(vec![CborValue::Array(vec![]); 13]),
    ]));
    bad_entries.push(CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(16),
        CborValue::Array(vec![CborValue::Array(vec![]); 6]),
    ]));
    bad_entries.push(CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(17),
        CborValue::Array(vec![CborValue::Array(vec![]); 7]),
    ]));
    // - tag 21 with non-null auth whose token_chain is EMPTY `[]` (former `len() - 1` underflow!)
    bad_entries.push(CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(21),
        CborValue::Array(vec![
            CborValue::Text("mod.x".into()),
            CborValue::Uint(1),
            CborValue::Text("k".into()),
            CborValue::Bytes(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Text("idem".into()),
            CborValue::Array(vec![CborValue::Array(vec![])]),
        ]),
    ]));
    // - tags 2, 4, 7 with valid 3-element SignedRootOperatorCommand wrapping truncated inner CBOR
    for tag in [2u64, 4, 7] {
        bad_entries.push(CborValue::Array(vec![
            CborValue::Null,
            CborValue::Uint(tag),
            CborValue::Array(vec![CborValue::Array(vec![
                CborValue::Bytes(trunc_cmd.clone()),
                a_kid.to_cbor(),
                dummy_sig.to_cbor(),
            ])]),
        ]));
    }

    for entry in bad_entries {
        let mut s = state.clone();
        let raw = sign_on_disk(2, Some(&f1_dig), 1_020, &[entry]);
        assert!(
            s.apply_on_disk_frame(&raw, &StubVerifier).is_err(),
            "malformed/truncated entry unexpectedly succeeded"
        );
    }
}

// =============================================================================================
// Perf verification: streaming DigestHasher, FastCdcSplitter, and O(N) pack_scope_manifest_digest
// =============================================================================================

#[test]
fn streaming_hasher_fastcdc_splitter_and_linear_scope_manifest_match_reference() {
    // 1. Streaming DigestHasher matches one-shot digest_bytes across BLAKE3 / SHA-384 / SHA-512.
    let buf = blake3_xof(b"wvn-streaming-digest-test", 20_000);
    let splits = [0usize, 1, 7, 63, 64, 65, 127, 128, 129, 513, 4097, 99999];
    for alg in [HashAlg::Blake3_256, HashAlg::Sha384, HashAlg::Sha512] {
        let one_shot = digest_bytes(alg, &buf);
        let mut h = DigestHasher::new(alg);
        let mut off = 0usize;
        for &sz in splits.iter().cycle() {
            if off >= buf.len() {
                break;
            }
            let take = sz.min(buf.len() - off);
            h.update(&buf[off..off + take]);
            off += take;
        }
        assert_eq!(h.finalize(), one_shot, "streaming mismatch for {alg:?}");
    }

    // 2. Streaming FastCdcSplitter matches one-shot fastcdc_cut over a 3.5 MiB buffer.
    let big = blake3_xof(b"wvn-streaming-fastcdc-3.5mib", 3_500_000);
    let expected_lens: Vec<usize> = fastcdc_cut(&big).into_iter().map(|(a, b)| b - a).collect();
    assert!(expected_lens.len() >= 2, "expected multiple FastCDC chunks");
    for step_pattern in [
        &[13usize, 1024, 65_536, 300_000][..],
        &[500_000, 7, 1_500_000][..],
    ] {
        let mut sp = FastCdcSplitter::new();
        let mut got_lens = Vec::new();
        let mut pos = 0usize;
        for &step in step_pattern.iter().cycle() {
            if pos >= big.len() {
                break;
            }
            let take = step.min(big.len() - pos);
            sp.feed(&big[pos..pos + take], &mut got_lens);
            pos += take;
        }
        sp.finish(&mut got_lens);
        assert_eq!(got_lens, expected_lens);
    }

    // 3. Linear O(N) pack_scope_manifest_digest crosses 24- and 256-item CBOR header boundaries
    //    and matches direct single-page encoding bit-for-bit.
    let mut entries = Vec::with_capacity(1_500);
    let mut map_pairs = Vec::with_capacity(1_500);
    for i in 0..1_500usize {
        let k = format!("src/mod_{i:04}/file.rs");
        let v = CborValue::Uint(i as u64);
        map_pairs.push((CborValue::Text(k.clone()), v.clone()));
        entries.push((k, v));
    }
    let mut dirs = Vec::with_capacity(300);
    let mut dir_vals = Vec::with_capacity(300);
    for i in 0..300usize {
        let dp = Some(format!("src/mod_{i:04}"));
        let dm = vec!["file.rs".to_owned()];
        dir_vals.push(CborValue::Array(vec![
            CborValue::Text(format!("src/mod_{i:04}")),
            CborValue::Array(vec![CborValue::Text("file.rs".into())]),
        ]));
        dirs.push((dp, dm));
    }
    let got_scope = pack_scope_manifest_digest(&entries, &dirs, B3).unwrap();
    let page_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Uint(0),
        CborValue::Map(map_pairs),
        CborValue::Array(dir_vals),
    ]))
    .unwrap();
    let page_dig = domain_digest(B3, domains::SCOPE_PAGE, &page_cbor);
    let sman_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Bool(false),
        CborValue::Array(vec![page_dig.to_cbor()]),
        CborValue::Uint(1_500),
        CborValue::Uint(300),
    ]))
    .unwrap();
    let want_scope = domain_digest(B3, domains::SCOPE, &sman_cbor);
    assert_eq!(got_scope, want_scope);
}
