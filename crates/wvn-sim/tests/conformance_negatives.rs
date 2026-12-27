//! Comprehensive Ring 0 conformance and adversarial negative-history test suite covering:
//! - Complete delegated `CapabilityVerb` permission matrix across tags `10, 11, 12, 15, 16, 17, 18, 19, 21`
//! - Wire bounds & lifecycle interop (`CreateWip`, `PublishRevision` 0/65/257 packs [`N39`],
//!   `RecordSettlement` 257 packs, `primary_branch` default, `UndoLog` mid-frame transactional rollback)
//! - Pass 2 `PS-CORE-05` closure & historical cut isolation (`N26` future pack leak, missing closure)
//! - Approval lineage, self-approval, and withdrawal (`N4`, `N37`)
//! - Real branch policy evaluation (`auto_enqueue`, `auto_land`, `auto_base_chain_landed`)
//! - Settlement/dispatch correspondence (`N27`), shared 11-condition `CheckSatisfied`, and eviction veto
//! - 3-shape `RetractRecord` & `apply_retract_branch_sets` (`N58`)
//! - `RedactContent` `RetiredWidx` persistence & landed `.wvn/policy.cbor` protection (`N15`)
//! - `PS-MUT-00` intra-frame footprint non-interference (`N32`)

use std::collections::{BTreeMap, BTreeSet};
use std::io::Cursor;

use wvn_cas::{
    CatalogedPackMeta, MemberKind, PackKind, build_raw_pack, partition_bundle_meta_pages,
};
use wvn_core::{
    BoundedSqlInt, CapabilityVerb, CborValue, CoreError, Digest, FixedUlid, HashAlg,
    PositiveSqlInt, PqcVerifier, Result, RoleId, SegmentId, SigAlg, Signature, VerifyingKey,
    blake3_xof, cbor_encode, digest_bytes, domain_digest, domains,
};
use wvn_kernel::{
    FrameHeader, JournalReplayState, MemberStore, OperationKind, PackCut, PackMemberSet,
    compute_disclosed_entry_commitments, compute_entries_root, compute_logged_request_hash,
    compute_tok_repo_grant_commit, operation_permission,
};
use wvn_verify::verify_portable_bundle_reader;

const B3: HashAlg = HashAlg::Blake3_256;

// ============================================================================
// Deterministic wire-exact PQC stub (instantaneous, zero subprocess overhead)
// ============================================================================

#[derive(Clone)]
struct MockKeypair {
    secret: [u8; 32],
    vk: VerifyingKey,
    kid: Digest,
}

impl MockKeypair {
    fn from_label(label: &[u8]) -> Self {
        let secret: [u8; 32] = blake3_xof(label, 32).try_into().unwrap();
        let mut vk_bytes = vec![0u8; SigAlg::MlDsa87.pk_len()];
        vk_bytes[..32].copy_from_slice(&secret);
        let vk = VerifyingKey::new(SigAlg::MlDsa87, vk_bytes).unwrap();
        let kid = vk.key_id(B3).unwrap();
        Self { secret, vk, kid }
    }

    fn sign(&self, domain: &[u8], msg: &[u8]) -> Signature {
        let mut mac_in = Vec::with_capacity(32 + domain.len() + msg.len());
        mac_in.extend_from_slice(&self.secret);
        mac_in.extend_from_slice(domain);
        mac_in.extend_from_slice(msg);
        let tag = blake3_xof(&mac_in, 32);
        let mut sig_bytes = vec![0u8; SigAlg::MlDsa87.sig_len()];
        sig_bytes[..32].copy_from_slice(&tag);
        Signature::new(SigAlg::MlDsa87, sig_bytes).unwrap()
    }
}

struct MockPqcVerifier;

impl PqcVerifier for MockPqcVerifier {
    fn verify(&self, vk: &VerifyingKey, domain: &[u8], msg: &[u8], sig: &Signature) -> Result<()> {
        if vk.alg() != sig.alg() {
            return Err(CoreError::InvalidSignature("alg mismatch".into()));
        }
        let mut mac_in = Vec::with_capacity(32 + domain.len() + msg.len());
        mac_in.extend_from_slice(&vk.pk_bytes()[..32]);
        mac_in.extend_from_slice(domain);
        mac_in.extend_from_slice(msg);
        let expected = blake3_xof(&mac_in, 32);
        if sig.sig_bytes()[..32] == expected[..] {
            Ok(())
        } else {
            Err(CoreError::InvalidSignature("mock PQC sig mismatch".into()))
        }
    }
}

// ============================================================================
// In-memory historical MemberStore backed by real WVNPACK1 packs
// ============================================================================

type PackBytesMap = BTreeMap<(Vec<u8>, MemberKind), Vec<u8>>;

#[derive(Default)]
struct InMemoryMemberStore {
    /// `physical_key -> (repo_id, member_map)`
    packs: BTreeMap<String, (String, PackBytesMap)>,
    /// `physical_key -> (repo_id, retire_ordinal, member_set)`
    retired: BTreeMap<String, (String, u64, PackMemberSet)>,
    redacted_at: BTreeMap<(String, Vec<u8>), u64>,
}

impl InMemoryMemberStore {
    fn add_pack(
        &mut self,
        repo: &SegmentId,
        kind: PackKind,
        ulid_seq: u64,
        members: &[(Digest, MemberKind, &[u8])],
    ) -> CatalogedPackMeta {
        self.add_pack_with_raw(repo, kind, ulid_seq, members).0
    }

    fn add_pack_with_raw(
        &mut self,
        repo: &SegmentId,
        kind: PackKind,
        ulid_seq: u64,
        members: &[(Digest, MemberKind, &[u8])],
    ) -> (CatalogedPackMeta, Vec<u8>, Vec<u8>) {
        let ulid = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, ulid_seq).unwrap();
        let (bytes, footer, pkey, widx) = build_raw_pack(repo, kind, B3, &ulid, members).unwrap();
        let widx_bytes = bytes[footer.index_offset as usize
            ..footer.index_offset as usize + footer.index_len as usize]
            .to_vec();
        let mut mmap = BTreeMap::new();
        for (d, k, b) in members {
            mmap.insert((d.bytes().to_vec(), *k), b.to_vec());
        }
        self.packs
            .insert(pkey.clone(), (repo.as_str().to_owned(), mmap));
        let meta = CatalogedPackMeta {
            physical_key: pkey,
            repo_id: repo.clone(),
            pack_digest: Digest::new(B3, footer.pack_blake3_32.to_vec()).unwrap(),
            widx_digest: widx,
            pack_kind: kind,
            hash_alg: B3,
            pack_size_bytes: bytes.len() as u64,
            entry_count: footer.entry_count,
            index_offset: footer.index_offset,
            index_len: footer.index_len,
        };
        (meta, bytes, widx_bytes)
    }
}

impl MemberStore for InMemoryMemberStore {
    fn resolve_member(
        &self,
        repo_id: &str,
        member_id: &[u8],
        kind: MemberKind,
        ordinal: u64,
        visible_packs: &PackCut<'_>,
        allow_future_redaction: bool,
        allow_already_redacted: bool,
    ) -> Result<Option<Vec<u8>>> {
        let mut in_cut = false;
        let key = (member_id.to_vec(), kind);
        for (pk, (r, mmap)) in &self.packs {
            if r == repo_id && visible_packs.contains(pk) {
                if let Some(bytes) = mmap.get(&key) {
                    return Ok(Some(bytes.clone()));
                }
            }
        }
        for (pk, (r, r_ord, mset)) in &self.retired {
            if r == repo_id && visible_packs.contains(pk) && *r_ord > ordinal && mset.contains(&key)
            {
                in_cut = true;
            }
        }
        if !in_cut {
            return Err(CoreError::InvalidPack(format!(
                "missing .widx closure for {kind:?} at ordinal {ordinal}"
            )));
        }
        for (r, mmap) in self.packs.values() {
            if r == repo_id {
                if let Some(bytes) = mmap.get(&key) {
                    return Ok(Some(bytes.clone()));
                }
            }
        }
        if let Some(&r_ord) = self
            .redacted_at
            .get(&(repo_id.to_owned(), member_id.to_vec()))
        {
            if (r_ord > ordinal || allow_already_redacted) && allow_future_redaction {
                return Ok(None);
            }
        }
        Err(CoreError::InvalidPack(
            "member lost across retirement".into(),
        ))
    }

    fn member_in_cut(
        &self,
        repo_id: &str,
        member_id: &[u8],
        kind: MemberKind,
        ordinal: u64,
        visible_packs: &PackCut<'_>,
    ) -> bool {
        let key = (member_id.to_vec(), kind);
        for (pk, (r, mmap)) in &self.packs {
            if r == repo_id && visible_packs.contains(pk) && mmap.contains_key(&key) {
                return true;
            }
        }
        for (pk, (r, r_ord, mset)) in &self.retired {
            if r == repo_id && visible_packs.contains(pk) && *r_ord > ordinal && mset.contains(&key)
            {
                return true;
            }
        }
        false
    }

    fn redacted_at_ordinal(&self, repo_id: &str, member_id: &[u8]) -> Option<u64> {
        self.redacted_at
            .get(&(repo_id.to_owned(), member_id.to_vec()))
            .copied()
    }

    fn pack_member_set(&self, repo_id: &str, physical_key: &str) -> Result<Option<PackMemberSet>> {
        if let Some((r, mmap)) = self.packs.get(physical_key) {
            if r == repo_id {
                return Ok(Some(mmap.keys().cloned().collect()));
            }
        }
        if let Some((r, _, mset)) = self.retired.get(physical_key) {
            if r == repo_id {
                return Ok(Some(mset.clone()));
            }
        }
        Ok(None)
    }

    fn verify_registered_pack(
        &self,
        repo_id: &str,
        meta: &CatalogedPackMeta,
        ordinal: u64,
        _visible: &PackCut<'_>,
    ) -> Result<PackMemberSet> {
        if let Some((r, mmap)) = self.packs.get(&meta.physical_key) {
            if r == repo_id && mmap.len() == meta.entry_count as usize {
                return Ok(mmap.keys().cloned().collect());
            }
            return Err(CoreError::InvalidPack(
                "registered active pack repo or entry_count mismatch".into(),
            ));
        }
        if let Some((r, r_ord, mset)) = self.retired.get(&meta.physical_key) {
            if r == repo_id && *r_ord > ordinal && mset.len() == meta.entry_count as usize {
                return Ok(mset.clone());
            }
            return Err(CoreError::InvalidPack(
                "registered retired pack mismatch or already retired".into(),
            ));
        }
        Err(CoreError::InvalidPack(format!(
            "missing physical pack {:?}",
            meta.physical_key
        )))
    }
}

// ============================================================================
// Reusable Ring 0 test harness
// ============================================================================

struct Harness {
    alice: MockKeypair,
    bob: MockKeypair,
    carol: MockKeypair,
    issuer: MockKeypair,
    node: MockKeypair,
    runner: MockKeypair,
    seed_acme: [u8; 32],
    seeds: BTreeMap<String, [u8; 32]>,
    state: JournalReplayState,
    store: InMemoryMemberStore,
    clock_ms: u64,
    next_ulid_seq: u64,
    next_idem: u64,
}

impl Harness {
    fn new() -> Self {
        let alice = MockKeypair::from_label(b"h_alice");
        let bob = MockKeypair::from_label(b"h_bob");
        let carol = MockKeypair::from_label(b"h_carol");
        let issuer = MockKeypair::from_label(b"h_issuer");
        let node = MockKeypair::from_label(b"h_node");
        let runner = MockKeypair::from_label(b"h_runner");
        let seed_acme: [u8; 32] = blake3_xof(b"h_seed_acme", 32).try_into().unwrap();
        let seeds = BTreeMap::from([("acme".to_owned(), seed_acme)]);

        let mut h = Self {
            alice,
            bob,
            carol,
            issuer,
            node,
            runner,
            seed_acme,
            seeds,
            state: JournalReplayState::new(None),
            store: InMemoryMemberStore::default(),
            clock_ms: 1_000,
            next_ulid_seq: 1,
            next_idem: 1,
        };

        // Frame 0: GenesisBootstrap
        let f0 = vec![CborValue::Array(vec![
            CborValue::Null,
            CborValue::Uint(0),
            CborValue::Array(vec![
                CborValue::Text("usr_alice".into()),
                CborValue::Uint(0),
                h.alice.kid.to_cbor(),
                h.alice.vk.to_cbor(),
                CborValue::Text("iss_main".into()),
                h.issuer.kid.to_cbor(),
                h.issuer.vk.to_cbor(),
                CborValue::Text("node_primary".into()),
                h.node.kid.to_cbor(),
                h.node.vk.to_cbor(),
            ]),
        ])];
        h.commit_frame(f0).unwrap();

        // Frame 1: CreateRepository(acme), EnrollPrincipal(bob, carol, agt_bot), EnrollRunner(run_1)
        let alice = h.alice.clone();
        let bob_kid = h.bob.kid.to_cbor();
        let bob_vk = h.bob.vk.to_cbor();
        let carol_kid = h.carol.kid.to_cbor();
        let carol_vk = h.carol.vk.to_cbor();
        let run_kid = h.runner.kid.to_cbor();
        let run_vk = h.runner.vk.to_cbor();
        let seed_vec = h.seed_acme.to_vec();
        let f1 = vec![
            CborValue::Array(vec![
                CborValue::Text("acme".into()),
                CborValue::Uint(2),
                CborValue::Array(vec![h.admin_cmd(
                    &alice,
                    "usr_alice",
                    2,
                    CborValue::Array(vec![
                        CborValue::Text("acme".into()),
                        CborValue::Uint(1),
                        CborValue::Bytes(seed_vec),
                    ]),
                )]),
            ]),
            CborValue::Array(vec![
                CborValue::Null,
                CborValue::Uint(3),
                CborValue::Array(vec![h.admin_cmd(
                    &alice,
                    "usr_alice",
                    3,
                    CborValue::Array(vec![
                        CborValue::Text("usr_bob".into()),
                        CborValue::Uint(0),
                        CborValue::Text("usr_bob".into()),
                        CborValue::Array(vec![bob_kid, bob_vk]),
                    ]),
                )]),
            ]),
            CborValue::Array(vec![
                CborValue::Null,
                CborValue::Uint(3),
                CborValue::Array(vec![h.admin_cmd(
                    &alice,
                    "usr_alice",
                    3,
                    CborValue::Array(vec![
                        CborValue::Text("usr_carol".into()),
                        CborValue::Uint(0),
                        CborValue::Text("usr_carol".into()),
                        CborValue::Array(vec![carol_kid, carol_vk]),
                    ]),
                )]),
            ]),
            CborValue::Array(vec![
                CborValue::Null,
                CborValue::Uint(6),
                CborValue::Array(vec![h.admin_cmd(
                    &alice,
                    "usr_alice",
                    6,
                    CborValue::Array(vec![
                        CborValue::Text("run_1".into()),
                        run_kid,
                        run_vk,
                        CborValue::Text("linux-x86_64".into()),
                        CborValue::Uint(1),
                    ]),
                )]),
            ]),
        ];
        h.commit_frame(f1).unwrap();

        // Frame 2: Grant roles to bob (Lead) & carol (Lead) + authorize run_1 on acme + enroll agt_bot under bob
        let f2 = vec![
            CborValue::Array(vec![
                CborValue::Text("acme".into()),
                CborValue::Uint(7),
                CborValue::Array(vec![h.admin_cmd(
                    &alice,
                    "usr_alice",
                    7,
                    CborValue::Array(vec![
                        CborValue::Uint(0),
                        CborValue::Array(vec![
                            CborValue::Bool(true),
                            CborValue::Text("acme".into()),
                            CborValue::Text("usr_bob".into()),
                            CborValue::Uint(RoleId::Lead as u8 as u64),
                        ]),
                    ]),
                )]),
            ]),
            CborValue::Array(vec![
                CborValue::Text("acme".into()),
                CborValue::Uint(7),
                CborValue::Array(vec![h.admin_cmd(
                    &alice,
                    "usr_alice",
                    7,
                    CborValue::Array(vec![
                        CborValue::Uint(0),
                        CborValue::Array(vec![
                            CborValue::Bool(true),
                            CborValue::Text("acme".into()),
                            CborValue::Text("usr_carol".into()),
                            CborValue::Uint(RoleId::Lead as u8 as u64),
                        ]),
                    ]),
                )]),
            ]),
            CborValue::Array(vec![
                CborValue::Text("acme".into()),
                CborValue::Uint(7),
                CborValue::Array(vec![h.admin_cmd(
                    &alice,
                    "usr_alice",
                    7,
                    CborValue::Array(vec![
                        CborValue::Uint(1),
                        CborValue::Array(vec![
                            CborValue::Bool(true),
                            CborValue::Text("acme".into()),
                            CborValue::Text("run_1".into()),
                        ]),
                    ]),
                )]),
            ]),
            CborValue::Array(vec![
                CborValue::Null,
                CborValue::Uint(3),
                CborValue::Array(vec![h.admin_cmd(
                    &alice,
                    "usr_alice",
                    3,
                    CborValue::Array(vec![
                        CborValue::Text("agt_bot".into()),
                        CborValue::Uint(2),
                        CborValue::Text("usr_bob".into()),
                        CborValue::Null,
                    ]),
                )]),
            ]),
        ];
        h.commit_frame(f2).unwrap();
        h
    }

    fn next_id(&mut self, prefix: &str) -> String {
        let id = self.next_idem;
        self.next_idem += 1;
        format!("{prefix}_{id}")
    }

    fn alloc_ulid(&mut self) -> u64 {
        let s = self.next_ulid_seq;
        self.next_ulid_seq += 1;
        s
    }

    fn admin_cmd(
        &mut self,
        kp: &MockKeypair,
        sponsor: &str,
        ctag: u64,
        cbody: CborValue,
    ) -> CborValue {
        let idem = self.next_id("adm");
        let cmd_cbor = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Uint(self.state.cur_epoch),
            CborValue::Text(sponsor.into()),
            CborValue::Text(idem),
            CborValue::Uint(self.clock_ms),
            CborValue::Uint(self.clock_ms + 60_000),
            CborValue::Array(vec![CborValue::Uint(ctag), cbody]),
        ]))
        .unwrap();
        let sig = kp.sign(domains::OP_SIGN, &cmd_cbor);
        CborValue::Array(vec![
            CborValue::Bytes(cmd_cbor),
            kp.kid.to_cbor(),
            sig.to_cbor(),
        ])
    }

    #[allow(clippy::too_many_arguments)]
    fn sign_direct_cauth(
        &self,
        kp: &MockKeypair,
        repo: &str,
        tag: u64,
        actor: &str,
        sponsor: &str,
        idem: &str,
        rhash: &Digest,
    ) -> CborValue {
        let pre = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Text(repo.into()),
            CborValue::Uint(tag),
            CborValue::Text(actor.into()),
            CborValue::Text(sponsor.into()),
            CborValue::Text(idem.into()),
            rhash.to_cbor(),
        ]))
        .unwrap();
        CborValue::Array(vec![
            CborValue::Uint(0),
            CborValue::Array(vec![
                kp.kid.to_cbor(),
                kp.sign(domains::CALLER_AUTH, &pre).to_cbor(),
            ]),
        ])
    }

    #[allow(clippy::too_many_arguments)]
    fn sign_delegated_cauth(
        &self,
        holder: &MockKeypair,
        tid_byte: u8,
        repo: &str,
        tag: u64,
        actor: &str,
        sponsor: &str,
        thread: &str,
        verbs_mask: u64,
        idem: &str,
        rhash: &Digest,
        not_before: u64,
        expires: u64,
    ) -> CborValue {
        let tid = [tid_byte; 16];
        let commit =
            compute_tok_repo_grant_commit(B3, &self.seed_acme, &tid, repo, &[None], &[]).unwrap();
        let claims_cbor = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Bytes(tid.to_vec()),
            CborValue::Array(vec![]),
            self.issuer.kid.to_cbor(),
            CborValue::Array(vec![holder.kid.to_cbor(), holder.vk.to_cbor()]),
            CborValue::Text(actor.into()),
            CborValue::Uint(0),
            CborValue::Text(sponsor.into()),
            CborValue::Null,
            CborValue::Text(thread.into()),
            CborValue::Array(vec![commit.to_cbor()]),
            CborValue::Uint(verbs_mask),
            CborValue::Uint(not_before),
            CborValue::Uint(expires),
        ]))
        .unwrap();
        let tok_sig = self.issuer.sign(domains::CAP_TOKEN, &claims_cbor);
        let signed_tok = CborValue::Array(vec![CborValue::Bytes(claims_cbor), tok_sig.to_cbor()]);
        let opened_rules = CborValue::Array(vec![CborValue::Array(vec![
            CborValue::Array(vec![CborValue::Null]),
            CborValue::Array(vec![]),
        ])]);
        let pre = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Text(repo.into()),
            CborValue::Uint(tag),
            CborValue::Text(actor.into()),
            CborValue::Text(sponsor.into()),
            CborValue::Text(idem.into()),
            rhash.to_cbor(),
        ]))
        .unwrap();
        let holder_sig = holder.sign(domains::CALLER_AUTH, &pre);
        CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Array(vec![
                CborValue::Array(vec![signed_tok]),
                opened_rules,
                holder_sig.to_cbor(),
            ]),
        ])
    }

    #[allow(clippy::too_many_arguments)]
    fn sign_approval(
        &self,
        approver_kp: &MockKeypair,
        approver_id: &str,
        chg: &str,
        branch: &str,
        rev_id: &Digest,
        tree_id: &Digest,
        base_tree: Option<&Digest>,
        at_ms: u64,
    ) -> CborValue {
        let app_cbor = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Text("acme".into()),
            CborValue::Text(chg.into()),
            CborValue::Text(branch.into()),
            rev_id.to_cbor(),
            tree_id.to_cbor(),
            base_tree.map_or(CborValue::Null, Digest::to_cbor),
            CborValue::Text(approver_id.into()),
            CborValue::Text(approver_id.into()),
            CborValue::Uint(0),
            CborValue::Text(format!("thr_app_{approver_id}")),
            CborValue::Uint(at_ms),
        ]))
        .unwrap();
        let sig = approver_kp.sign(domains::APPROVAL, &app_cbor);
        CborValue::Array(vec![
            CborValue::Bytes(app_cbor),
            CborValue::Array(vec![CborValue::Uint(0), approver_kp.kid.to_cbor()]),
            sig.to_cbor(),
        ])
    }

    fn build_frame(&self, ord: u64, clock_ms: u64, entries: &[CborValue]) -> Vec<u8> {
        let mut leaves = Vec::with_capacity(entries.len());
        for (i, e) in entries.iter().enumerate() {
            let (_, _, leaf) =
                compute_disclosed_entry_commitments(B3, ord, i as u16, e, &self.seeds).unwrap();
            leaves.push(leaf);
        }
        let hdr = FrameHeader {
            ordinal: BoundedSqlInt::new(ord).unwrap(),
            prev_frame_digest: self.state.tip_frame_digest().cloned(),
            writer_epoch: PositiveSqlInt::new(self.state.cur_epoch).unwrap(),
            writer_node_id: SegmentId::parse("node_primary").unwrap(),
            journal_clock_ms: BoundedSqlInt::new(clock_ms).unwrap(),
            entry_count: entries.len() as u16,
            entries_root: compute_entries_root(B3, &leaves).unwrap(),
        };
        let hdr_cbor = hdr.encode_canonical().unwrap();
        let sig = self.node.sign(domains::JFRAME_SIG, &hdr_cbor);
        cbor_encode(&CborValue::Array(vec![
            CborValue::Bytes(hdr_cbor),
            self.node.kid.to_cbor(),
            sig.to_cbor(),
            CborValue::Array(entries.to_vec()),
        ]))
        .unwrap()
    }

    fn commit_frame(&mut self, entries: Vec<CborValue>) -> Result<Digest> {
        let ord = self.state.journal_len();
        let next_clk = if ord == 0 {
            self.clock_ms
        } else {
            self.clock_ms + 10
        };
        let raw = self.build_frame(ord, next_clk, &entries);
        let res =
            self.state
                .apply_on_disk_frame_with_store(&raw, &MockPqcVerifier, Some(&self.store));
        if res.is_ok() {
            self.clock_ms = next_clk;
        }
        res
    }

    /// Exercise the same signed entries as raw frames and all-disclosed
    /// projections. All entries in these cases belong to one repository.
    fn assert_rejected_views(&mut self, repo: &str, entries: &[CborValue], reason: &str) {
        use CborValue::{Array, Uint};
        let before = self.state.clone();
        let raw = self.build_frame(self.state.journal_len(), self.clock_ms + 10, entries);
        let err = self
            .state
            .apply_on_disk_frame_with_store(&raw, &MockPqcVerifier, Some(&self.store))
            .unwrap_err();
        assert!(err.to_string().contains(reason), "{err}");
        assert_eq!(self.state, before);
        let mut frame = wvn_core::cbor_decode(&raw)
            .unwrap()
            .as_array()
            .unwrap()
            .to_vec();
        frame[3] = Array(
            entries
                .iter()
                .map(|e| Array(vec![Uint(0), e.clone()]))
                .collect(),
        );
        let projected = cbor_encode(&Array(frame)).unwrap();
        for filter in [None, Some(repo)] {
            let err = self
                .state
                .apply_bundle_frame_with_seeds_and_store(
                    &projected,
                    filter,
                    Some(&self.seeds),
                    &MockPqcVerifier,
                    Some(&self.store),
                )
                .unwrap_err();
            assert!(err.to_string().contains(reason), "{filter:?}: {err}");
            assert_eq!(self.state, before);
        }
    }

    /// Build a closed revision with arbitrary flat text files (supporting `.wvn/policy.cbor` + `.wvn/policy.toml` too!).
    #[allow(clippy::too_many_arguments)]
    fn build_revision(
        &mut self,
        chg: &str,
        base_rev: Option<&Digest>,
        parents: &[Digest],
        files: &BTreeMap<String, Vec<u8>>,
        deletes: &[&str],
        origin: u8,
        actor: &str,
        sponsor: &str,
        thread: &str,
        created_at_ms: u64,
        extra_tree_members: &[(Digest, MemberKind, &[u8])],
    ) -> (Digest, Digest, Digest, Vec<CatalogedPackMeta>) {
        let acme = SegmentId::parse("acme").unwrap();

        // Build DataPack with all file blobs + IntentProse.
        let mut data_owned: Vec<(Digest, MemberKind, Vec<u8>)> = Vec::new();
        let mut seen_data: BTreeSet<(Vec<u8>, MemberKind)> = BTreeSet::new();
        let mut fc_map: Vec<(CborValue, CborValue)> = Vec::new();

        // Determine the full resulting flat tree = base_files + updates - deletes.
        let mut full_files: BTreeMap<String, Vec<u8>> = BTreeMap::new();
        if let Some(br) = base_rev {
            let brec = &self.state.revisions[&("acme".to_owned(), br.clone())];
            let cut = PackCut::from_active_map(self.state.active_packs.get("acme"));
            for (p, ent) in &brec.flat_files {
                if let wvn_kernel::content::FlatEntry::File(fi) = ent {
                    if let Ok(Some(b)) = self.store.resolve_member(
                        "acme",
                        fi.blob_id.bytes(),
                        MemberKind::WholeBlob,
                        self.state.journal_len(),
                        &cut,
                        true,
                        true,
                    ) {
                        full_files.insert(p.clone(), b);
                    }
                }
            }
        }
        for &d in deletes {
            full_files.remove(d);
            fc_map.push((
                CborValue::Text(d.to_owned()),
                CborValue::Array(vec![CborValue::Uint(4), CborValue::Array(vec![])]),
            ));
        }
        for (p, body) in files {
            full_files.insert(p.clone(), body.clone());
            let bid = digest_bytes(B3, body);
            if seen_data.insert((bid.bytes().to_vec(), MemberKind::WholeBlob)) {
                data_owned.push((bid.clone(), MemberKind::WholeBlob, body.clone()));
            }
            fc_map.push((
                CborValue::Text(p.clone()),
                CborValue::Array(vec![
                    CborValue::Uint(0),
                    CborValue::Array(vec![
                        bid.to_cbor(),
                        bid.to_cbor(),
                        CborValue::Bool(false),
                        CborValue::Bool(false),
                        CborValue::Uint(body.len() as u64),
                        CborValue::Null,
                        CborValue::Null,
                    ]),
                ]),
            ));
        }

        let prose_cbor = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Bytes(vec![(self.next_ulid_seq as u8).wrapping_add(1); 32]),
            CborValue::Text(format!("Intent for {chg}")),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
        ]))
        .unwrap();
        let prose_id = digest_bytes(B3, &prose_cbor);
        if seen_data.insert((prose_id.bytes().to_vec(), MemberKind::WholeBlob)) {
            data_owned.push((prose_id.clone(), MemberKind::WholeBlob, prose_cbor));
        }

        let dp_seq = self.alloc_ulid();
        let data_refs: Vec<(Digest, MemberKind, &[u8])> = data_owned
            .iter()
            .map(|(d, k, b)| (d.clone(), *k, b.as_slice()))
            .collect();
        let dp_meta = self
            .store
            .add_pack(&acme, PackKind::DataPack, dp_seq, &data_refs);

        // Build recursive Merkle Tree (supporting 1-level subdirs like `.wvn/...`).
        let mut tree_owned: Vec<(Digest, MemberKind, Vec<u8>)> = Vec::new();
        let mut seen_tree: BTreeSet<(Vec<u8>, MemberKind)> = BTreeSet::new();
        let mut subdirs: BTreeMap<String, Vec<(String, Vec<u8>)>> = BTreeMap::new();
        let mut root_entries: Vec<(String, CborValue)> = Vec::new();

        for (p, body) in &full_files {
            if let Some((dir, name)) = p.split_once('/') {
                subdirs
                    .entry(dir.to_owned())
                    .or_default()
                    .push((name.to_owned(), body.clone()));
            } else {
                let bid = digest_bytes(B3, body);
                root_entries.push((
                    p.clone(),
                    CborValue::Array(vec![
                        CborValue::Uint(0),
                        CborValue::Array(vec![
                            bid.to_cbor(),
                            bid.to_cbor(),
                            CborValue::Bool(false),
                            CborValue::Bool(false),
                            CborValue::Uint(body.len() as u64),
                        ]),
                    ]),
                ));
            }
        }
        for (dir, mut items) in subdirs {
            items.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
            let mut sub_ent = Vec::new();
            for (name, body) in items {
                let bid = digest_bytes(B3, &body);
                sub_ent.push(CborValue::Array(vec![
                    CborValue::Text(name),
                    CborValue::Array(vec![
                        CborValue::Uint(0),
                        CborValue::Array(vec![
                            bid.to_cbor(),
                            bid.to_cbor(),
                            CborValue::Bool(false),
                            CborValue::Bool(false),
                            CborValue::Uint(body.len() as u64),
                        ]),
                    ]),
                ]));
            }
            let sub_cbor = cbor_encode(&CborValue::Array(vec![
                CborValue::Uint(1),
                CborValue::Bool(false),
                CborValue::Bool(false),
                CborValue::Array(sub_ent),
            ]))
            .unwrap();
            let sub_id = domain_digest(B3, domains::TREE, &sub_cbor);
            if seen_tree.insert((sub_id.bytes().to_vec(), MemberKind::Tree)) {
                tree_owned.push((sub_id.clone(), MemberKind::Tree, sub_cbor));
            }
            root_entries.push((
                dir,
                CborValue::Array(vec![
                    CborValue::Uint(2),
                    CborValue::Array(vec![
                        sub_id.to_cbor(),
                        CborValue::Bool(false),
                        CborValue::Bool(false),
                    ]),
                ]),
            ));
        }
        root_entries.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
        let root_cbor = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Bool(false),
            CborValue::Bool(false),
            CborValue::Array(
                root_entries
                    .into_iter()
                    .map(|(n, e)| CborValue::Array(vec![CborValue::Text(n), e]))
                    .collect(),
            ),
        ]))
        .unwrap();
        let tree_id = domain_digest(B3, domains::TREE, &root_cbor);
        if seen_tree.insert((tree_id.bytes().to_vec(), MemberKind::Tree)) {
            tree_owned.push((tree_id.clone(), MemberKind::Tree, root_cbor));
        }

        let intent_cbor = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            prose_id.to_cbor(),
            CborValue::Array(vec![]),
            CborValue::Null,
        ]))
        .unwrap();
        let intent_id = domain_digest(B3, domains::INTENT, &intent_cbor);
        if seen_tree.insert((intent_id.bytes().to_vec(), MemberKind::IntentRecord)) {
            tree_owned.push((intent_id.clone(), MemberKind::IntentRecord, intent_cbor));
        }

        let rev_cbor = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Text("acme".into()),
            CborValue::Text(chg.into()),
            base_rev.map_or(CborValue::Null, Digest::to_cbor),
            CborValue::Array(parents.iter().map(Digest::to_cbor).collect()),
            CborValue::Array(vec![CborValue::Uint(0), CborValue::Map(fc_map)]),
            tree_id.to_cbor(),
            intent_id.to_cbor(),
            CborValue::Bool(false),
            CborValue::Uint(u64::from(origin)),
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
        if seen_tree.insert((rev_id.bytes().to_vec(), MemberKind::RevisionHeader)) {
            tree_owned.push((rev_id.clone(), MemberKind::RevisionHeader, rev_cbor));
        }
        for (d, k, b) in extra_tree_members {
            if seen_tree.insert((d.bytes().to_vec(), *k)) {
                tree_owned.push((d.clone(), *k, b.to_vec()));
            }
        }

        let tp_seq = self.alloc_ulid();
        let tree_refs: Vec<(Digest, MemberKind, &[u8])> = tree_owned
            .iter()
            .map(|(d, k, b)| (d.clone(), *k, b.as_slice()))
            .collect();
        let tp_meta = self
            .store
            .add_pack(&acme, PackKind::TreePack, tp_seq, &tree_refs);

        (rev_id, tree_id, intent_id, vec![dp_meta, tp_meta])
    }

    #[allow(clippy::too_many_arguments)]
    fn publish_bob(
        &mut self,
        chg: &str,
        rev_id: &Digest,
        tree_id: &Digest,
        intent_id: &Digest,
        exp_heads: &[Digest],
        new_heads: &[Digest],
        new_st: u64,
        packs: &[CatalogedPackMeta],
    ) -> CborValue {
        let kp = self.bob.clone();
        let idem = self.next_id("pub");
        let mut body = vec![
            CborValue::Text(chg.into()),
            rev_id.to_cbor(),
            tree_id.to_cbor(),
            intent_id.to_cbor(),
            CborValue::Array(exp_heads.iter().map(Digest::to_cbor).collect()),
            CborValue::Array(new_heads.iter().map(Digest::to_cbor).collect()),
            CborValue::Uint(new_st),
            CborValue::Array(packs.iter().map(CatalogedPackMeta::to_cbor).collect()),
            CborValue::Text("usr_bob".into()),
            CborValue::Text("usr_bob".into()),
            CborValue::Text(idem.clone()),
            CborValue::Null,
            CborValue::Null,
        ];
        let rh = compute_logged_request_hash(B3, Some("acme"), 10, &body).unwrap();
        body[11] = rh.to_cbor();
        body[12] = self.sign_direct_cauth(&kp, "acme", 10, "usr_bob", "usr_bob", &idem, &rh);
        CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Uint(10),
            CborValue::Array(body),
        ])
    }

    fn alice_admin_cmd(&mut self, ctag: u64, cbody: CborValue) -> CborValue {
        let kp = self.alice.clone();
        self.admin_cmd(&kp, "usr_alice", ctag, cbody)
    }
}

// ============================================================================
// 1. Delegated CapabilityVerb mapping matrix & live enforcement across all ops
// ============================================================================

#[test]
fn delegated_capability_verb_matrix_enforced_across_every_operation() {
    // Exhaustively assert normative CapabilityVerb bit mapping (`PS-WIRE-TOK-01`).
    assert_eq!(
        operation_permission(OperationKind::PublishRevision {
            is_reconcile: false
        })
        .0,
        CapabilityVerb::Submit
    );
    assert_eq!(
        operation_permission(OperationKind::PublishRevision { is_reconcile: true }).0,
        CapabilityVerb::Reconcile
    );
    assert_eq!(
        operation_permission(OperationKind::CreateWip).0,
        CapabilityVerb::Submit
    );
    assert_eq!(
        operation_permission(OperationKind::AbandonChange).0,
        CapabilityVerb::Submit
    );
    assert_eq!(
        operation_permission(OperationKind::WithdrawApprovals {
            delegated_has_approve_verb: true
        })
        .0,
        CapabilityVerb::Approve
    );
    assert_eq!(
        operation_permission(OperationKind::WithdrawApprovals {
            delegated_has_approve_verb: false
        })
        .0,
        CapabilityVerb::Submit
    );
    assert_eq!(
        operation_permission(OperationKind::QualifyScope).0,
        CapabilityVerb::Land
    );
    assert_eq!(
        operation_permission(OperationKind::QueueTransition).0,
        CapabilityVerb::QueueManage
    );
    assert_eq!(
        operation_permission(OperationKind::CommitLanding { is_revert: false }).0,
        CapabilityVerb::Land
    );
    assert_eq!(
        operation_permission(OperationKind::CommitLanding { is_revert: true }).0,
        CapabilityVerb::Revert
    );
    assert_eq!(
        operation_permission(OperationKind::PublishRelease).0,
        CapabilityVerb::ReleaseBuild
    );
    assert_eq!(
        operation_permission(OperationKind::IssueSequence).0,
        CapabilityVerb::SeqIssue
    );
    assert_eq!(
        operation_permission(OperationKind::RecordIrreversibleEffect).0,
        CapabilityVerb::ReleaseBuild
    );
    assert_eq!(
        operation_permission(OperationKind::ModuleEvent).0,
        CapabilityVerb::ModuleMutate
    );

    // Live delegated replay verification: wrong verb bit REJECTED, exact verb bit ACCEPTED!
    let mut h = Harness::new();
    let holder = MockKeypair::from_label(b"verb_holder");

    // (a) CreateWip (tag 11, action 0): requires Submit (bit 1); Read (bit 0) must fail!
    let idem_bad_wip = h.next_id("wip_bad");
    let mut bad_wip = vec![
        CborValue::Text("chg_wip".into()),
        CborValue::Uint(0),
        CborValue::Text("agt_bot".into()),
        CborValue::Text("usr_bob".into()),
        CborValue::Text(idem_bad_wip.clone()),
        CborValue::Null,
        CborValue::Null,
    ];
    let rh = compute_logged_request_hash(B3, Some("acme"), 11, &bad_wip).unwrap();
    bad_wip[5] = rh.to_cbor();
    bad_wip[6] = h.sign_delegated_cauth(
        &holder,
        10,
        "acme",
        11,
        "agt_bot",
        "usr_bob",
        "thr_bot",
        CapabilityVerb::Read.mask(),
        &idem_bad_wip,
        &rh,
        h.clock_ms,
        h.clock_ms + 50_000,
    );
    assert!(
        h.commit_frame(vec![CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Uint(11),
            CborValue::Array(bad_wip),
        ])])
        .is_err()
    );

    // With Submit (bit 1), CreateWip SUCCEEDS and creates an empty WIP change (`heads == []`)!
    let idem_ok_wip = h.next_id("wip_ok");
    let mut ok_wip = vec![
        CborValue::Text("chg_wip".into()),
        CborValue::Uint(0),
        CborValue::Text("agt_bot".into()),
        CborValue::Text("usr_bob".into()),
        CborValue::Text(idem_ok_wip.clone()),
        CborValue::Null,
        CborValue::Null,
    ];
    let rh = compute_logged_request_hash(B3, Some("acme"), 11, &ok_wip).unwrap();
    ok_wip[5] = rh.to_cbor();
    ok_wip[6] = h.sign_delegated_cauth(
        &holder,
        11,
        "acme",
        11,
        "agt_bot",
        "usr_bob",
        "thr_bot",
        CapabilityVerb::Submit.mask(),
        &idem_ok_wip,
        &rh,
        h.clock_ms,
        h.clock_ms + 50_000,
    );
    h.commit_frame(vec![CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(11),
        CborValue::Array(ok_wip),
    ])])
    .unwrap();
    assert!(
        h.state
            .train
            .changes
            .get(&("acme".into(), "chg_wip".into()))
            .unwrap()
            .heads
            .is_empty()
    );

    // (b) IssueSequence (tag 19, variant 0): requires SeqIssue (bit 8); ReleaseBuild (bit 9) fails!
    let idem_bad_seq = h.next_id("seq_bad");
    let mut seq_in = vec![
        CborValue::Text("build/num".into()),
        CborValue::Uint(1),
        CborValue::Text("agt_bot".into()),
        CborValue::Text("usr_bob".into()),
        CborValue::Text(idem_bad_seq.clone()),
        CborValue::Null,
        CborValue::Null,
    ];
    let tmp_body = vec![CborValue::Uint(0), CborValue::Array(seq_in.clone())];
    let rh = compute_logged_request_hash(B3, Some("acme"), 19, &tmp_body).unwrap();
    seq_in[5] = rh.to_cbor();
    seq_in[6] = h.sign_delegated_cauth(
        &holder,
        12,
        "acme",
        19,
        "agt_bot",
        "usr_bob",
        "thr_bot",
        CapabilityVerb::ReleaseBuild.mask(),
        &idem_bad_seq,
        &rh,
        h.clock_ms,
        h.clock_ms + 50_000,
    );
    assert!(
        h.commit_frame(vec![CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Uint(19),
            CborValue::Array(vec![CborValue::Uint(0), CborValue::Array(seq_in)]),
        ])])
        .is_err()
    );

    // With SeqIssue (bit 8), IssueSequence SUCCEEDS!
    let idem_ok_seq = h.next_id("seq_ok");
    let mut seq_ok = vec![
        CborValue::Text("build/num".into()),
        CborValue::Uint(1),
        CborValue::Text("agt_bot".into()),
        CborValue::Text("usr_bob".into()),
        CborValue::Text(idem_ok_seq.clone()),
        CborValue::Null,
        CborValue::Null,
    ];
    let tmp_body = vec![CborValue::Uint(0), CborValue::Array(seq_ok.clone())];
    let rh = compute_logged_request_hash(B3, Some("acme"), 19, &tmp_body).unwrap();
    seq_ok[5] = rh.to_cbor();
    seq_ok[6] = h.sign_delegated_cauth(
        &holder,
        13,
        "acme",
        19,
        "agt_bot",
        "usr_bob",
        "thr_bot",
        CapabilityVerb::SeqIssue.mask(),
        &idem_ok_seq,
        &rh,
        h.clock_ms,
        h.clock_ms + 50_000,
    );
    h.commit_frame(vec![CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(19),
        CborValue::Array(vec![CborValue::Uint(0), CborValue::Array(seq_ok)]),
    ])])
    .unwrap();
    assert_eq!(
        h.state.sequences.get(&("acme".into(), "build/num".into())),
        Some(&1)
    );
}

// ============================================================================
// 2. Wire bounds (N39: 65 packs accepted, 0 & 257 rejected) + UndoLog atomicity
// ============================================================================

#[test]
fn wire_pack_bounds_n39_and_mid_frame_undo_rollback() {
    let mut h = Harness::new();
    let acme = SegmentId::parse("acme").unwrap();

    let files = BTreeMap::from([("hello.txt".to_owned(), b"v1".to_vec())]);
    let (rev1, tree1, intent1, mut packs) = h.build_revision(
        "chg_65",
        None,
        &[],
        &files,
        &[],
        1,
        "usr_bob",
        "usr_bob",
        "thr_65",
        h.clock_ms + 10,
        &[],
    );

    // 0 packs -> REJECTED!
    let e0 = h.publish_bob(
        "chg_65",
        &rev1,
        &tree1,
        &intent1,
        &[],
        std::slice::from_ref(&rev1),
        1,
        &[],
    );
    assert!(h.commit_frame(vec![e0]).is_err());

    // Add 63 extra tiny DataPacks -> total 65 packs (> 64, <= 256): MUST SUCCEED (`N39`)!
    for i in 0..63u32 {
        let payload = format!("extra_pack_{i}").into_bytes();
        let dig = digest_bytes(B3, &payload);
        let seq = h.alloc_ulid();
        let pm = h.store.add_pack(
            &acme,
            PackKind::DataPack,
            seq,
            &[(dig, MemberKind::WholeBlob, &payload)],
        );
        packs.push(pm);
    }
    assert_eq!(packs.len(), 65);

    // A bad final publication must roll back both earlier entries.
    let snap_before = h.state.clone();
    let issue = |h: &Harness, idem: &str, value| {
        use CborValue::{Array, Null, Text, Uint};
        let mut seq = vec![
            Text("rb/seq".into()),
            Uint(value),
            Text("usr_bob".into()),
            Text("usr_bob".into()),
            Text(idem.into()),
            Null,
            Null,
        ];
        let rh = compute_logged_request_hash(B3, Some("acme"), 19, &[Uint(0), Array(seq.clone())])
            .unwrap();
        seq[5] = rh.to_cbor();
        seq[6] = h.sign_direct_cauth(&h.bob, "acme", 19, "usr_bob", "usr_bob", idem, &rh);
        Array(vec![
            Text("acme".into()),
            Uint(19),
            Array(vec![Uint(0), Array(seq)]),
        ])
    };
    let e_seq = issue(&h, "seq_first", 1);
    let e_bad_pub = h.publish_bob(
        "chg_65",
        &rev1,
        &tree1,
        &intent1,
        &[],
        std::slice::from_ref(&rev1),
        1,
        &[],
    );
    let covered = h.state.journal_len();
    let tip = h.state.tip_frame_digest().unwrap().clone();
    let compressed = digest_bytes(B3, b"compressed");
    let uncompressed = digest_bytes(B3, b"uncompressed");
    let checkpoint = CborValue::Array(vec![
        CborValue::Null,
        CborValue::Uint(9),
        CborValue::Array(vec![
            CborValue::Uint(covered),
            tip.to_cbor(),
            compressed.to_cbor(),
            uncompressed.to_cbor(),
            CborValue::Uint(h.clock_ms),
            CborValue::Array(vec![]),
        ]),
    ]);
    assert!(
        h.commit_frame(vec![e_seq.clone(), checkpoint.clone(), e_bad_pub])
            .is_err()
    );
    assert_eq!(
        h.state, snap_before,
        "failed frame must discard the sequence allocation and checkpoint"
    );

    h.commit_frame(vec![e_seq.clone(), checkpoint]).unwrap();
    let saved = &h.state.checkpoints_catalog[&covered];
    assert_eq!(saved.tip_frame_digest, tip);
    assert_eq!(saved.compressed_digest, compressed);
    assert_eq!(saved.uncompressed_digest, uncompressed);
    assert_eq!(saved.position.ordinal, covered);
    assert_eq!(saved.position.slot, 1);
    assert_eq!(h.state.storage_epoch.get(), 0);

    let second = issue(&h, "seq_second", 2);
    h.commit_frame(vec![second]).unwrap();
    let first = &h.state.idem_table[&(Some("acme".into()), "usr_bob".into(), "seq_first".into())];
    assert_eq!(first.issued_sequence, Some(1));
    assert_eq!(first.position.ordinal, covered);
    assert_eq!(h.state.sequences[&("acme".into(), "rb/seq".into())], 2);
    let duplicate = h.commit_frame(vec![e_seq]).unwrap_err();
    assert_eq!(duplicate.code(), Some("ERR_DUPLICATE_IDEM_KEY"));

    // Now publish with all 65 packs: SUCCEEDS!
    let e65 = h.publish_bob(
        "chg_65",
        &rev1,
        &tree1,
        &intent1,
        &[],
        std::slice::from_ref(&rev1),
        1,
        &packs,
    );
    h.commit_frame(vec![e65]).unwrap();
    assert_eq!(h.state.active_pack_metas(Some("acme")).len(), 65);
    assert_eq!(h.state.storage_epoch.get(), 1);
}

// ============================================================================
// 3. N26: Historical pack cut isolation (future pack leak rejected!)
// ============================================================================

#[test]
fn file_change_pages_must_be_nonempty_ordered_and_greedy() {
    use CborValue::{Array, Map, Text, Uint};
    use wvn_kernel::content::decode_file_change_set;
    let row = |index: usize| {
        (
            Text(format!("k{index:05}")),
            Array(vec![Uint(4), Array(vec![])]),
        )
    };
    let decode = |pages: Vec<Vec<(CborValue, CborValue)>>| {
        let mut store = InMemoryMemberStore::default();
        let repo = SegmentId::parse("acme").unwrap();
        let mut keys = BTreeSet::new();
        let mut digests = Vec::new();
        for (index, rows) in pages.into_iter().enumerate() {
            let bytes = cbor_encode(&Array(vec![Uint(1), Uint(index as u64), Map(rows)])).unwrap();
            let digest = domain_digest(B3, domains::FC_PAGE, &bytes);
            digests.push(digest.to_cbor());
            let meta = store.add_pack(
                &repo,
                PackKind::TreePack,
                index as u64 + 1,
                &[(digest, MemberKind::FileChangePage, &bytes)],
            );
            keys.insert(meta.physical_key);
        }
        let changes = Array(vec![Uint(1), Array(digests)]);
        decode_file_change_set(
            &store,
            None,
            "acme",
            B3,
            &changes,
            1,
            &PackCut::from_key_set(&keys),
        )
    };
    assert_eq!(decode(vec![vec![row(0), row(1)]]).unwrap().len(), 2);
    for (pages, reason) in [
        (vec![vec![]], "empty FileChangePage"),
        (vec![vec![row(0)], vec![]], "empty FileChangePage"),
        (vec![vec![row(1)], vec![row(0)]], "ascending"),
        (vec![vec![row(0)], vec![row(0)]], "ascending"),
        (vec![vec![row(0)], vec![row(1)]], "non-greedy"),
    ] {
        let err = decode(pages).unwrap_err();
        assert!(err.to_string().contains(reason), "{err}");
    }
    let full = (0..65_536).map(row).collect();
    assert_eq!(decode(vec![full, vec![row(65_536)]]).unwrap().len(), 65_537);
}

#[test]
fn prose_guard_compares_chunked_evidence_and_checks_late_erasure() {
    use wvn_cas::ChunkManifest;
    use wvn_core::bounds::FASTCDC_MAX;
    use wvn_kernel::content::{FlatFileInfo, prose_guard_matches};

    let repo = SegmentId::parse("acme").unwrap();
    let mut store = InMemoryMemberStore::default();
    let mut whole = |seq, raw: &[u8]| {
        let id = digest_bytes(B3, raw);
        store.add_pack(
            &repo,
            PackKind::DataPack,
            seq,
            &[(id.clone(), MemberKind::WholeBlob, raw)],
        );
        FlatFileInfo {
            blob_id: id.clone(),
            repr_id: id,
            is_chunked: false,
            executable: false,
            size_bytes: raw.len() as u64,
        }
    };
    let before = whole(1, b"```\nkeep\n```\ninclude_bytes!(a)\n");
    let changed = whole(2, b"```\nedit\n```\ninclude_bytes!(a)\n");
    let mut raw = b"```\nkeep\n```\n".to_vec();
    raw.resize(FASTCDC_MAX, b'x');
    raw.extend_from_slice(b"\ninclude_bytes!(a)\n");
    let (manifest, chunks) = ChunkManifest::from_bytes(B3, &raw).unwrap();
    assert!(chunks.len() >= 2);
    let after = FlatFileInfo {
        blob_id: manifest.whole_blob_id.clone(),
        repr_id: manifest.manifest_id().unwrap(),
        is_chunked: true,
        executable: false,
        size_bytes: manifest.total_size_bytes,
    };
    store.add_pack(
        &repo,
        PackKind::TreePack,
        3,
        &[(
            after.repr_id.clone(),
            MemberKind::ChunkManifest,
            &manifest.to_cbor_bytes().unwrap(),
        )],
    );
    let mut last_key = String::new();
    for (i, (id, bytes)) in chunks.iter().enumerate() {
        last_key = store
            .add_pack(
                &repo,
                PackKind::DataPack,
                4 + i as u64,
                &[(id.clone(), MemberKind::FastCdcChunk, bytes)],
            )
            .physical_key;
    }
    let keys = store.packs.keys().cloned().collect();
    let cut = PackCut::from_key_set(&keys);
    let compare = |store: &InMemoryMemberStore, prior, redacted| {
        prose_guard_matches(store, redacted, "acme", B3, 1, &cut, (prior, &after))
    };
    assert!(compare(&store, Some(&before), None).unwrap());
    assert!(!compare(&store, Some(&changed), None).unwrap());
    assert!(!compare(&store, None, None).unwrap());

    // Missing bytes alone cannot excuse a mismatch. A surviving archived index
    // and a strictly later redaction are both necessary.
    let (owner, members) = store.packs.remove(&last_key).unwrap();
    let last = chunks.last().unwrap().0.bytes().to_vec();
    store
        .retired
        .insert(last_key, (owner.clone(), 2, members.into_keys().collect()));
    assert!(compare(&store, Some(&changed), None).is_err());
    store.redacted_at.insert((owner, last.clone()), 2);
    assert!(compare(&store, Some(&changed), None).unwrap());
    let live = BTreeSet::from([last]);
    assert_eq!(
        compare(&store, Some(&changed), Some(&live))
            .unwrap_err()
            .code(),
        Some("ERR_REDACTED_CONTENT_REINTRODUCED"),
    );
}

#[test]
fn pass2_rejects_future_pack_leak_n26() {
    let mut h = Harness::new();
    let files = BTreeMap::from([("a.txt".to_owned(), b"secret-v1".to_vec())]);
    let (rev1, tree1, intent1, packs) = h.build_revision(
        "chg_n26",
        None,
        &[],
        &files,
        &[],
        1,
        "usr_bob",
        "usr_bob",
        "thr_n26",
        h.clock_ms + 10,
        &[],
    );
    // Attach ONLY the TreePack (omitting the DataPack that ALREADY exists in `h.store`!).
    // Even though the DataPack exists in the store (simulating a pack only added in a future frame),
    // `vis_pks` at this ordinal excludes it, so Pass 2 MUST reject fail-closed!
    let only_tp = vec![packs[1].clone()];
    let e_leak = h.publish_bob(
        "chg_n26",
        &rev1,
        &tree1,
        &intent1,
        &[],
        std::slice::from_ref(&rev1),
        1,
        &only_tp,
    );
    let err = h.commit_frame(vec![e_leak]).unwrap_err();
    assert!(
        err.to_string().contains("missing .widx closure"),
        "expected N26 cut isolation failure, got: {err}"
    );
}

#[test]
fn revision_freshness_and_parent_limit_are_enforced_before_commit() {
    let mut h = Harness::new();
    let files = BTreeMap::from([("readme".to_owned(), b"hello".to_vec())]);
    let mut parents = Vec::new();
    for i in 0..65 {
        let change = format!("parent{i}");
        let (rev, tree, intent, packs) = h.build_revision(
            &change,
            None,
            &[],
            &files,
            &[],
            1,
            "usr_bob",
            "usr_bob",
            "thr_parent",
            h.clock_ms + 10,
            &[],
        );
        let head = std::slice::from_ref(&rev);
        let entry = h.publish_bob(&change, &rev, &tree, &intent, &[], head, 1, &packs);
        h.commit_frame(vec![entry]).unwrap();
        if i == 0 {
            // Same header and head, fresh physical pack and idempotency key.
            let seq = h.alloc_ulid();
            let fresh = h.store.add_pack(
                &SegmentId::parse("acme").unwrap(),
                PackKind::DataPack,
                seq,
                &[(digest_bytes(B3, b"hello"), MemberKind::WholeBlob, b"hello")],
            );
            let dup = h.publish_bob(&change, &rev, &tree, &intent, head, head, 0, &[fresh]);
            let before = h.state.clone();
            let raw = h.build_frame(
                h.state.journal_len(),
                h.clock_ms + 10,
                std::slice::from_ref(&dup),
            );
            let err = h
                .state
                .apply_on_disk_frame(&raw, &MockPqcVerifier)
                .unwrap_err();
            assert!(err.to_string().contains("already published"), "{err}");
            assert_eq!(h.state, before);
            h.assert_rejected_views("acme", &[dup], "already published");
        }
        parents.push(rev);
    }
    for n in [65, 64] {
        let (rev, tree, intent, packs) = h.build_revision(
            "child",
            None,
            &parents[..n],
            &files,
            &[],
            1,
            "usr_bob",
            "usr_bob",
            "thr_child",
            h.clock_ms + 10,
            &[],
        );
        let entry = h.publish_bob(
            "child",
            &rev,
            &tree,
            &intent,
            &[],
            std::slice::from_ref(&rev),
            1,
            &packs,
        );
        if n == 65 {
            h.assert_rejected_views("acme", &[entry], "parent_revisions exceeds 64");
        } else {
            h.commit_frame(vec![entry]).unwrap();
            assert_eq!(
                h.state.revisions[&("acme".to_owned(), rev)]
                    .parent_revisions
                    .len(),
                n
            );
        }
    }
}

#[test]
fn publications_cannot_depend_on_a_sibling_revision_in_either_slot_order() {
    let mut h = Harness::new();
    let mut build = |change: &str, parents: &[Digest]| {
        let files = BTreeMap::from([(format!("{change}.txt"), change.as_bytes().to_vec())]);
        let (rev, tree, intent, packs) = h.build_revision(
            change,
            None,
            parents,
            &files,
            &[],
            1,
            "usr_bob",
            "usr_bob",
            "thr_order",
            h.clock_ms + 10,
            &[],
        );
        let entry = h.publish_bob(
            change,
            &rev,
            &tree,
            &intent,
            &[],
            std::slice::from_ref(&rev),
            1,
            &packs,
        );
        (rev, entry)
    };
    let (parent, first) = build("parent", &[]);
    let (_, second) = build("child", &[parent]);
    let before = h.state.clone();
    for frame in [
        vec![first.clone(), second.clone()],
        vec![second.clone(), first.clone()],
    ] {
        let err = h.commit_frame(frame).unwrap_err();
        assert!(
            err.to_string()
                .contains("parent_revisions references unknown Revision"),
            "{err}"
        );
        assert_eq!(h.state, before);
    }
    h.commit_frame(vec![first]).unwrap();
    h.commit_frame(vec![second]).unwrap();
}

// ============================================================================
// 4. N4 + N37 + Policy-driven auto_enqueue/auto_land + primary_branch default
// ============================================================================

#[test]
fn approval_self_approval_withdrawal_policy_flags_and_primary_branch() {
    let mut h = Harness::new();
    let files = BTreeMap::from([("app.rs".to_owned(), b"fn main() {}\n".to_vec())]);
    let (rev1, tree1, intent1, packs) = h.build_revision(
        "chg_1",
        None,
        &[],
        &files,
        &[],
        1,
        "usr_bob",
        "usr_bob",
        "thr_b1",
        h.clock_ms + 10,
        &[],
    );
    let e_pub = h.publish_bob(
        "chg_1",
        &rev1,
        &tree1,
        &intent1,
        &[],
        std::slice::from_ref(&rev1),
        1,
        &packs,
    );
    h.commit_frame(vec![e_pub]).unwrap();

    // (a) N4 self-approval: Bob cannot approve his own Change!
    let self_app = h.sign_approval(
        &h.bob,
        "usr_bob",
        "chg_1",
        "release/v1",
        &rev1,
        &tree1,
        None,
        h.clock_ms + 10,
    );
    let idem_sa = h.next_id("app_self");
    let mut sa_body = vec![self_app, CborValue::Text(idem_sa), CborValue::Null];
    let rh = compute_logged_request_hash(B3, Some("acme"), 12, &sa_body).unwrap();
    sa_body[2] = rh.to_cbor();
    assert!(
        h.commit_frame(vec![CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Uint(12),
            CborValue::Array(sa_body),
        ])])
        .is_err()
    );

    // (b) N4 wrong tree in SignedApproval: Carol signing mismatched tree MUST fail!
    let wrong_tree = domain_digest(B3, domains::TREE, b"not_the_real_tree");
    let bad_app = h.sign_approval(
        &h.carol,
        "usr_carol",
        "chg_1",
        "release/v1",
        &rev1,
        &wrong_tree,
        None,
        h.clock_ms + 10,
    );
    let idem_ba = h.next_id("app_bad");
    let mut ba_body = vec![bad_app, CborValue::Text(idem_ba), CborValue::Null];
    let rh = compute_logged_request_hash(B3, Some("acme"), 12, &ba_body).unwrap();
    ba_body[2] = rh.to_cbor();
    assert!(
        h.commit_frame(vec![CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Uint(12),
            CborValue::Array(ba_body),
        ])])
        .is_err()
    );

    // (c) Valid approval from Carol, then WithdrawApprovals (N37) invalidates it!
    let app_t1 = h.clock_ms + 10;
    let good_app1 = h.sign_approval(
        &h.carol,
        "usr_carol",
        "chg_1",
        "release/v1",
        &rev1,
        &tree1,
        None,
        app_t1,
    );
    let idem_a1 = h.next_id("app_ok1");
    let mut a1_body = vec![good_app1.clone(), CborValue::Text(idem_a1), CborValue::Null];
    let rh = compute_logged_request_hash(B3, Some("acme"), 12, &a1_body).unwrap();
    a1_body[2] = rh.to_cbor();
    h.commit_frame(vec![CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(12),
        CborValue::Array(a1_body),
    ])])
    .unwrap();

    // WithdrawApprovals (tag 11, action 2)
    let idem_wd = h.next_id("wd_app");
    let mut wd_body = vec![
        CborValue::Text("chg_1".into()),
        CborValue::Uint(2),
        CborValue::Text("usr_carol".into()),
        CborValue::Text("usr_carol".into()),
        CborValue::Text(idem_wd.clone()),
        CborValue::Null,
        CborValue::Null,
    ];
    let rh = compute_logged_request_hash(B3, Some("acme"), 11, &wd_body).unwrap();
    wd_body[5] = rh.to_cbor();
    wd_body[6] = h.sign_direct_cauth(
        &h.carol,
        "acme",
        11,
        "usr_carol",
        "usr_carol",
        &idem_wd,
        &rh,
    );
    h.commit_frame(vec![CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(11),
        CborValue::Array(wd_body),
    ])])
    .unwrap();

    // (d) Policy-driven auto_enqueue: BootstrapPolicy has `auto_enqueue = false`, so WriterAutonomous
    //     Enqueue MUST be rejected (proving hardcoded `auto_enqueue_enabled: true` is gone)!
    let idem_ae = h.next_id("auto_enq");
    let mut ae_body = vec![
        CborValue::Array(vec![
            CborValue::Uint(0),
            CborValue::Array(vec![
                CborValue::Uint(1),
                CborValue::Text("release/v1".into()),
                CborValue::Text("chg_1".into()),
                rev1.to_cbor(),
                CborValue::Null,
                CborValue::Null,
            ]),
        ]),
        CborValue::Text("node_primary".into()),
        CborValue::Text("node_primary".into()),
        CborValue::Text(idem_ae),
        CborValue::Null,
        CborValue::Array(vec![CborValue::Uint(2), CborValue::Array(vec![])]),
    ];
    let rh = compute_logged_request_hash(B3, Some("acme"), 16, &ae_body).unwrap();
    ae_body[4] = rh.to_cbor();
    assert!(
        h.commit_frame(vec![CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Uint(16),
            CborValue::Array(ae_body),
        ])])
        .is_err(),
        "WriterAutonomous Enqueue must fail when branch policy has auto_enqueue = false"
    );

    // (e) Trying to land with the WITHDRAWN approval `good_app1` MUST fail (`ERR_APPROVAL_WITHDRAWN`)!
    let bp_dig = wvn_kernel::policy::bootstrap_policy_digest(B3);
    let lg1 = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, h.alloc_ulid()).unwrap();
    let make_land = |h: &mut Harness, s_app: CborValue, is_auto: bool| -> CborValue {
        let idem = h.next_id("land");
        let item = CborValue::Array(vec![
            CborValue::Text("chg_1".into()),
            s_app,
            rev1.to_cbor(),
            CborValue::Null,
            tree1.to_cbor(),
            CborValue::Null,
            intent1.to_cbor(),
            CborValue::Uint(h.clock_ms + 10),
            CborValue::Bool(true),
        ]);
        let win = CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Text("release/v1".into()),
            CborValue::Null,
            CborValue::Null,
            bp_dig.to_cbor(),
            CborValue::Array(vec![item]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![packs[0].to_cbor()]),
            CborValue::Null,
            CborValue::Null,
        ]);
        let (act, sp) = if is_auto {
            ("node_primary", "node_primary")
        } else {
            ("usr_carol", "usr_carol")
        };
        let mut body = vec![
            CborValue::Text(lg1.as_str().into()),
            win,
            CborValue::Text(act.into()),
            CborValue::Text(sp.into()),
            CborValue::Text(idem.clone()),
            CborValue::Null,
            CborValue::Null,
        ];
        let rh = compute_logged_request_hash(B3, Some("acme"), 17, &body).unwrap();
        body[5] = rh.to_cbor();
        body[6] = if is_auto {
            CborValue::Array(vec![CborValue::Uint(2), CborValue::Array(vec![])])
        } else {
            h.sign_direct_cauth(&h.carol, "acme", 17, "usr_carol", "usr_carol", &idem, &rh)
        };
        CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Uint(17),
            CborValue::Array(body),
        ])
    };

    let bad_land_withdrawn = make_land(&mut h, good_app1, false);
    assert!(
        h.commit_frame(vec![bad_land_withdrawn]).is_err(),
        "N37: withdrawn approval must be rejected at CommitLanding"
    );

    // (f) Fresh approval from Carol AFTER withdrawal, then test WriterAutonomous CommitLanding
    //     MUST fail because BootstrapPolicy has `auto_land = false`!
    let fresh_app = h.sign_approval(
        &h.carol,
        "usr_carol",
        "chg_1",
        "release/v1",
        &rev1,
        &tree1,
        None,
        h.clock_ms + 10,
    );
    let bad_auto_land = make_land(&mut h, fresh_app.clone(), true);
    assert!(
        h.commit_frame(vec![bad_auto_land]).is_err(),
        "WriterAutonomous CommitLanding must fail when branch policy has auto_land = false"
    );

    // (g) Caller-authenticated landing on `"release/v1"` SUCCEEDS and sets `repo_primary_branch["acme"] = "release/v1"`!
    let ok_land = make_land(&mut h, fresh_app, false);
    h.commit_frame(vec![ok_land]).unwrap();
    assert_eq!(
        h.state.repo_primary_branch.get("acme").map(String::as_str),
        Some("release/v1")
    );
}

// ============================================================================
// 5. N27: Settlement/Dispatch correspondence + N58 RetractRecord + N15 RedactContent
// ============================================================================

fn cancelled_check(
    h: &mut Harness,
    tree1: &Digest,
    strict: bool,
    sman_cbor: &[u8],
    pages: &[Vec<u8>],
) -> CborValue {
    let acme = SegmentId::parse("acme").unwrap();
    let cspec_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Text("ci:unit".into()),
        CborValue::Array(vec![
            CborValue::Text("cargo".into()),
            CborValue::Text("test".into()),
        ]),
        CborValue::Bool(strict),
        CborValue::Bool(false),
        CborValue::Bool(true),
        CborValue::Bool(true),
        CborValue::Map(vec![]),
        CborValue::Array(vec![CborValue::Text("**/*.txt".into())]),
        CborValue::Null,
        CborValue::Uint(0),
    ]))
    .unwrap();
    let cspec_id = domain_digest(B3, domains::CHECK_SPEC, &cspec_cbor);
    let sman_id = domain_digest(B3, domains::SCOPE, sman_cbor);
    let lease_inputs = vec![
        tree1.to_cbor(),
        CborValue::Null,
        CborValue::Array(vec![CborValue::Uint(1), CborValue::Bytes(vec![0u8; 32])]),
        sman_id.to_cbor(),
        cspec_id.to_cbor(),
        CborValue::Bool(strict),
        CborValue::Uint(0),
        CborValue::Null,
        CborValue::Null,
        CborValue::Null,
    ];
    let mut jreq_vec = vec![
        CborValue::Uint(1),
        CborValue::Text("acme".into()),
        CborValue::Uint(0),
        CborValue::Text("ci:unit".into()),
    ];
    jreq_vec.extend(lease_inputs.clone());
    let jreq_hash = domain_digest(
        B3,
        domains::JOB_REQ,
        &cbor_encode(&CborValue::Array(jreq_vec)).unwrap(),
    );
    let origin = CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(0),
        CborValue::Text("ci:unit".into()),
        CborValue::Uint(1),
        CborValue::Text("run_1".into()),
        h.runner.kid.to_cbor(),
        jreq_hash.to_cbor(),
        CborValue::Uint(1),
    ]);
    let s_pay_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        origin.clone(),
        CborValue::Array(lease_inputs),
        CborValue::Array(vec![
            CborValue::Uint(2),
            CborValue::Array(vec![
                CborValue::Uint(1),
                CborValue::Bool(false),
                CborValue::Text("cancelled".into()),
            ]),
        ]),
    ]))
    .unwrap();
    let s_sig = h.runner.sign(domains::SETTLEMENT, &s_pay_cbor);
    let s_outer = cbor_encode(&CborValue::Array(vec![
        CborValue::Bytes(s_pay_cbor.clone()),
        s_sig.to_cbor(),
    ]))
    .unwrap();
    let sid = domain_digest(B3, domains::SETTLEMENT, &s_pay_cbor);
    let sp_seq = h.alloc_ulid();
    let mut members = vec![
        (cspec_id, MemberKind::CheckSpec, cspec_cbor.as_slice()),
        (sman_id, MemberKind::ScopeManifest, sman_cbor),
        (
            sid.clone(),
            MemberKind::SignedJobSettlement,
            s_outer.as_slice(),
        ),
    ];
    for page in pages {
        members.push((
            domain_digest(B3, domains::SCOPE_PAGE, page),
            MemberKind::ScopeManifestPage,
            page.as_slice(),
        ));
    }
    let sp_meta = h
        .store
        .add_pack(&acme, PackKind::TreePack, sp_seq, &members);
    CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(14),
        CborValue::Array(vec![
            sid.to_cbor(),
            origin,
            CborValue::Uint(2),
            CborValue::Null,
            CborValue::Null,
            CborValue::Array(vec![sp_meta.to_cbor()]),
        ]),
    ])
}

#[test]
fn narrow_settlement_validates_pages_before_any_receipt_is_consumed() {
    use CborValue::{Array, Bool, Map, Null, Text, Uint};
    let mut h = Harness::new();
    let files = BTreeMap::from([("a.txt".to_owned(), b"abc".to_vec())]);
    let (rev, tree, intent, packs) = h.build_revision(
        "scope",
        None,
        &[],
        &files,
        &[],
        1,
        "usr_bob",
        "usr_bob",
        "thr_scope",
        h.clock_ms + 10,
        &[],
    );
    let publish = h.publish_bob(
        "scope",
        &rev,
        &tree,
        &intent,
        &[],
        std::slice::from_ref(&rev),
        1,
        &packs,
    );
    h.commit_frame(vec![publish]).unwrap();
    let before = h.state.clone();
    let entry = Array(vec![
        Uint(0),
        Array(vec![
            digest_bytes(B3, b"abc").to_cbor(),
            Bool(false),
            Uint(3),
        ]),
    ]);
    let entries = Map(vec![(Text("a.txt".into()), entry)]);
    let dirs = Array(vec![Array(vec![Null, Array(vec![Text("a.txt".into())])])]);
    let page = |i, e, d| cbor_encode(&Array(vec![Uint(1), Uint(i), e, d])).unwrap();
    let canonical = page(0, entries.clone(), dirs.clone());
    let settlement = |h: &mut Harness, pages: &[Vec<u8>], n| {
        let digests = pages
            .iter()
            .map(|p| domain_digest(B3, domains::SCOPE_PAGE, p).to_cbor())
            .collect();
        let manifest = cbor_encode(&Array(vec![
            Uint(1),
            Bool(false),
            Array(digests),
            Uint(n),
            Uint(1),
        ]))
        .unwrap();
        cancelled_check(h, &tree, true, &manifest, pages)
    };
    for (pages, count) in [
        (vec![canonical.clone()], 2),
        (vec![page(0, entries.clone(), Array(vec![]))], 1),
        (vec![page(0, Map(vec![]), dirs.clone())], 1),
        (
            vec![page(0, entries, Array(vec![])), page(1, Map(vec![]), dirs)],
            1,
        ),
    ] {
        let invalid = settlement(&mut h, &pages, count);
        let err = h.commit_frame(vec![invalid]).unwrap_err();
        assert!(err.to_string().contains("ScopeManifest"), "{err}");
        assert_eq!(h.state, before);
    }
    let valid = settlement(&mut h, &[canonical], 1);
    h.commit_frame(vec![valid]).unwrap();
}

#[test]
fn settlement_dispatch_n27_retract_n58_and_redaction_n15() {
    let mut h = Harness::new();
    let acme = SegmentId::parse("acme").unwrap();
    let bp_dig = wvn_kernel::policy::bootstrap_policy_digest(B3);

    // Publish rev1 (file a.txt = "v1") and land on main.
    let f1 = BTreeMap::from([("a.txt".to_owned(), b"v1\n".to_vec())]);
    let (rev1, tree1, intent1, packs1) = h.build_revision(
        "chg_r1",
        None,
        &[],
        &f1,
        &[],
        1,
        "usr_bob",
        "usr_bob",
        "thr_r1",
        h.clock_ms + 10,
        &[],
    );
    let e_p1 = h.publish_bob(
        "chg_r1",
        &rev1,
        &tree1,
        &intent1,
        &[],
        std::slice::from_ref(&rev1),
        1,
        &packs1,
    );
    h.commit_frame(vec![e_p1]).unwrap();

    // N27: Attempt to settle a NON-STRICT (`strict_inputs = false`) check WITHOUT a prior-frame DispatchStatefulJob!
    let sman_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Bool(true),
        CborValue::Array(vec![tree1.to_cbor()]),
        CborValue::Uint(1),
        CborValue::Uint(1),
    ]))
    .unwrap();
    let e_n27 = cancelled_check(&mut h, &tree1, false, &sman_cbor, &[]);
    let err_n27 = h.commit_frame(vec![e_n27]).unwrap_err();
    assert!(
        err_n27.to_string().contains("DispatchStatefulJob"),
        "expected N27 missing dispatch failure, got: {err_n27}"
    );

    // Land rev1 on main.
    let app1 = h.sign_approval(
        &h.carol,
        "usr_carol",
        "chg_r1",
        "main",
        &rev1,
        &tree1,
        None,
        h.clock_ms + 10,
    );
    let lg1 = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, h.alloc_ulid()).unwrap();
    let idem_l1 = h.next_id("land1");
    let mut l1_body = vec![
        CborValue::Text(lg1.as_str().into()),
        CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Text("main".into()),
            CborValue::Null,
            CborValue::Null,
            bp_dig.to_cbor(),
            CborValue::Array(vec![CborValue::Array(vec![
                CborValue::Text("chg_r1".into()),
                app1,
                rev1.to_cbor(),
                CborValue::Null,
                tree1.to_cbor(),
                CborValue::Null,
                intent1.to_cbor(),
                CborValue::Uint(h.clock_ms + 10),
                CborValue::Bool(true),
            ])]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![packs1[0].to_cbor()]),
            CborValue::Null,
            CborValue::Null,
        ]),
        CborValue::Text("usr_carol".into()),
        CborValue::Text("usr_carol".into()),
        CborValue::Text(idem_l1.clone()),
        CborValue::Null,
        CborValue::Null,
    ];
    let rh = compute_logged_request_hash(B3, Some("acme"), 17, &l1_body).unwrap();
    l1_body[5] = rh.to_cbor();
    l1_body[6] = h.sign_direct_cauth(
        &h.carol,
        "acme",
        17,
        "usr_carol",
        "usr_carol",
        &idem_l1,
        &rh,
    );
    h.commit_frame(vec![CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(17),
        CborValue::Array(l1_body),
    ])])
    .unwrap();
    assert!(
        h.state
            .train
            .landed_on_branch
            .get(&("acme".into(), "main".into()))
            .unwrap()
            .contains(&rev1)
    );

    // Publish rev2 (bad revision modifying a.txt = "bad\n") and land on main.
    let f2 = BTreeMap::from([("a.txt".to_owned(), b"bad\n".to_vec())]);
    let (rev2, tree2, intent2, packs2) = h.build_revision(
        "chg_r2",
        Some(&rev1),
        &[],
        &f2,
        &[],
        1,
        "usr_bob",
        "usr_bob",
        "thr_r2",
        h.clock_ms + 10,
        &[],
    );
    let e_p2 = h.publish_bob(
        "chg_r2",
        &rev2,
        &tree2,
        &intent2,
        &[],
        std::slice::from_ref(&rev2),
        1,
        &packs2,
    );
    h.commit_frame(vec![e_p2]).unwrap();

    let app2 = h.sign_approval(
        &h.carol,
        "usr_carol",
        "chg_r2",
        "main",
        &rev2,
        &tree2,
        Some(&tree1),
        h.clock_ms + 10,
    );
    let lg2 = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, h.alloc_ulid()).unwrap();
    let idem_l2 = h.next_id("land2");
    let mut l2_body = vec![
        CborValue::Text(lg2.as_str().into()),
        CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Text("main".into()),
            rev1.to_cbor(),
            bp_dig.to_cbor(),
            bp_dig.to_cbor(),
            CborValue::Array(vec![CborValue::Array(vec![
                CborValue::Text("chg_r2".into()),
                app2,
                rev2.to_cbor(),
                rev1.to_cbor(),
                tree2.to_cbor(),
                CborValue::Null,
                intent2.to_cbor(),
                CborValue::Uint(h.clock_ms + 10),
                CborValue::Bool(true),
            ])]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![packs2[0].to_cbor()]),
            CborValue::Null,
            CborValue::Null,
        ]),
        CborValue::Text("usr_carol".into()),
        CborValue::Text("usr_carol".into()),
        CborValue::Text(idem_l2.clone()),
        CborValue::Null,
        CborValue::Null,
    ];
    let rh = compute_logged_request_hash(B3, Some("acme"), 17, &l2_body).unwrap();
    l2_body[5] = rh.to_cbor();
    l2_body[6] = h.sign_direct_cauth(
        &h.carol,
        "acme",
        17,
        "usr_carol",
        "usr_carol",
        &idem_l2,
        &rh,
    );
    h.commit_frame(vec![CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(17),
        CborValue::Array(l2_body),
    ])])
    .unwrap();

    // N58: False revert (origin == 6, but tree sets a.txt = "sneaky\n" instead of "v1\n") MUST FAIL!
    let f_sneaky = BTreeMap::from([("a.txt".to_owned(), b"sneaky\n".to_vec())]);
    let (rev_fake, tree_fake, intent_fake, packs_fake) = h.build_revision(
        "chg_fake_rev",
        Some(&rev2),
        &[],
        &f_sneaky,
        &[],
        6,
        "usr_bob",
        "usr_bob",
        "thr_rf",
        h.clock_ms + 10,
        &[],
    );
    let e_pf = h.publish_bob(
        "chg_fake_rev",
        &rev_fake,
        &tree_fake,
        &intent_fake,
        &[],
        std::slice::from_ref(&rev_fake),
        1,
        &packs_fake,
    );
    h.commit_frame(vec![e_pf]).unwrap();
    let app_f = h.sign_approval(
        &h.carol,
        "usr_carol",
        "chg_fake_rev",
        "main",
        &rev_fake,
        &tree_fake,
        Some(&tree2),
        h.clock_ms + 10,
    );
    let lg_f = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, h.alloc_ulid()).unwrap();
    let idem_lf = h.next_id("land_f");
    let mut lf_body = vec![
        CborValue::Text(lg_f.as_str().into()),
        CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Text("main".into()),
            rev2.to_cbor(),
            bp_dig.to_cbor(),
            bp_dig.to_cbor(),
            CborValue::Array(vec![CborValue::Array(vec![
                CborValue::Text("chg_fake_rev".into()),
                app_f,
                rev_fake.to_cbor(),
                rev2.to_cbor(),
                tree_fake.to_cbor(),
                CborValue::Null,
                intent_fake.to_cbor(),
                CborValue::Uint(h.clock_ms + 10),
                CborValue::Bool(true),
            ])]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![packs_fake[0].to_cbor()]),
            CborValue::Null,
            CborValue::Array(vec![
                rev2.to_cbor(),
                CborValue::Array(vec![rev2.to_cbor()]),
                CborValue::Array(vec![]),
                CborValue::Bool(true),
            ]),
        ]),
        CborValue::Text("usr_carol".into()),
        CborValue::Text("usr_carol".into()),
        CborValue::Text(idem_lf.clone()),
        CborValue::Null,
        CborValue::Null,
    ];
    let rh = compute_logged_request_hash(B3, Some("acme"), 17, &lf_body).unwrap();
    lf_body[5] = rh.to_cbor();
    lf_body[6] = h.sign_direct_cauth(
        &h.carol,
        "acme",
        17,
        "usr_carol",
        "usr_carol",
        &idem_lf,
        &rh,
    );
    let err_n58 = h
        .commit_frame(vec![CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Uint(17),
            CborValue::Array(lf_body),
        ])])
        .unwrap_err();
    assert!(
        err_n58.to_string().contains("false revert"),
        "expected N58 false revert rejection, got: {err_n58}"
    );

    // Valid Shape 1 full rollback (restoring a.txt = "v1\n") SUCCEEDS and removes rev2 from BOTH
    // `landed_on_branch` AND `dep_landed_on_branch` via `apply_retract_branch_sets`!
    let (rev_rb, tree_rb, intent_rb, packs_rb) = h.build_revision(
        "chg_rb",
        Some(&rev2),
        &[],
        &f1,
        &[],
        6,
        "usr_bob",
        "usr_bob",
        "thr_rb",
        h.clock_ms + 10,
        &[],
    );
    let e_prb = h.publish_bob(
        "chg_rb",
        &rev_rb,
        &tree_rb,
        &intent_rb,
        &[],
        std::slice::from_ref(&rev_rb),
        1,
        &packs_rb,
    );
    h.commit_frame(vec![e_prb]).unwrap();
    let app_rb = h.sign_approval(
        &h.carol,
        "usr_carol",
        "chg_rb",
        "main",
        &rev_rb,
        &tree_rb,
        Some(&tree2),
        h.clock_ms + 10,
    );
    let lg_rb = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, h.alloc_ulid()).unwrap();
    let idem_lrb = h.next_id("land_rb");
    let mut lrb_body = vec![
        CborValue::Text(lg_rb.as_str().into()),
        CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Text("main".into()),
            rev2.to_cbor(),
            bp_dig.to_cbor(),
            bp_dig.to_cbor(),
            CborValue::Array(vec![CborValue::Array(vec![
                CborValue::Text("chg_rb".into()),
                app_rb,
                rev_rb.to_cbor(),
                rev2.to_cbor(),
                tree_rb.to_cbor(),
                CborValue::Null,
                intent_rb.to_cbor(),
                CborValue::Uint(h.clock_ms + 10),
                CborValue::Bool(true),
            ])]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![packs_rb[0].to_cbor()]),
            CborValue::Null,
            CborValue::Array(vec![
                rev2.to_cbor(),
                CborValue::Array(vec![rev2.to_cbor()]),
                CborValue::Array(vec![]),
                CborValue::Bool(true),
            ]),
        ]),
        CborValue::Text("usr_carol".into()),
        CborValue::Text("usr_carol".into()),
        CborValue::Text(idem_lrb.clone()),
        CborValue::Null,
        CborValue::Null,
    ];
    let rh = compute_logged_request_hash(B3, Some("acme"), 17, &lrb_body).unwrap();
    lrb_body[5] = rh.to_cbor();
    lrb_body[6] = h.sign_direct_cauth(
        &h.carol,
        "acme",
        17,
        "usr_carol",
        "usr_carol",
        &idem_lrb,
        &rh,
    );
    h.commit_frame(vec![CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(17),
        CborValue::Array(lrb_body),
    ])])
    .unwrap();
    assert!(
        !h.state
            .train
            .landed_on_branch
            .get(&("acme".into(), "main".into()))
            .unwrap()
            .contains(&rev2),
        "RetractRecord must remove retracted rev2 from landed_on_branch"
    );
    assert!(
        h.state
            .train
            .dep_landed_on_branch
            .get(&("acme".into(), "main".into()))
            .and_then(|m| m.get("chg_r2"))
            .is_none(),
        "Shape 1 full rollback must remove rev2 from dep_landed_on_branch"
    );

    // N15: Attempt RedactContent on the blob in packs2[0] WITHOUT persisting RetiredWidx -> REJECTED!
    let bad_blob_dig = digest_bytes(B3, b"bad\n");
    let ret_pm = &packs2[0];
    let ret_ref = CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Text(ret_pm.physical_key.clone()),
        CborValue::Uint(ret_pm.pack_kind as u8 as u64),
        CborValue::Uint(ret_pm.hash_alg as u8 as u64),
        ret_pm.widx_digest.to_cbor(),
    ]);
    let rep_dummy_bytes = b"clean-replacement";
    let rep_dummy_dig = digest_bytes(B3, rep_dummy_bytes);
    let rep_seq = h.alloc_ulid();
    let rep_pm = h.store.add_pack(
        &acme,
        PackKind::DataPack,
        rep_seq,
        &[(rep_dummy_dig, MemberKind::WholeBlob, rep_dummy_bytes)],
    );
    let vote_body = CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Array(vec![bad_blob_dig.to_cbor()]),
        CborValue::Array(vec![rep_pm.to_cbor()]),
        CborValue::Array(vec![ret_ref.clone()]),
        CborValue::Uint(0),
    ]);
    let vote = h.alice_admin_cmd(20, vote_body);
    let e_n15 = CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(20),
        CborValue::Array(vec![
            CborValue::Array(vec![bad_blob_dig.to_cbor()]),
            CborValue::Array(vec![rep_pm.to_cbor()]),
            CborValue::Array(vec![ret_ref]),
            CborValue::Uint(0),
            CborValue::Array(vec![vote]),
        ]),
    ]);
    let err_n15 = h.commit_frame(vec![e_n15]).unwrap_err();
    assert!(
        err_n15.to_string().contains("RetiredWidx"),
        "expected N15 RetiredWidx persistence failure, got: {err_n15}"
    );
}

// ============================================================================
// 6. N32: Intra-frame PS-MUT-00 footprint non-interference
// ============================================================================

#[test]
fn repository_creation_conflicts_with_sequences_and_module_events_in_either_order() {
    use CborValue::{Array, Bytes, Null, Text, Uint};
    let mut h = Harness::new();
    let repo = "beta";
    let seed = [41; 32];
    h.seeds.insert(repo.into(), seed);
    let scope = Text(repo.into());
    let create = Array(vec![
        scope.clone(),
        Uint(2),
        Array(vec![h.alice_admin_cmd(
            2,
            Array(vec![scope.clone(), Uint(1), Bytes(seed.to_vec())]),
        )]),
    ]);
    let actor = "usr_alice";
    let mut seq = vec![
        Text("build".into()),
        Uint(1),
        Text(actor.into()),
        Text(actor.into()),
        Text("first-number".into()),
        Null,
        Null,
    ];
    let hash =
        compute_logged_request_hash(B3, Some(repo), 19, &[Uint(0), Array(seq.clone())]).unwrap();
    seq[5] = hash.to_cbor();
    seq[6] = h.sign_direct_cauth(&h.alice, repo, 19, actor, actor, "first-number", &hash);
    let issue = Array(vec![
        scope.clone(),
        Uint(19),
        Array(vec![Uint(0), Array(seq)]),
    ]);
    let module = Array(vec![
        scope,
        Uint(21),
        Array(vec![
            Text("sys.packs".into()),
            Uint(1),
            Text("setup".into()),
            Bytes(vec![]),
            Array(vec![]),
            Array(vec![]),
            Text("initialize".into()),
            Null,
        ]),
    ]);
    for dependent in [&issue, &module] {
        h.assert_rejected_views(repo, &[create.clone(), dependent.clone()], "RepoRoster");
        h.assert_rejected_views(repo, &[dependent.clone(), create.clone()], "RepoRoster");
    }
    h.commit_frame(vec![create]).unwrap();
    h.commit_frame(vec![issue, module]).unwrap();
    assert_eq!(h.state.sequences[&(repo.to_owned(), "build".to_owned())], 1);
}

#[test]
fn reserved_pack_namespace_never_uses_delegated_module_auth() {
    use CborValue::{Array, Bytes, Null, Text, Uint};
    let mut h = Harness::new();
    let holder = MockKeypair::from_label(b"module-holder");
    let auth = h.sign_delegated_cauth(
        &holder,
        42,
        "acme",
        21,
        "agt_bot",
        "usr_bob",
        "thr_bot",
        CapabilityVerb::ModuleMutate.mask(),
        "module-request",
        &digest_bytes(B3, b"module"),
        h.clock_ms,
        h.clock_ms + 50_000,
    );
    let token = auth.as_array().unwrap()[1].as_array().unwrap();
    let event = |name: &str, version: u64, payload: Vec<u8>, delegated: bool| {
        let scope = Text("acme".into());
        let mut body = vec![
            Text(name.into()),
            Uint(version),
            Text("events/one".into()),
            Bytes(payload),
            Array(vec![]),
            Array(vec![]),
            Text("module-request".into()),
        ];
        let signature = if delegated {
            let mut msg = vec![Uint(1), scope.clone()];
            msg.extend_from_slice(&body);
            let sig = holder.sign(domains::MOD_AUTH, &cbor_encode(&Array(msg)).unwrap());
            Array(vec![token[0].clone(), token[1].clone(), sig.to_cbor()])
        } else {
            Null
        };
        body.push(signature);
        Array(vec![scope, Uint(21), Array(body)])
    };
    for invalid in [
        event("sys.packs", 1, vec![], true),
        event("sys.packs", 2, vec![], false),
        event("sys.packs", 1, vec![0x80], false),
    ] {
        h.assert_rejected_views("acme", &[invalid], "sys.packs requires");
    }
    h.assert_rejected_views(
        "acme",
        &[event("tasks", 1, vec![0x80], false)],
        "requires authenticated",
    );
    h.commit_frame(vec![event("tasks", 1, vec![0x80], true)])
        .unwrap();
    h.commit_frame(vec![event("sys.packs", 1, vec![], false)])
        .unwrap();
}

#[test]
fn footprint_non_interference_rejects_conflicting_co_framed_entries_n32() {
    let mut h = Harness::new();
    let files = BTreeMap::from([("f.txt".to_owned(), b"fp-test".to_vec())]);
    let (rev1, tree1, intent1, packs) = h.build_revision(
        "chg_fp",
        None,
        &[],
        &files,
        &[],
        1,
        "usr_bob",
        "usr_bob",
        "thr_fp",
        h.clock_ms + 10,
        &[],
    );
    let e_pub = h.publish_bob(
        "chg_fp",
        &rev1,
        &tree1,
        &intent1,
        &[],
        std::slice::from_ref(&rev1),
        1,
        &packs,
    );
    h.commit_frame(vec![e_pub]).unwrap();

    // Co-frame ApproveRevision(carol) WITH SetAccessGrant revoking carol's Lead role on acme!
    // Must collide on Role(Some("acme"), "usr_carol") in Pass 1 `assert_frame_disjoint` (`N32`)!
    let app = h.sign_approval(
        &h.carol,
        "usr_carol",
        "chg_fp",
        "main",
        &rev1,
        &tree1,
        None,
        h.clock_ms + 10,
    );
    let idem_a = h.next_id("app_fp");
    let mut a_body = vec![app, CborValue::Text(idem_a), CborValue::Null];
    let rh = compute_logged_request_hash(B3, Some("acme"), 12, &a_body).unwrap();
    a_body[2] = rh.to_cbor();
    let e_app = CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(12),
        CborValue::Array(a_body),
    ]);
    let e_revoke_role = CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(7),
        CborValue::Array(vec![h.alice_admin_cmd(
            7,
            CborValue::Array(vec![
                CborValue::Uint(0),
                CborValue::Array(vec![
                    CborValue::Bool(false),
                    CborValue::Text("acme".into()),
                    CborValue::Text("usr_carol".into()),
                    CborValue::Uint(RoleId::Lead as u8 as u64),
                ]),
            ]),
        )]),
    ]);
    let err = h.commit_frame(vec![e_app, e_revoke_role]).unwrap_err();
    assert!(
        err.to_string().contains("ERR_INTRA_FRAME_CONFLICT")
            || err.to_string().contains("conflict")
            || err.to_string().contains("disjoint"),
        "expected N32 footprint conflict rejection, got: {err}"
    );
}

// ============================================================================
// 7. P1 #1: Filtered bundle for repo B created AFTER repo A's withheld frames
// ============================================================================

#[test]
fn filtered_bundle_prescans_seeds_when_target_repo_created_after_withheld_frames() {
    let alice = MockKeypair::from_label(b"late_repo_alice");
    let issuer = MockKeypair::from_label(b"late_repo_iss");
    let node = MockKeypair::from_label(b"late_repo_node");
    let seed_a: [u8; 32] = blake3_xof(b"late_repo_seed_a", 32).try_into().unwrap();
    let seed_b: [u8; 32] = blake3_xof(b"late_repo_seed_b", 32).try_into().unwrap();
    let all_seeds = BTreeMap::from([("repo_a".to_owned(), seed_a), ("repo_b".to_owned(), seed_b)]);
    let repo_a = SegmentId::parse("repo_a").unwrap();
    let repo_b = SegmentId::parse("repo_b").unwrap();

    let admin_cmd = |idem: &str, clk: u64, ctag: u64, cbody: CborValue| -> CborValue {
        let cmd_cbor = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Uint(1),
            CborValue::Text("usr_alice".into()),
            CborValue::Text(idem.into()),
            CborValue::Uint(clk),
            CborValue::Uint(clk + 60_000),
            CborValue::Array(vec![CborValue::Uint(ctag), cbody]),
        ]))
        .unwrap();
        let sig = alice.sign(domains::OP_SIGN, &cmd_cbor);
        CborValue::Array(vec![
            CborValue::Bytes(cmd_cbor),
            alice.kid.to_cbor(),
            sig.to_cbor(),
        ])
    };

    let build_repo_pub = |repo: &SegmentId,
                          chg: &str,
                          ulid_base: u64,
                          clk: u64,
                          file_bytes: &[u8]|
     -> (CborValue, Vec<(CatalogedPackMeta, Vec<u8>)>) {
        let bid = digest_bytes(B3, file_bytes);
        let prose_cbor = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Bytes(vec![0x22; 32]),
            CborValue::Text("goal".into()),
            CborValue::Array(vec![CborValue::Text("ok".into())]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
        ]))
        .unwrap();
        let prose_id = digest_bytes(B3, &prose_cbor);
        let u_data = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, ulid_base).unwrap();
        let (d_bytes, d_foot, d_key, d_widx) = build_raw_pack(
            repo,
            PackKind::DataPack,
            B3,
            &u_data,
            &[
                (bid.clone(), MemberKind::WholeBlob, file_bytes),
                (prose_id.clone(), MemberKind::WholeBlob, &prose_cbor),
            ],
        )
        .unwrap();
        let d_meta = CatalogedPackMeta {
            physical_key: d_key,
            repo_id: repo.clone(),
            pack_digest: Digest::new(B3, d_foot.pack_blake3_32.to_vec()).unwrap(),
            widx_digest: d_widx,
            pack_kind: PackKind::DataPack,
            hash_alg: B3,
            pack_size_bytes: d_bytes.len() as u64,
            entry_count: d_foot.entry_count,
            index_offset: d_foot.index_offset,
            index_len: d_foot.index_len,
        };

        let tree_cbor = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Bool(false),
            CborValue::Bool(false),
            CborValue::Array(vec![CborValue::Array(vec![
                CborValue::Text("hello.txt".into()),
                CborValue::Array(vec![
                    CborValue::Uint(0),
                    CborValue::Array(vec![
                        bid.to_cbor(),
                        bid.to_cbor(),
                        CborValue::Bool(false),
                        CborValue::Bool(false),
                        CborValue::Uint(file_bytes.len() as u64),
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
                    CborValue::Text("hello.txt".into()),
                    CborValue::Array(vec![
                        CborValue::Uint(0),
                        CborValue::Array(vec![
                            bid.to_cbor(),
                            bid.to_cbor(),
                            CborValue::Bool(false),
                            CborValue::Bool(false),
                            CborValue::Uint(file_bytes.len() as u64),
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
                CborValue::Text("usr_alice".into()),
                CborValue::Uint(0),
                CborValue::Text("usr_alice".into()),
                CborValue::Null,
                CborValue::Null,
                CborValue::Text("thr_1".into()),
                CborValue::Null,
                CborValue::Null,
            ]),
            CborValue::Uint(clk),
        ]))
        .unwrap();
        let rev_id = domain_digest(B3, domains::REV, &rev_cbor);
        let u_tree = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, ulid_base + 1).unwrap();
        let (t_bytes, t_foot, t_key, t_widx) = build_raw_pack(
            repo,
            PackKind::TreePack,
            B3,
            &u_tree,
            &[
                (tree_id.clone(), MemberKind::Tree, &tree_cbor),
                (intent_id.clone(), MemberKind::IntentRecord, &intent_cbor),
                (rev_id.clone(), MemberKind::RevisionHeader, &rev_cbor),
            ],
        )
        .unwrap();
        let t_meta = CatalogedPackMeta {
            physical_key: t_key,
            repo_id: repo.clone(),
            pack_digest: Digest::new(B3, t_foot.pack_blake3_32.to_vec()).unwrap(),
            widx_digest: t_widx,
            pack_kind: PackKind::TreePack,
            hash_alg: B3,
            pack_size_bytes: t_bytes.len() as u64,
            entry_count: t_foot.entry_count,
            index_offset: t_foot.index_offset,
            index_len: t_foot.index_len,
        };
        let idem = format!("pub_{chg}");
        let mut p_body = vec![
            CborValue::Text(chg.into()),
            rev_id.to_cbor(),
            tree_id.to_cbor(),
            intent_id.to_cbor(),
            CborValue::Array(vec![]),
            CborValue::Array(vec![rev_id.to_cbor()]),
            CborValue::Uint(1),
            CborValue::Array(vec![d_meta.to_cbor(), t_meta.to_cbor()]),
            CborValue::Text("usr_alice".into()),
            CborValue::Text("usr_alice".into()),
            CborValue::Text(idem.clone()),
            CborValue::Null,
            CborValue::Null,
        ];
        let rh = compute_logged_request_hash(B3, Some(repo.as_str()), 10, &p_body).unwrap();
        p_body[11] = rh.to_cbor();
        let pre = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Text(repo.as_str().into()),
            CborValue::Uint(10),
            CborValue::Text("usr_alice".into()),
            CborValue::Text("usr_alice".into()),
            CborValue::Text(idem),
            rh.to_cbor(),
        ]))
        .unwrap();
        p_body[12] = CborValue::Array(vec![
            CborValue::Uint(0),
            CborValue::Array(vec![
                alice.kid.to_cbor(),
                alice.sign(domains::CALLER_AUTH, &pre).to_cbor(),
            ]),
        ]);
        (
            CborValue::Array(vec![
                CborValue::Text(repo.as_str().into()),
                CborValue::Uint(10),
                CborValue::Array(p_body),
            ]),
            vec![(d_meta, d_bytes), (t_meta, t_bytes)],
        )
    };

    // Frame 0: GenesisBootstrap
    let f0_entries = vec![CborValue::Array(vec![
        CborValue::Null,
        CborValue::Uint(0),
        CborValue::Array(vec![
            CborValue::Text("usr_alice".into()),
            CborValue::Uint(0),
            alice.kid.to_cbor(),
            alice.vk.to_cbor(),
            CborValue::Text("iss_main".into()),
            issuer.kid.to_cbor(),
            issuer.vk.to_cbor(),
            CborValue::Text("node_primary".into()),
            node.kid.to_cbor(),
            node.vk.to_cbor(),
        ]),
    ])];
    // Frame 1: CreateRepository(repo_a) ONLY
    let f1_entries = vec![CborValue::Array(vec![
        CborValue::Text("repo_a".into()),
        CborValue::Uint(2),
        CborValue::Array(vec![admin_cmd(
            "cr_a",
            1_010,
            2,
            CborValue::Array(vec![
                CborValue::Text("repo_a".into()),
                CborValue::Uint(1),
                CborValue::Bytes(seed_a.to_vec()),
            ]),
        )]),
    ])];
    // Frame 2: PublishRevision on repo_a (WITHHELD in repo_b's filtered bundle BEFORE repo_b exists!)
    let (e_pub_a, _packs_a) = build_repo_pub(&repo_a, "chg_a1", 1, 1_020, b"repo-a-secret\n");
    let f2_entries = vec![e_pub_a];
    // Frame 3: CreateRepository(repo_b) AFTER repo_a already had withheld activity!
    let f3_entries = vec![CborValue::Array(vec![
        CborValue::Text("repo_b".into()),
        CborValue::Uint(2),
        CborValue::Array(vec![admin_cmd(
            "cr_b",
            1_030,
            2,
            CborValue::Array(vec![
                CborValue::Text("repo_b".into()),
                CborValue::Uint(1),
                CborValue::Bytes(seed_b.to_vec()),
            ]),
        )]),
    ])];
    // Frame 4: PublishRevision on repo_b
    let (e_pub_b, mut packs_b) = build_repo_pub(&repo_b, "chg_b1", 10, 1_040, b"repo-b-data\n");
    let f4_entries = vec![e_pub_b];

    let all_frames = [
        (0u64, 1_000u64, f0_entries),
        (1, 1_010, f1_entries),
        (2, 1_020, f2_entries),
        (3, 1_030, f3_entries),
        (4, 1_040, f4_entries),
    ];

    let mut encode_bundle_for_b = |forge_frame2_as_repo_b: bool| -> (Vec<u8>, Digest, Digest) {
        let mut prev: Option<Digest> = None;
        let mut genesis_dig: Option<Digest> = None;
        let mut proj_frames = Vec::new();
        for (ord, clk, entries) in &all_frames {
            let mut leaves = Vec::new();
            let mut slots = Vec::new();
            for (i, e) in entries.iter().enumerate() {
                let (mut stag, bdig, mut leaf) =
                    compute_disclosed_entry_commitments(B3, *ord, i as u16, e, &all_seeds).unwrap();
                let scope = e.as_array().unwrap()[0].as_text().ok();
                let disclose = scope.is_none() || scope == Some("repo_b");
                if *ord == 2 && forge_frame2_as_repo_b {
                    stag =
                        wvn_kernel::scope_tag_repo(B3, &seed_b, *ord, i as u16, "repo_b").unwrap();
                    leaf = wvn_kernel::entry_leaf(B3, i as u16, &stag, &bdig).unwrap();
                }
                leaves.push(leaf);
                if disclose {
                    slots.push(CborValue::Array(vec![CborValue::Uint(0), e.clone()]));
                } else {
                    slots.push(CborValue::Array(vec![
                        CborValue::Uint(1),
                        CborValue::Array(vec![stag.to_cbor(), bdig.to_cbor()]),
                    ]));
                }
            }
            let hdr = FrameHeader {
                ordinal: BoundedSqlInt::new(*ord).unwrap(),
                prev_frame_digest: prev.clone(),
                writer_epoch: PositiveSqlInt::ONE,
                writer_node_id: SegmentId::parse("node_primary").unwrap(),
                journal_clock_ms: BoundedSqlInt::new(*clk).unwrap(),
                entry_count: entries.len() as u16,
                entries_root: compute_entries_root(B3, &leaves).unwrap(),
            };
            let hdr_cbor = hdr.encode_canonical().unwrap();
            let fdig = hdr.frame_digest().unwrap();
            if *ord == 0 {
                genesis_dig = Some(fdig.clone());
            }
            let sig = node.sign(domains::JFRAME_SIG, &hdr_cbor);
            proj_frames.push(
                cbor_encode(&CborValue::Array(vec![
                    CborValue::Bytes(hdr_cbor),
                    node.kid.to_cbor(),
                    sig.to_cbor(),
                    CborValue::Array(slots),
                ]))
                .unwrap(),
            );
            prev = Some(fdig);
        }
        let tip = prev.unwrap();
        let g = genesis_dig.unwrap();

        packs_b.sort_by(|a, b| a.0.physical_key.cmp(&b.0.physical_key));
        let p_cbor: Vec<CborValue> = packs_b.iter().map(|(m, _)| m.to_cbor()).collect();
        let pages = partition_bundle_meta_pages(&p_cbor, &[], &[], B3).unwrap();
        let mut page_digs = Vec::new();
        let mut page_cbors = Vec::new();
        for (raw, pdig) in pages {
            page_digs.push(pdig.to_cbor());
            page_cbors.push(raw);
        }
        let bundle_id = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, 999).unwrap();
        let manifest_cbor = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Text(bundle_id.as_str().into()),
            CborValue::Text("repo_b".into()),
            CborValue::Uint(1_040),
            CborValue::Uint(all_frames.len() as u64),
            tip.to_cbor(),
            CborValue::Uint(p_cbor.len() as u64),
            CborValue::Uint(0),
            CborValue::Uint(0),
            CborValue::Array(page_digs),
        ]))
        .unwrap();
        let msig = alice.sign(domains::BUNDLE, &manifest_cbor);
        let sm_cbor = cbor_encode(&CborValue::Array(vec![
            CborValue::Bytes(manifest_cbor),
            alice.kid.to_cbor(),
            msig.to_cbor(),
        ]))
        .unwrap();

        let mut out = Vec::new();
        out.extend_from_slice(b"WVNBNDL1");
        out.extend_from_slice(&(sm_cbor.len() as u32).to_be_bytes());
        out.extend_from_slice(&sm_cbor);
        for p in &page_cbors {
            out.extend_from_slice(&(p.len() as u32).to_be_bytes());
            out.extend_from_slice(p);
        }
        for f in &proj_frames {
            out.extend_from_slice(&(f.len() as u32).to_be_bytes());
            out.extend_from_slice(f);
        }
        for (m, b) in &packs_b {
            out.extend_from_slice(&(m.physical_key.len() as u32).to_be_bytes());
            out.extend_from_slice(m.physical_key.as_bytes());
            out.extend_from_slice(&(b.len() as u64).to_be_bytes());
            out.extend_from_slice(b);
        }
        (out, g, tip)
    };

    // Valid filtered bundle for repo_b where withheld repo_a frame precedes CreateRepository(repo_b):
    let (valid_bndl, g_dig, tip_dig) = encode_bundle_for_b(false);
    let rep = verify_portable_bundle_reader(
        Cursor::new(&valid_bndl),
        &g_dig,
        Some(&tip_dig),
        &MockPqcVerifier,
        None,
    )
    .expect("valid filtered bundle for later-created repo_b MUST verify");
    assert_eq!(rep.journal_len, 5);
    assert_eq!(rep.verified_packs, 2);
    assert!(rep.state.repos.contains("repo_b"));

    // Forged non-omission violation on frame 2 (withholding a repo_b-tagged slot BEFORE repo_b existed):
    let (forged_bndl, fg_dig, ftip_dig) = encode_bundle_for_b(true);
    let err = verify_portable_bundle_reader(
        Cursor::new(&forged_bndl),
        &fg_dig,
        Some(&ftip_dig),
        &MockPqcVerifier,
        None,
    )
    .unwrap_err();
    assert!(
        err.to_string().contains("withheld")
            || err.to_string().contains("omission")
            || err.to_string().contains("scope_tag")
            || err.to_string().contains("repo_b"),
        "expected non-omission rejection, got: {err}"
    );
}

// ============================================================================
// 8. P1 #2: ConsolidatePacks closure & registration-time redaction rejection
// ============================================================================

// These rewrite fixtures start at a cut where earlier publications
// and landings have met both thresholds.
fn permit_fixture_seed(h: &mut Harness) {
    h.state
        .seed_volumes
        .insert("acme".into(), wvn_kernel::replay::SeedVolume::THRESHOLD);
}

fn pack_event(
    h: &mut Harness,
    key: &str,
    added: Vec<CborValue>,
    retired: Vec<CborValue>,
) -> CborValue {
    use CborValue::{Array, Bytes, Null, Text, Uint};
    Array(vec![
        Text("acme".into()),
        Uint(21),
        Array(vec![
            Text("sys.packs".into()),
            Uint(1),
            Text(key.into()),
            Bytes(vec![]),
            Array(added),
            Array(retired),
            Text(h.next_id("cons")),
            Null,
        ]),
    ])
}

#[test]
fn seed_volume_is_per_repo_transactional_and_does_not_count_seeds() {
    use wvn_kernel::replay::SeedVolume;
    let mut h = Harness::new();
    let repo = SegmentId::parse("acme").unwrap();
    let mut seed = |name| {
        let seq = h.alloc_ulid();
        let data = b"fixture";
        let meta = h.store.add_pack(
            &repo,
            PackKind::DataPack,
            seq,
            &[(digest_bytes(B3, data), MemberKind::WholeBlob, data)],
        );
        pack_event(&mut h, name, vec![meta.to_cbor()], vec![])
    };
    let first = seed("first");
    let second = seed("second");
    h.state
        .seed_volumes
        .insert("other".into(), SeedVolume::THRESHOLD);
    let reason = "SeedPack requires";
    h.assert_rejected_views("acme", std::slice::from_ref(&first), reason);
    for (landings, l0_bytes) in [(99, 64 << 20), (100, (64 << 20) - 1)] {
        h.state
            .seed_volumes
            .insert("acme".into(), SeedVolume { landings, l0_bytes });
        h.assert_rejected_views("acme", std::slice::from_ref(&first), reason);
    }
    permit_fixture_seed(&mut h);
    h.assert_rejected_views("acme", &[first.clone(), second.clone()], reason);
    h.commit_frame(vec![first]).unwrap();
    assert!(!h.state.seed_volumes.contains_key("acme"));
    assert_eq!(h.state.seed_volumes["other"], SeedVolume::THRESHOLD);
    h.assert_rejected_views("acme", &[second], reason);
}

#[test]
fn sibling_publication_counts_only_toward_the_following_seed() {
    use wvn_kernel::replay::SeedVolume;
    let mut h = Harness::new();
    let files = BTreeMap::from([("readme".to_owned(), b"fresh".to_vec())]);
    let (rev, tree, intent, packs) = h.build_revision(
        "write",
        None,
        &[],
        &files,
        &[],
        1,
        "usr_bob",
        "usr_bob",
        "thr_write",
        h.clock_ms + 10,
        &[],
    );
    let publication = h.publish_bob(
        "write",
        &rev,
        &tree,
        &intent,
        &[],
        std::slice::from_ref(&rev),
        1,
        &packs,
    );
    let seq = h.alloc_ulid();
    let data = b"seed";
    let extra = h.store.add_pack(
        &SegmentId::parse("acme").unwrap(),
        PackKind::DataPack,
        seq,
        &[(digest_bytes(B3, data), MemberKind::WholeBlob, data)],
    );
    let seed = pack_event(&mut h, "seed", vec![extra.to_cbor()], vec![]);
    let mut almost = SeedVolume::THRESHOLD;
    almost.l0_bytes -= 1;
    h.state.seed_volumes.insert("acme".into(), almost);
    let mut entries = vec![seed, publication];
    for _ in 0..2 {
        h.assert_rejected_views("acme", &entries, "SeedPack requires");
        entries.reverse();
    }
    permit_fixture_seed(&mut h);
    let before = h.state.clone();
    let clock = h.clock_ms;
    for _ in 0..2 {
        h.state = before.clone();
        h.clock_ms = clock;
        h.commit_frame(entries.clone()).unwrap();
        assert_eq!(
            h.state.seed_volumes["acme"],
            SeedVolume {
                landings: 0,
                l0_bytes: packs.iter().map(|p| p.pack_size_bytes).sum(),
            }
        );
        entries.reverse();
    }
}

#[test]
fn retirement_at_the_read_ordinal_cannot_supply_a_publication() {
    let mut h = Harness::new();
    let payload = b"original";
    let files = BTreeMap::from([("readme".to_owned(), payload.to_vec())]);
    let (rev, tree, intent, packs) = h.build_revision(
        "read",
        None,
        &[],
        &files,
        &[],
        1,
        "usr_bob",
        "usr_bob",
        "thr_read",
        h.clock_ms + 10,
        &[],
    );
    let old = &packs[0];
    permit_fixture_seed(&mut h);
    let add = pack_event(&mut h, "original", vec![old.to_cbor()], vec![]);
    h.commit_frame(vec![add]).unwrap();
    let read = h.publish_bob(
        "read",
        &rev,
        &tree,
        &intent,
        &[],
        std::slice::from_ref(&rev),
        1,
        &packs[1..],
    );
    let ordinal = h.state.journal_len();
    let (repo, original) = h.store.packs.remove(&old.physical_key).unwrap();
    let members: Vec<_> = original
        .iter()
        .map(|((id, kind), bytes)| {
            (
                Digest::new(B3, id.clone()).unwrap(),
                *kind,
                bytes.as_slice(),
            )
        })
        .collect();
    h.store.retired.insert(
        old.physical_key.clone(),
        (repo, ordinal, original.keys().cloned().collect()),
    );
    let seq = h.alloc_ulid();
    let (copy, copy_bytes, index) =
        h.store
            .add_pack_with_raw(&old.repo_id, PackKind::DataPack, seq, &members);
    assert_eq!(copy.widx_digest, old.widx_digest);
    let seq = h.alloc_ulid();
    let (archive, archive_bytes, _) = h.store.add_pack_with_raw(
        &old.repo_id,
        PackKind::TreePack,
        seq,
        &[(old.widx_digest.clone(), MemberKind::RetiredWidx, &index)],
    );
    let retired = wvn_cas::RetiredPackRef {
        repo_id: old.repo_id.clone(),
        physical_key: old.physical_key.clone(),
        pack_kind: old.pack_kind,
        hash_alg: old.hash_alg,
        widx_digest: old.widx_digest.clone(),
    };
    let rewrite = pack_event(
        &mut h,
        "rewrite",
        vec![copy.to_cbor(), archive.to_cbor()],
        vec![retired.to_cbor()],
    );
    h.assert_rejected_views(
        "acme",
        &[read.clone(), rewrite.clone()],
        "missing .widx closure",
    );
    h.assert_rejected_views(
        "acme",
        &[rewrite.clone(), read.clone()],
        "missing .widx closure",
    );

    // The identical publication is valid if the rewrite happens one frame later.
    h.store.retired.get_mut(&old.physical_key).unwrap().1 = ordinal + 1;
    h.commit_frame(vec![read]).unwrap();
    let volume = h.state.seed_volumes["acme"];
    assert_eq!(
        volume.l0_bytes,
        packs[1..].iter().map(|p| p.pack_size_bytes).sum::<u64>()
    );
    assert_eq!(volume.landings, 0);
    h.commit_frame(vec![rewrite]).unwrap();
    assert_eq!(h.state.seed_volumes["acme"], volume);

    // Independently check the production disk index, including byte resolution
    // from a surviving copy which is itself outside the original cut.
    let dir = std::env::temp_dir().join(format!("wvn-retirement-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    std::fs::write(dir.join("copy"), copy_bytes).unwrap();
    std::fs::write(dir.join("archive"), archive_bytes).unwrap();
    let paths = BTreeMap::from([
        (copy.physical_key.clone(), dir.join("copy")),
        (archive.physical_key.clone(), dir.join("archive")),
    ]);
    let replacement = [copy.physical_key.clone()];
    let store = wvn_verify::HistoricalPackStore::build_and_verify(
        &[copy, archive],
        &paths,
        &[retired],
        &h.state.retired_at_ordinal,
        BTreeMap::new(),
        BTreeMap::new(),
        None,
    )
    .unwrap();
    let keys = BTreeSet::from([old.physical_key.clone()]);
    let original_cut = PackCut::from_key_set(&keys);
    let current = PackCut::from_active_map(h.state.active_packs.get("acme"));
    let id = digest_bytes(B3, payload);
    for (at, cut, allowed) in [
        (ordinal, original_cut, true),
        (ordinal + 1, original_cut, false),
        (ordinal + 2, original_cut, false),
        // The retiring entry can see its own replacement. Later readers
        // can use the replacement directly from the live catalog.
        (ordinal + 1, original_cut.with_extra(&replacement), true),
        (ordinal + 2, current, true),
    ] {
        let kind = MemberKind::WholeBlob;
        assert_eq!(
            store.member_in_cut("acme", id.bytes(), kind, at, &cut),
            allowed
        );
        let bytes = store.resolve_member("acme", id.bytes(), kind, at, &cut, false, false);
        if allowed {
            assert_eq!(bytes.unwrap().as_deref(), Some(payload.as_slice()));
        } else {
            assert!(
                bytes
                    .unwrap_err()
                    .to_string()
                    .contains("missing .widx closure")
            );
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn concurrent_rewrites_cannot_retire_each_others_only_surviving_copy() {
    let mut h = Harness::new();
    let repo = SegmentId::parse("acme").unwrap();
    let payload = b"shared";
    let members = [(
        digest_bytes(B3, payload),
        MemberKind::WholeBlob,
        payload.as_slice(),
    )];
    let mut originals = Vec::new();
    let mut rewrites = Vec::new();
    for key in ["first", "second"] {
        let old_seq = h.alloc_ulid();
        let (old, _, widx) =
            h.store
                .add_pack_with_raw(&repo, PackKind::DataPack, old_seq, &members);
        originals.push(old.to_cbor());
        let seq = h.alloc_ulid();
        let archive = h.store.add_pack(
            &repo,
            PackKind::TreePack,
            seq,
            &[(old.widx_digest.clone(), MemberKind::RetiredWidx, &widx)],
        );
        let retired = wvn_cas::RetiredPackRef {
            repo_id: repo.clone(),
            physical_key: old.physical_key,
            pack_kind: old.pack_kind,
            hash_alg: old.hash_alg,
            widx_digest: old.widx_digest,
        };
        rewrites.push(pack_event(
            &mut h,
            key,
            vec![archive.to_cbor()],
            vec![retired.to_cbor()],
        ));
    }
    permit_fixture_seed(&mut h);
    let register = pack_event(&mut h, "initial", originals, vec![]);
    h.commit_frame(vec![register]).unwrap();
    let before = h.state.clone();
    for _ in 0..2 {
        let err = h.commit_frame(rewrites.clone()).unwrap_err();
        assert!(
            err.to_string().contains("dropped live non-redacted member"),
            "{err}"
        );
        assert_eq!(h.state, before);
        rewrites.reverse();
    }
    // A replacement in an earlier frame is visible to both rewrites.
    let seq = h.alloc_ulid();
    let replacement = h.store.add_pack(&repo, PackKind::DataPack, seq, &members);
    permit_fixture_seed(&mut h);
    let add = pack_event(&mut h, "replace", vec![replacement.to_cbor()], vec![]);
    h.commit_frame(vec![add]).unwrap();
    h.commit_frame(rewrites).unwrap();
    assert_eq!(h.state.storage_epoch.get(), 3);
}

#[test]
fn consolidate_packs_enforces_closure_and_registration_rejects_redacted_reintroduction() {
    let mut h = Harness::new();
    let acme = SegmentId::parse("acme").unwrap();

    // Add a DataPack holding two distinct blobs (keep1, keep2) via sys.packs ModuleEvent.
    let b1 = b"live-blob-one-keep1";
    let b2 = b"live-blob-two-keep2";
    let d1 = digest_bytes(B3, b1);
    let d2 = digest_bytes(B3, b2);
    let seq_old = h.alloc_ulid();
    let (p_old, _p_old_raw, p_old_widx) = h.store.add_pack_with_raw(
        &acme,
        PackKind::DataPack,
        seq_old,
        &[
            (d1.clone(), MemberKind::WholeBlob, b1),
            (d2.clone(), MemberKind::WholeBlob, b2),
        ],
    );
    // Initial pack registration via sys.packs.
    permit_fixture_seed(&mut h);
    let e_init = pack_event(&mut h, "consolidate", vec![p_old.to_cbor()], vec![]);
    let first_ordinal = h.state.journal_len();
    h.commit_frame(vec![e_init]).unwrap();
    let event_key = (
        Some("acme".to_owned()),
        "sys.packs".to_owned(),
        "consolidate".to_owned(),
    );
    assert_eq!(h.state.module_events[&event_key][0].ordinal, first_ordinal);
    assert_eq!(h.state.storage_epoch.get(), 1);

    let ret_old_ref = CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Text(p_old.physical_key.clone()),
        CborValue::Uint(p_old.pack_kind as u8 as u64),
        CborValue::Uint(p_old.hash_alg as u8 as u64),
        p_old.widx_digest.to_cbor(),
    ]);
    let widx_tree_seq = h.alloc_ulid();
    let widx_tree_pm = h.store.add_pack(
        &acme,
        PackKind::TreePack,
        widx_tree_seq,
        &[(
            p_old.widx_digest.clone(),
            MemberKind::RetiredWidx,
            &p_old_widx,
        )],
    );

    // Negative 8a: ConsolidatePacks DROPS live member b2 (even with RetiredWidx persisted) -> REJECTED!
    let drop_seq = h.alloc_ulid();
    let p_drop = h.store.add_pack(
        &acme,
        PackKind::DataPack,
        drop_seq,
        &[(d1.clone(), MemberKind::WholeBlob, b1)],
    );
    let e_drop = pack_event(
        &mut h,
        "consolidate",
        vec![p_drop.to_cbor(), widx_tree_pm.to_cbor()],
        vec![ret_old_ref.clone()],
    );
    // A sibling supplies exactly the missing member under a distinct module
    // key. Neither slot order makes it part of the consolidation's cut.
    let seq = h.alloc_ulid();
    let sibling_pm = h.store.add_pack(
        &acme,
        PackKind::DataPack,
        seq,
        &[(d2.clone(), MemberKind::WholeBlob, b2)],
    );
    permit_fixture_seed(&mut h);
    let sibling = pack_event(&mut h, "other", vec![sibling_pm.to_cbor()], vec![]);
    let before = h.state.clone();
    for frame in [
        vec![sibling.clone(), e_drop.clone()],
        vec![e_drop.clone(), sibling.clone()],
    ] {
        let err = h.commit_frame(frame).unwrap_err();
        assert!(
            err.to_string().contains("dropped live non-redacted member"),
            "{err}"
        );
        assert_eq!(h.state, before);
    }

    let err_drop = h.commit_frame(vec![e_drop]).unwrap_err();
    assert!(
        err_drop.to_string().contains("ConsolidatePacks")
            && err_drop.to_string().contains("dropped"),
        "expected ConsolidatePacks dropped-member rejection, got: {err_drop}"
    );

    // Negative 8b: ConsolidatePacks preserves b1 + b2 WITHOUT RetiredWidx (kind=16) -> REJECTED!
    let nowidx_seq = h.alloc_ulid();
    let p_nowidx = h.store.add_pack(
        &acme,
        PackKind::DataPack,
        nowidx_seq,
        &[
            (d1.clone(), MemberKind::WholeBlob, b1),
            (d2.clone(), MemberKind::WholeBlob, b2),
        ],
    );
    let e_nowidx = pack_event(
        &mut h,
        "consolidate",
        vec![p_nowidx.to_cbor()],
        vec![ret_old_ref.clone()],
    );
    let err_nowidx = h.commit_frame(vec![e_nowidx]).unwrap_err();
    assert!(
        err_nowidx.to_string().contains("RetiredWidx"),
        "expected ConsolidatePacks missing RetiredWidx rejection, got: {err_nowidx}"
    );

    // Positive 8c: Valid ConsolidatePacks preserving b1 + b2 AND persisting RetiredWidx -> ACCEPTED!
    let cons_seq = h.alloc_ulid();
    let (p_cons, _p_cons_raw, p_cons_widx) = h.store.add_pack_with_raw(
        &acme,
        PackKind::DataPack,
        cons_seq,
        &[
            (d1.clone(), MemberKind::WholeBlob, b1),
            (d2.clone(), MemberKind::WholeBlob, b2),
        ],
    );
    let widx_tree2_seq = h.alloc_ulid();
    let widx_tree2_pm = h.store.add_pack(
        &acme,
        PackKind::TreePack,
        widx_tree2_seq,
        &[(
            p_old.widx_digest.clone(),
            MemberKind::RetiredWidx,
            &p_old_widx,
        )],
    );
    let e_ok = pack_event(
        &mut h,
        "consolidate",
        vec![p_cons.to_cbor(), widx_tree2_pm.to_cbor()],
        vec![ret_old_ref],
    );
    h.commit_frame(vec![e_ok]).unwrap();
    assert_eq!(h.state.module_events[&event_key].len(), 2);
    assert_eq!(h.state.storage_epoch.get(), 2);

    // Positive 8d: Valid RedactContent erasing b1 (retiring p_cons, keeping b2 + RetiredWidx).
    let ret_cons_ref = CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Text(p_cons.physical_key.clone()),
        CborValue::Uint(p_cons.pack_kind as u8 as u64),
        CborValue::Uint(p_cons.hash_alg as u8 as u64),
        p_cons.widx_digest.to_cbor(),
    ]);
    let rep_clean_seq = h.alloc_ulid();
    let rep_clean_pm = h.store.add_pack(
        &acme,
        PackKind::DataPack,
        rep_clean_seq,
        &[(d2.clone(), MemberKind::WholeBlob, b2)],
    );
    let rep_widx_seq = h.alloc_ulid();
    let rep_widx_pm = h.store.add_pack(
        &acme,
        PackKind::TreePack,
        rep_widx_seq,
        &[(
            p_cons.widx_digest.clone(),
            MemberKind::RetiredWidx,
            &p_cons_widx,
        )],
    );
    let vote_body = CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Array(vec![d1.to_cbor()]),
        CborValue::Array(vec![rep_clean_pm.to_cbor(), rep_widx_pm.to_cbor()]),
        CborValue::Array(vec![ret_cons_ref.clone()]),
        CborValue::Uint(0),
    ]);
    let vote = h.alice_admin_cmd(20, vote_body);
    let e_red = CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(20),
        CborValue::Array(vec![
            CborValue::Array(vec![d1.to_cbor()]),
            CborValue::Array(vec![rep_clean_pm.to_cbor(), rep_widx_pm.to_cbor()]),
            CborValue::Array(vec![ret_cons_ref]),
            CborValue::Uint(0),
            CborValue::Array(vec![vote]),
        ]),
    ]);
    h.commit_frame(vec![e_red]).unwrap();
    assert!(h.state.live_redacted_by_repo["acme"].contains(d1.bytes()));

    // Negative 8e: Attempting to register a NEW pack containing previously redacted b1 -> REJECTED!
    let reintro_seq = h.alloc_ulid();
    let p_reintro = h.store.add_pack(
        &acme,
        PackKind::DataPack,
        reintro_seq,
        &[(d1.clone(), MemberKind::WholeBlob, b1)],
    );
    permit_fixture_seed(&mut h);
    let e_reintro = pack_event(&mut h, "consolidate", vec![p_reintro.to_cbor()], vec![]);
    let err_reintro = h.commit_frame(vec![e_reintro]).unwrap_err();
    assert!(
        err_reintro
            .to_string()
            .contains("ERR_REDACTED_CONTENT_REINTRODUCED"),
        "expected ERR_REDACTED_CONTENT_REINTRODUCED on pack registration, got: {err_reintro}"
    );
}

// ============================================================================
// 9. P1 #3: Exact bit-for-bit UndoLog rollback for WithdrawApprovals on queued Change
// ============================================================================

#[test]
fn withdraw_approvals_on_queued_change_rolls_back_bit_for_bit_on_frame_failure() {
    let mut h = Harness::new();
    let f1 = BTreeMap::from([("x.txt".to_owned(), b"hello\n".to_vec())]);
    let (rev1, tree1, intent1, packs1) = h.build_revision(
        "chg_rb",
        None,
        &[],
        &f1,
        &[],
        1,
        "usr_bob",
        "usr_bob",
        "thr_rb",
        h.clock_ms + 10,
        &[],
    );
    let e_pub = h.publish_bob(
        "chg_rb",
        &rev1,
        &tree1,
        &intent1,
        &[],
        std::slice::from_ref(&rev1),
        1,
        &packs1,
    );
    h.commit_frame(vec![e_pub]).unwrap();

    // Approve & Enqueue chg_rb on main so queue_entries has ("acme", "main", "chg_rb") and
    // auto_enq_blocked does NOT contain it.
    let app = h.sign_approval(
        &h.carol,
        "usr_carol",
        "chg_rb",
        "main",
        &rev1,
        &tree1,
        None,
        h.clock_ms + 10,
    );
    let idem_a = h.next_id("app_rb");
    let mut a_body = vec![app, CborValue::Text(idem_a), CborValue::Null];
    let rh_a = compute_logged_request_hash(B3, Some("acme"), 12, &a_body).unwrap();
    a_body[2] = rh_a.to_cbor();
    h.commit_frame(vec![CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(12),
        CborValue::Array(a_body),
    ])])
    .unwrap();

    let idem_q = h.next_id("enq_rb");
    let mut q_body = vec![
        CborValue::Array(vec![
            CborValue::Uint(0),
            CborValue::Array(vec![
                CborValue::Uint(1),
                CborValue::Text("main".into()),
                CborValue::Text("chg_rb".into()),
                rev1.to_cbor(),
                CborValue::Null,
                CborValue::Null,
            ]),
        ]),
        CborValue::Text("usr_carol".into()),
        CborValue::Text("usr_carol".into()),
        CborValue::Text(idem_q.clone()),
        CborValue::Null,
        CborValue::Null,
    ];
    let rh_q = compute_logged_request_hash(B3, Some("acme"), 16, &q_body).unwrap();
    q_body[4] = rh_q.to_cbor();
    q_body[5] = h.sign_direct_cauth(
        &h.carol,
        "acme",
        16,
        "usr_carol",
        "usr_carol",
        &idem_q,
        &rh_q,
    );
    h.commit_frame(vec![CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(16),
        CborValue::Array(q_body),
    ])])
    .unwrap();

    let qkey = ("acme".to_owned(), "main".to_owned(), "chg_rb".to_owned());
    assert!(h.state.train.queue_entries.contains_key(&qkey));
    assert!(!h.state.train.auto_enq_blocked.contains(&qkey));

    // Snapshot ENTIRE JournalReplayState before a frame containing:
    //  Entry 0: valid ChangeLifecycle::WithdrawApprovals(chg_rb) -> removes queue entry & inserts auto_enq_blocked!
    //  Entry 1: disjoint SequenceEvent::AllocateSequence with a BAD signature -> fails mid-frame!
    let pre_state = h.state.clone();

    let idem_w = h.next_id("wd_rb");
    let mut w_body = vec![
        CborValue::Text("chg_rb".into()),
        CborValue::Uint(2), // WithdrawApprovals
        CborValue::Text("usr_carol".into()),
        CborValue::Text("usr_carol".into()),
        CborValue::Text(idem_w.clone()),
        CborValue::Null,
        CborValue::Null,
    ];
    let rh_w = compute_logged_request_hash(B3, Some("acme"), 11, &w_body).unwrap();
    w_body[5] = rh_w.to_cbor();
    w_body[6] = h.sign_direct_cauth(
        &h.carol,
        "acme",
        11,
        "usr_carol",
        "usr_carol",
        &idem_w,
        &rh_w,
    );
    let e_withdraw = CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(11),
        CborValue::Array(w_body),
    ]);

    let idem_s = h.next_id("seq_bad");
    let mut seq_sub = vec![
        CborValue::Text("build_num".into()),
        CborValue::Uint(99), // Out-of-sequence (expected 1) -> guaranteed Pass 2 failure!
        CborValue::Text("usr_alice".into()),
        CborValue::Text("usr_alice".into()),
        CborValue::Text(idem_s.clone()),
        CborValue::Null,
        CborValue::Null,
    ];
    let seq_body_for_hash = vec![CborValue::Uint(0), CborValue::Array(seq_sub.clone())];
    let rh_s = compute_logged_request_hash(B3, Some("acme"), 19, &seq_body_for_hash).unwrap();
    seq_sub[5] = rh_s.to_cbor();
    seq_sub[6] = h.sign_direct_cauth(
        &h.alice,
        "acme",
        19,
        "usr_alice",
        "usr_alice",
        &idem_s,
        &rh_s,
    );
    let e_bad_seq = CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(19),
        CborValue::Array(vec![CborValue::Uint(0), CborValue::Array(seq_sub)]),
    ]);

    assert!(
        h.commit_frame(vec![e_withdraw, e_bad_seq]).is_err(),
        "second entry must fail mid-frame"
    );
    assert_eq!(
        h.state, pre_state,
        "failed frame MUST roll back JournalReplayState bit-for-bit (including auto_enq_blocked!)"
    );
}

// ============================================================================
// 10. P1 #4: Empty-check release enters PendingChecks and requires explicit promotion
// ============================================================================

#[test]
fn empty_check_release_starts_pending_and_requires_explicit_promotion() {
    let mut h = Harness::new();
    let acme = SegmentId::parse("acme").unwrap();

    // Build CheckSpec + EnvFingerprint for track "empty_track" whose required_release_checks == [].
    let cspec_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Text("build:app".into()),
        CborValue::Array(vec![CborValue::Text("build".into())]),
        CborValue::Bool(false),
        CborValue::Bool(false),
        CborValue::Bool(true),
        CborValue::Bool(true),
        CborValue::Map(vec![]),
        CborValue::Array(vec![]),
        CborValue::Null,
        CborValue::Uint(0),
    ]))
    .unwrap();
    let cspec_id = domain_digest(B3, domains::CHECK_SPEC, &cspec_cbor);
    let img_dig = digest_bytes(B3, b"img:emptytrack");
    let run_dig = digest_bytes(B3, b"runner:emptytrack");
    let efp_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Array(vec![CborValue::Text("build".into())]),
        CborValue::Null,
        img_dig.to_cbor(),
        run_dig.to_cbor(),
        CborValue::Array(vec![]),
    ]))
    .unwrap();
    let efp_id = domain_digest(B3, domains::ENV_FP, &efp_cbor);

    let pol_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Array(vec![CborValue::Uint(0)]),
        CborValue::Uint(1),
        CborValue::Array(vec![]),
        CborValue::Array(vec![]),
        CborValue::Map(vec![(
            CborValue::Text("build:app".into()),
            CborValue::Array(vec![
                cspec_id.to_cbor(),
                CborValue::Text("linux-x86_64".into()),
                CborValue::Uint(1),
                CborValue::Array(vec![CborValue::Text("default".into())]),
                CborValue::Array(vec![efp_id.to_cbor()]),
                CborValue::Null,
                CborValue::Null,
            ]),
        )]),
        CborValue::Map(vec![]),
        CborValue::Map(vec![(
            CborValue::Text("main".into()),
            CborValue::Array(vec![
                CborValue::Bool(true),
                CborValue::Bool(true),
                CborValue::Uint(8),
                CborValue::Uint(1),
                CborValue::Uint(0),
                CborValue::Array(vec![
                    CborValue::Uint(0),
                    CborValue::Uint(1),
                    CborValue::Uint(2),
                    CborValue::Uint(3),
                ]),
                CborValue::Bool(false),
                CborValue::Bool(false),
                CborValue::Array(vec![]),
                CborValue::Array(vec![]),
                CborValue::Array(vec![]),
            ]),
        )]),
        CborValue::Map(vec![(
            CborValue::Text("empty_track".into()),
            CborValue::Array(vec![
                CborValue::Array(vec![CborValue::Text("main".into())]),
                CborValue::Text("build:app".into()),
                CborValue::Array(vec![]), // required_release_checks == []!
                CborValue::Uint(0),
            ]),
        )]),
        CborValue::Array(vec![]),
        CborValue::Array(vec![]),
    ]))
    .unwrap();
    let pol_dig = domain_digest(B3, domains::POLICY, &pol_cbor);

    let f1 = BTreeMap::from([
        (".wvn/policy.cbor".to_owned(), pol_cbor.clone()),
        ("src/main.rs".to_owned(), b"fn main() {}\n".to_vec()),
    ]);
    let (rev1, tree1, intent1, packs1) = h.build_revision(
        "chg_rel",
        None,
        &[],
        &f1,
        &[],
        1,
        "usr_bob",
        "usr_bob",
        "thr_rel",
        h.clock_ms + 10,
        &[
            (pol_dig.clone(), MemberKind::PolicyConfig, &pol_cbor),
            (cspec_id.clone(), MemberKind::CheckSpec, &cspec_cbor),
            (efp_id.clone(), MemberKind::EnvFingerprint, &efp_cbor),
        ],
    );
    let e_pub = h.publish_bob(
        "chg_rel",
        &rev1,
        &tree1,
        &intent1,
        &[],
        std::slice::from_ref(&rev1),
        1,
        &packs1,
    );
    h.commit_frame(vec![e_pub]).unwrap();

    // Land rev1 on main (Alice is GlobalAdmin => satisfies R_0.policy.policy_owners).
    let app1 = h.sign_approval(
        &h.alice,
        "usr_alice",
        "chg_rel",
        "main",
        &rev1,
        &tree1,
        None,
        h.clock_ms + 10,
    );
    let lg1 = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, h.alloc_ulid()).unwrap();
    let idem_l = h.next_id("land_rel");
    let mut l_body = vec![
        CborValue::Text(lg1.as_str().into()),
        CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Text("main".into()),
            CborValue::Null,
            CborValue::Null,
            pol_dig.to_cbor(),
            CborValue::Array(vec![CborValue::Array(vec![
                CborValue::Text("chg_rel".into()),
                app1,
                rev1.to_cbor(),
                CborValue::Null,
                tree1.to_cbor(),
                CborValue::Null,
                intent1.to_cbor(),
                CborValue::Uint(h.clock_ms + 10),
                CborValue::Bool(true),
            ])]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![packs1[0].to_cbor(), packs1[1].to_cbor()]),
            CborValue::Null,
            CborValue::Null,
        ]),
        CborValue::Text("usr_alice".into()),
        CborValue::Text("usr_alice".into()),
        CborValue::Text(idem_l.clone()),
        CborValue::Null,
        CborValue::Null,
    ];
    let rh_l = compute_logged_request_hash(B3, Some("acme"), 17, &l_body).unwrap();
    l_body[5] = rh_l.to_cbor();
    l_body[6] = h.sign_direct_cauth(
        &h.alice,
        "acme",
        17,
        "usr_alice",
        "usr_alice",
        &idem_l,
        &rh_l,
    );
    h.commit_frame(vec![CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(17),
        CborValue::Array(l_body),
    ])])
    .unwrap();

    // Dispatch + settle passing whole-tree build:app receipt for tree1.
    let sman_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Bool(true),
        CborValue::Array(vec![tree1.to_cbor()]),
        CborValue::Uint(2),
        CborValue::Uint(3), // root + .wvn + src
    ]))
    .unwrap();
    let sman_id = domain_digest(B3, domains::SCOPE, &sman_cbor);
    let lease_inputs = vec![
        tree1.to_cbor(),
        CborValue::Null,
        efp_id.to_cbor(),
        sman_id.to_cbor(),
        cspec_id.to_cbor(),
        CborValue::Bool(false),
        CborValue::Uint(0),
        CborValue::Null,
        CborValue::Null,
        CborValue::Null,
    ];
    let mut jreq_vec = vec![
        CborValue::Uint(1),
        CborValue::Text("acme".into()),
        CborValue::Uint(0),
        CborValue::Text("build:app".into()),
    ];
    jreq_vec.extend(lease_inputs.clone());
    let req_hash = domain_digest(
        B3,
        domains::JOB_REQ,
        &cbor_encode(&CborValue::Array(jreq_vec)).unwrap(),
    );
    let origin = CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(0),
        CborValue::Text("build:app".into()),
        CborValue::Uint(1),
        CborValue::Text("run_1".into()),
        h.runner.kid.to_cbor(),
        req_hash.to_cbor(),
        CborValue::Uint(1),
    ]);
    // Prior-frame DispatchStatefulJob (`tag = 13`) for non-strict check.
    h.commit_frame(vec![CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(13),
        CborValue::Array(vec![origin.clone(), CborValue::Array(lease_inputs.clone())]),
    ])])
    .unwrap();

    let rec_pay_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Text("acme".into()),
        h.runner.kid.to_cbor(),
        CborValue::Text("build:app".into()),
        cspec_id.to_cbor(),
        CborValue::Uint(1),
        CborValue::Text("linux-x86_64".into()),
        CborValue::Text("default".into()),
        tree1.to_cbor(),
        sman_id.to_cbor(),
        CborValue::Null,
        CborValue::Bool(false),
        CborValue::Uint(0),
        efp_id.to_cbor(),
        CborValue::Uint(0),
        CborValue::Bool(true),
        CborValue::Bool(true),
        CborValue::Uint(1),
        CborValue::Map(vec![]),
        CborValue::Null,
        CborValue::Uint(h.clock_ms),
        CborValue::Uint(h.clock_ms + 5),
        CborValue::Null,
    ]))
    .unwrap();
    let rec_sig = h.runner.sign(domains::RECEIPT, &rec_pay_cbor);
    let rec_outer_val = CborValue::Array(vec![
        CborValue::Bytes(rec_pay_cbor.clone()),
        rec_sig.to_cbor(),
    ]);
    let rec_outer_cbor = cbor_encode(&rec_outer_val).unwrap();
    let rec_id = domain_digest(B3, domains::RECEIPT, &rec_pay_cbor);

    let s_pay_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        origin.clone(),
        CborValue::Array(lease_inputs),
        CborValue::Array(vec![CborValue::Uint(0), rec_outer_val]),
    ]))
    .unwrap();
    let s_sig = h.runner.sign(domains::SETTLEMENT, &s_pay_cbor);
    let s_outer_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Bytes(s_pay_cbor.clone()),
        s_sig.to_cbor(),
    ]))
    .unwrap();
    let sid = domain_digest(B3, domains::SETTLEMENT, &s_pay_cbor);
    let sp_seq = h.alloc_ulid();
    let sp_meta = h.store.add_pack(
        &acme,
        PackKind::TreePack,
        sp_seq,
        &[
            (sman_id, MemberKind::ScopeManifest, &sman_cbor),
            (sid.clone(), MemberKind::SignedJobSettlement, &s_outer_cbor),
            (rec_id.clone(), MemberKind::SignedReceipt, &rec_outer_cbor),
        ],
    );
    h.commit_frame(vec![CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(14),
        CborValue::Array(vec![
            sid.to_cbor(),
            origin,
            CborValue::Uint(0),
            rec_id.to_cbor(),
            CborValue::Null,
            CborValue::Array(vec![sp_meta.to_cbor()]),
        ]),
    ])])
    .unwrap();

    // Frame A: PublishRelease on empty_track with required_release_checks == [].
    let rel_ulid = FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, h.alloc_ulid()).unwrap();
    let idem_rel = h.next_id("pub_rel");
    let rel_bundle = CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Text("acme".into()),
        CborValue::Text(rel_ulid.as_str().into()),
        CborValue::Text("empty_track".into()),
        rev1.to_cbor(),
        tree1.to_cbor(),
        pol_dig.to_cbor(),
        rec_id.to_cbor(),
        efp_id.to_cbor(),
        CborValue::Map(vec![]),
        CborValue::Array(vec![
            CborValue::Text("usr_alice".into()),
            CborValue::Uint(0),
            CborValue::Text("usr_alice".into()),
            CborValue::Null,
            CborValue::Null,
            CborValue::Text("thr_rel_pub".into()),
            CborValue::Null,
            CborValue::Null,
        ]),
        CborValue::Map(vec![]),
        CborValue::Array(vec![]), // required_release_checks = []
    ]);
    let mut pr_sub = vec![
        rel_bundle,
        CborValue::Array(vec![
            packs1[0].to_cbor(),
            packs1[1].to_cbor(),
            sp_meta.to_cbor(),
        ]),
        CborValue::Text("usr_alice".into()),
        CborValue::Text("usr_alice".into()),
        CborValue::Text(idem_rel.clone()),
        CborValue::Null,
        CborValue::Null,
    ];
    let pr_body_hash = vec![CborValue::Uint(0), CborValue::Array(pr_sub.clone())];
    let rh_pr = compute_logged_request_hash(B3, Some("acme"), 18, &pr_body_hash).unwrap();
    pr_sub[5] = rh_pr.to_cbor();
    pr_sub[6] = h.sign_direct_cauth(
        &h.alice,
        "acme",
        18,
        "usr_alice",
        "usr_alice",
        &idem_rel,
        &rh_pr,
    );
    h.commit_frame(vec![CborValue::Array(vec![
        CborValue::Text("acme".into()),
        CborValue::Uint(18),
        CborValue::Array(vec![CborValue::Uint(0), CborValue::Array(pr_sub)]),
    ])])
    .unwrap();

    // PS-MUT-REL-01 & ReleaseHistory.lean: MUST start in PendingChecks (0), NEVER Verified (1)!
    let rkey = ("acme".to_owned(), rel_ulid.as_str().to_owned());
    assert_eq!(
        h.state.releases[&rkey].status, 0,
        "PublishRelease with empty required_release_checks MUST enter PendingChecks (0)"
    );

    let promote_entry = |new_status: u64, evs: Vec<CborValue>| -> CborValue {
        CborValue::Array(vec![
            CborValue::Text("acme".into()),
            CborValue::Uint(18),
            CborValue::Array(vec![
                CborValue::Uint(1),
                CborValue::Array(vec![
                    CborValue::Text(rel_ulid.as_str().into()),
                    CborValue::Uint(new_status),
                    CborValue::Array(evs),
                ]),
            ]),
        ])
    };

    // Non-empty evidence for Verified on 0-check release -> REJECTED!
    assert!(
        h.commit_frame(vec![promote_entry(1, vec![rec_id.to_cbor()])])
            .is_err()
    );
    // FailedChecks on 0-check release -> REJECTED!
    assert!(h.commit_frame(vec![promote_entry(2, vec![])]).is_err());
    assert!(
        h.commit_frame(vec![promote_entry(2, vec![sid.to_cbor()])])
            .is_err()
    );
    assert_eq!(h.state.releases[&rkey].status, 0);

    // Explicit PromoteOrFailRelease(Verified, []) -> SUCCEEDS and sets status == 1 (Verified)!
    h.commit_frame(vec![promote_entry(1, vec![])]).unwrap();
    assert_eq!(h.state.releases[&rkey].status, 1);

    // Second promotion on an already-Verified release -> REJECTED!
    assert!(h.commit_frame(vec![promote_entry(1, vec![])]).is_err());
}
