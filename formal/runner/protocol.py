"""Validate the single-log companion and the bidirectional review index."""

import re

from . import PROTOCOL, RFC, GLOSSARY, VECTORS, core_wire
from .links import portable
from .catalog import fields, names
from .protocol_vectors import DOMAINS
from .rings import GROUPS, MACHINES, RING0, RING1

SERIES = {
    "CORE": (1, 5),
    "WIRE-TOK": (1, 2),
    "WIRE-JF": (1, 1),
    "WIRE-LOG": (1, 6),
    "WIRE-PACK": (1, 3),
    "WIRE-TREE": (1, 2),
    "WIRE-DEL": (1, 1),
    "WIRE-DER": (1, 1),
    "WIRE-CHK": (1, 4),
    "WIRE-POL": (1, 2),
    "WIRE-REL": (1, 1),
    "WIRE-VEC": (1, 2),
    "MUT": (0, 0),
    "MUT-LOG": (1, 2),
    "MUT-PUB": (1, 1),
    "MUT-GC": (1, 1),
    "MUT-CHK": (1, 1),
    "MUT-QUE": (1, 1),
    "MUT-LAND": (1, 1),
    "MUT-REL": (1, 1),
    "PROJ": (0, 8),
}
EXPECTED = {
    f"PS-{key}-{i:02}" for key, (a, b) in SERIES.items() for i in range(a, b + 1)
}
SCOPE = set(RING0)
MAPPED = set(GROUPS)
CROSSINGS = {
    "PS-CORE-01": set(RING1),
    "PS-WIRE-LOG-06": {"T01", "K01", "E01", "E02"},
    "PS-MUT-PUB-01": {"T01", "K01", "E01", "E02"},
    "PS-WIRE-TREE-01": {"G01"},
    "PS-WIRE-POL-02": {"V02", "D01", "D02"},
}
TAGS = (
    "GenesisBootstrap",
    "ClaimWriterEpoch",
    "CreateRepo",
    "EnrollPrincipal",
    "RotateKey",
    "EnrollIssuerOrNode",
    "EnrollRunnerSigner",
    "SetAccessGrant",
    "RevokeIdentity",
    "PublishCheckpoint",
    "PublishRevision",
    "ChangeLifecycle",
    "ApproveRevision",
    "DispatchStatefulJob",
    "RecordSettlement",
    "QualifyScope",
    "QueueTransition",
    "CommitLanding",
    "ReleaseLifecycle",
    "SequenceOrEffect",
    "RedactContent",
    "ModuleEvent",
)
PRIMARY = re.compile(
    r"^(?:\| \*\*\x60|(?:### [^\n]+?|> \*\*Normative scope )\(\x60)"
    r"(PS-[A-Z0-9-]+)\x60"
)
REF = re.compile(r"\bPS-[A-Za-z0-9_*-]+(?:\.\.[A-Za-z0-9_*-]+)?")


def expand(ref):
    if ref == "PS-*":
        return EXPECTED.copy()
    if ref.endswith("-*"):
        result = {key for key in EXPECTED if key.startswith(ref[:-1])}
    elif match := re.fullmatch(r"(PS-[A-Z0-9-]+-)(\d\d)\.\.(\d\d)", ref):
        result = {f"{match[1]}{i:02}" for i in range(int(match[2]), int(match[3]) + 1)}
    else:
        result = {ref}
    if not result or result - EXPECTED:
        raise RuntimeError(f"Unresolved protocol reference {ref}")
    return result


def clauses(content):
    result = {}
    for number, line in enumerate(content.splitlines(), 1):
        m = PRIMARY.match(line.lstrip())
        if not m:
            continue
        if m[1] in result:
            raise RuntimeError(f"Duplicate primary clause {m[1]} at line {number}")
        result[m[1]] = number
    if EXPECTED != result.keys():
        raise RuntimeError(
            f"Missing or unexpected primary clauses {sorted(EXPECTED ^ result.keys())}"
        )
    return result


def must(text, *fragments):
    for fragment in fragments:
        if fragment not in text:
            raise RuntimeError(f"Missing reviewed protocol term {fragment!r}")


def check_tags(rows):
    if set(core_wire.BODIES) != set(range(len(TAGS))):
        raise RuntimeError("Log entry decoder does not cover tags 0..21")
    must(
        rows["PS-WIRE-JF-01"],
        "tag: u8(0..21)",
        "Singleton tags (0, 1, 20, and 9 when advance_votes != [])",
        "[1, ordinal: BoundedSqlInt, prev_frame_digest: ?Digest, writer_epoch: PositiveSqlInt, writer_node_id: SegmentId, journal_clock_ms: BoundedSqlInt, entry_count: u16(1..64), entries_root: Digest]",
    )
    commands = rows["PS-WIRE-TOK-02"]
    ops = [(int(i), t) for i, t in re.findall(r"(\d+) \((\w+)\): \[", commands)]
    if ops != [
        (i, {17: "PolicyOverride", 9: "AdvanceClock"}.get(i, TAGS[i]))
        for i in sorted(core_wire.COMMANDS)
    ]:
        raise RuntimeError("Incomplete SignedRootOperatorCommand discriminants")
    for row_id, indices in enumerate(
        ((0, 1), (9,), (10, 11, 12), (13, 14, 15), (16, 17), (18, 19, 20, 21)), 1
    ):
        row = rows[f"PS-WIRE-LOG-{row_id:02}"]
        for tag in indices:
            scope = (
                "null" if tag in (0, 1, 9) else "scope_repo" if tag == 21 else "repo_id"
            )
            must(
                row,
                f"{TAGS[tag]} / AdvanceClock ({tag})"
                if tag == 9
                else f"{TAGS[tag]} ({tag})",
                f"[{scope}, {tag}, [",
            )
        if row_id == 2:
            must(
                row,
                "Tags 2..8",
                "[scope_repo, tag, [signed_cmd: SignedRootOperatorCommand]]",
                "[0, Digest]",
                "[1, SegmentId]",
                "[2, [SegmentId, bool]]",
                "[3, bstr(16)]",
                "[4, SegmentId]",
                "[5, SegmentId]",
            )
    must(
        rows["PS-WIRE-LOG-06"],
        "[repo_id, 18, [0, [bundle: ReleaseBundle,",
        "[repo_id, 18, [1, [release_id: FixedUlid,",
        "[repo_id, 19, [0, [seq_name: SlashId,",
        "[repo_id, 19, [1, [key: IrreversibleStateKey,",
    )
    must(
        rows["PS-WIRE-LOG-05"],
        "[0, [qadm_id:",
        "[1, [branch:",
        "[2, [branch:",
        "change_id: SegmentId, qadm_id: PositiveSqlInt, reason: EvictReason",
    )
    must(
        rows["PS-WIRE-TOK-01"],
        "0=Read, 1=Submit, 2=Reconcile, 3=Approve, 4=QueueManage, 5=Land, 6=Revert, 7=TaskRefBind, 8=SeqIssue, 9=ReleaseBuild, 10=ModuleMutate",
        "bits 11..31",
    )
    must(
        rows["PS-WIRE-PACK-01"],
        "1=Tree, 2=ChunkManifest, 6=RevisionHeader, 7=IntentRecord, 8=SignedJobSettlement",
        "9=SignedReceipt",
        "10=ScopeManifest (by ScopeDigest)",
        "11=CheckSpec",
        "12=EnvFingerprint",
        "13=PolicyConfig",
        "14=ScopeManifestPage",
        "15=FileChangePage",
        "16=RetiredWidx",
        "24 MiB kind 16",
        "3=WholeBlob, 4=FastCDCChunk, 5=RawDict0",
    )
    must(
        rows["PS-WIRE-PACK-02"],
        "CatalogedPackMeta (10 fields)",
        "widx_digest: Digest",
        "wvn-widx-v1",
        "1024 + (id_width + 17) * entry_count",
        "id_width = 32, 48, 64",
    )
    must(rows["PS-WIRE-PACK-03"], "0x003f_d90f_0353_0000", "0x0007_d90f_0353_0000")
    must(rows["PS-WIRE-TREE-01"], "[0, bstr(20)]", "[1, bstr(32)]")
    must(
        rows["PS-WIRE-CHK-03"],
        "[repo_id: SegmentId, branch: SlashId, change_id: SegmentId, qadm_id: PositiveSqlInt, expected_rev: Digest, candidate_tree: Digest, check_id: ScopedId, check_spec_digest: Digest, cand_scope_digest: Digest, base_scope_digest: ?Digest, attempt_id: PositiveSqlInt]",
    )
    must(
        rows["PS-WIRE-JF-01"],
        "writer_sig: Signature",
        "wvn-jscope-repo-v1",
        "wvn-jbody-v1",
        "wvn-jframe-sig-v1",
        "wvn-jscope-global-v1",
        "ScopeTag_i, BodyDigest_i",
    )
    must(
        rows["PS-WIRE-TOK-01"],
        "ancestor_token_ids: [bstr(16); 0..8]",
        "SignedTokenChain",
    )
    must(
        rows["PS-WIRE-TOK-02"], "cmd_cbor: bstr(1..262144)", "repo_scope_seed: bstr(32)"
    )
    must(
        rows["PS-WIRE-CHK-02"], "page_idx: u16(0..63)", "page_digests == [root_tree_id]"
    )
    must(rows["PS-WIRE-CHK-03"], "scope_digest: Digest, queue_binding: ?QueueTarget")
    must(
        rows["PS-WIRE-LOG-06"],
        "target_member_ids: [Digest; 1..256]",
        "retired_refs: [RetiredPackRef; 1..256]",
        "replacement_packs: [CatalogedPackMeta; 1..64]",
        "evidence_ids: [Digest; 0..128]",
    )
    must(
        rows["PS-WIRE-REL-01"],
        "meta_page_digests: [Digest; 1..65536]",
        "u32_be(frame_len)",
        "journal_len: PositiveSqlInt(1..M-2)",
    )
    must(
        rows["PS-WIRE-TOK-01"],
        "holder_key: ?[Digest, VerifyingKey]",
        "repo_grant_commitments: [Digest; 1..64]",
        "wvn-tok-repo-v1",
        "wvn-caller-auth-v1",
        "[0, [signer_key_id: Digest, sig: Signature]]",
        "[1, [token_chain: SignedTokenChain, opened_path_rules: [[PathRuleSet, PathRuleSet]; 1..9], sig: Signature]]",
        "[2, []]",
    )
    for n, count in ((3, 2), (4, 1), (5, 2), (6, 3)):
        if rows[f"PS-WIRE-LOG-{n:02}"].count("caller_auth: CallerAuth]") != count:
            raise RuntimeError("Missing or repeated CallerAuth on a client entry")
    must(
        rows["PS-WIRE-LOG-04"],
        "lease_inputs: JobLeaseInputs",
        "JobLeaseInputs (10 fields)",
        "upstream_binding: ?Digest",
        "wvn-upstream-bind-v1",
        "UpstreamBindCommit",
        "bind_nonce || encode([up_repo, up_branch, up_rev_id, up_tree_id])",
    )
    must(
        rows["PS-WIRE-LOG-05"],
        "c_policy_digest: Digest",
        "retracted_tip_range: [Digest; 1..65536]",
    )
    must(
        rows["PS-WIRE-LOG-06"],
        "wvn-mod-auth-v1",
        "release_id: ?FixedUlid",
        "retired_refs: [RetiredPackRef; 0..256]",
    )
    must(
        rows["PS-WIRE-DEL-01"],
        "target: DeleteTarget",
        "0 = Pack, 1 = Checkpoint, 2 = Cache",
    )
    must(
        rows["PS-WIRE-CHK-04"],
        "SubmitReq = [1, session_id: FixedUlid, req: PublishRevisionReq, caller_auth: CallerAuth]",
        "new_heads: [Digest; 1..16]",
    )
    must(rows["PS-WIRE-TREE-02"], "IntentProse", "FileChangePage", "wvn-fc-page-v1")
    must(rows["PS-WIRE-REL-01"], "total_retired_refs", "policy_digest: Digest")
    must(rows["PS-PROJ-08"], "None if len(Log) == 0", "canonical_ga_signer(View)")
    must(
        rows["PS-WIRE-JF-01"],
        "ProjectionBudget.allFit",
        "Filter::Full",
        "Filter::Other",
        "Filter::Repo(r)",
    )
    must(
        rows["PS-WIRE-REL-01"],
        "InventoryPlan.allScopes",
        "InventoryCut.unchanged",
        "strictly ascending by physical_key",
        "chronological journal append order",
        "[1, 0, [], [], []]",
    )
    must(rows["PS-WIRE-TOK-01"], "actor_id != sponsor_id", "Rev(prev_head).base_tree")
    must(
        rows["PS-WIRE-LOG-03"],
        "action: u8(0..2)",
        "2=WithdrawApprovals",
        "all_token_ids",
        "all_author_keys",
        "approvals_cleared_at_ms",
    )
    must(
        rows["PS-WIRE-LOG-05"],
        "waived_checks: [ScopedId; 0..128]",
        "waived_consumers: [[SegmentId, SlashId, ScopedId]; 0..128]",
        "1 <= len(waived_checks) + len(waived_consumers) <= 128",
        "bind_nonce: bstr(32)",
        "co_land_group: ?CoLandGroupSpec",
        "zero existing active QueueEntry rows for (repo_id, *, change_id) across "
        "every Branch in repo_id (ERR_CHANGE_ALREADY_QUEUED, QueueCut.fresh",
        "restores Change.status deterministically (5 if is_head_landed(Change), "
        "7 if Abandoned, 2 if |heads| > 1, 0 if heads == [], "
        "3 iff a live logged ApproveRevision exists at ordinal > approvals_cleared_ordinal "
        "covering the exact current sole head heads[0], else 1)",
        "adding (repo_id, branch, change_id) to constrained_auto_enq_blocked "
        "when co_land_group != null || depends_on_change != null",
        "clearing constrained_auto_enq_blocked only on caller-authenticated "
        "unconstrained solo Enqueue (co_land_group == null && depends_on_change == null) "
        "or CommitLanding",
        "CoLandGroupSpec = [group_id: FixedUlid, member_nonce: bstr(32), expected_repos: u8(2..16), group_commit: Digest]",
        "2045 Scheduler-Replacement Law", "ZERO physical cascading",
        "sorted_by_cbor([MemberTag_1 .. MemberTag_k])",
        "retracted_tip_range to enumerate the full contiguous lineage suffix",
        "R_cand.tree == Rev(revert_rev_id).base_tree",
        "bad_touched != ∅",
        "CleanAutoRestack3Way(bad[p], pre_bad[p], tip[p]) verbatim",
        "strictly later RedactContent (r > ord_idx)",
        "expected_tip != revert_rev_id && R_cand.tree == expected_tip.tree",
        "from dep_landed_on_branch whenever Shape 3 does not hold",
        "evaluated strictly on immutable Merkle Tree metadata",
        "conflict_base_rev == BranchTip on MergeConflict",
        "vt != vb && va != vb && va != vt",
        "absent, non-regular, chunked is_chunked == true",
        "has mismatched executable mode",
        "has unavailable/erased blob bytes, or fails CleanAutoRestack3Way",
        "live QueueManage role",
        "dep_landed_on_branch[(repo_id, branch)]",
        "ERR_COLAND_GROUP_ALREADY_LANDED",
        "ERR_COLAND_GROUP_DUPLICATE_REPO",
        "ERR_INCOMPLETE_COLAND_GROUP",
        "ERR_COLAND_GROUP_MISMATCH",
        "ERR_WRITER_AUTO_NOT_QUEUED",
        "SetAccessGrant::SetPrimaryBranch",
        "repo_primary_branch",
        "ERR_BRANCH_PROTECTION_DOWNGRADE",
        "landed_co_land_groups",
        "active queued chain in frozen pre_frame_queue_entries is cycle-free",
        "target_branch == branch",
    )
    must(rows["PS-WIRE-LOG-06"], "(scope_repo, actor_or_node, idem_key)")
    must(rows["PS-WIRE-CHK-01"], "artifacts: Map<RepoPath, ArtifactDescriptor>")
    must(
        rows["PS-WIRE-CHK-04"],
        "upstream_candidate: ?[SegmentId, SlashId, Digest, Digest, bstr(32)]",
        "regen_context: ?[approved_base_tree: ?Digest, approved_tree: Digest, target_base_tree: Digest]",
    )
    must(
        rows["PS-WIRE-POL-01"],
        "ApprovalRecord (12 fields)",
        "target_branch: SlashId",
        "window.branch",
        "approvals_cleared_ordinal",
        "LockfileGraph (6 fields)",
        "lockfile_blob_id: ?Digest",
        "LockReach.closed",
        "TierThree.decidePath",
        "ERR_TIER3_UNLINKED_EXTERNAL_EFFECT",
    )
    must(
        rows["PS-WIRE-POL-02"],
        "PolicyConfig (11 fields",
        "ERR_POLICY_TOML_CBOR_MISMATCH",
    )
    for section in ("PS-CORE-03", "PS-MUT-LAND-01"):
        must(
            rows[section],
            "MAX_MYERS_WORK_UNITS = 262_144",
            "MAX_PATIENCE_WORK_UNITS = 1_048_576",
            "len(ma) + len(mb) > 128",
        )
    must(
        rows["PS-MUT-LAND-01"],
        "charging len(ma) + len(mb) immediately before every len(ma) + len(mb) > 128 "
        "unique-anchor scan across all Patience partitions and both merge alignments, "
        "returning None fail-closed if exhausted",
        r"segments matching ^(?:agents|claude|gemini|skill|copilot|cursor).*\.md$",
        '".md", *.test.md',
        "Patience unique-line LCS anchors when len(ma) + len(mb) > 128",
        "bisect_left",
        "MyersBudget.merge",
    )
    must(rows["PS-MUT-CHK-01"], "SaltedEnvMap", "approved_env_fingerprints")
    must(
        rows["PS-WIRE-TOK-01"],
        "T_i.actor_id MUST NOT be in revoked_principals",
        "auto_enq_blocked ∪ constrained_auto_enq_blocked",
        "constrained_auto_enq_blocked records Changes last queued with a declared "
        "depends_on_change != null or inside a CoLandGroupSpec (co_land_group != null)",
        "cleared only by a caller-authenticated unconstrained solo Enqueue "
        "(depends_on_change == null && co_land_group == null) or CommitLanding—never by PublishRevision",
    )
    must(
        rows["PS-MUT-00"],
        "Principal(a) | a ∈ actors",
        "Role(null, sponsor, 0) ∪ {Role(repo_id, sponsor, r) | r ∈ {0, 1, 2}}",
    )
    must(
        rows["PS-PROJ-00"],
        "landed_on_branch, dep_landed_on_branch",
        "queue_entries [carrying enqueued_by], auto_enq_blocked, constrained_auto_enq_blocked",
    )
    must(
        rows["PS-PROJ-06"],
        "View.landed_co_land_groups", "View.repo_primary_branch",
        "View.queue_entries [with enqueued_by]", "View.auto_enq_blocked",
        "View.constrained_auto_enq_blocked", "View.dep_landed_on_branch",
    )
    must(rows["PS-WIRE-TOK-01"], "auto_enqueue == true && depends_on_change == null && co_land_group == null")
    must(
        rows["PS-MUT-QUE-01"],
        "no existing active QueueEntry for (repo_id, *, change_id) on any branch "
        "(ERR_CHANGE_ALREADY_QUEUED)",
        "WriterAutonomous auto_enqueue additionally requires (repo_id, branch, change_id) "
        "∉ (auto_enq_blocked ∪ constrained_auto_enq_blocked)",
        "replaceable Ring 1 MergeTrain scheduler", "zero cascade",
    )
    for n, name in enumerate(MACHINES, 1):
        must(rows[f"PS-PROJ-{n:02}"], name)


def references(document):
    return {key for ref in REF.findall(document) for key in expand(ref)}


def inspect(content, rfc, glossary, version):
    if re.findall(r"\bv\d+(?:\.\d+)+\b", content.partition("\n")[0]) != [version]:
        raise RuntimeError(f"Protocol companion does not match {version}")
    for doc, source in ((RFC, rfc), (GLOSSARY, glossary), (PROTOCOL, content)):
        portable(doc, source)
    must(rfc, "non-paired/non-dependent Changes with landed bases")
    for summary in (rfc, glossary):
        must(
            summary.replace("\x60", ""),
            "at most one active QueueEntry per (repo_id, change_id) across the Repository "
            "with ERR_CHANGE_ALREADY_QUEUED",
            "last queued with a declared depends_on_change or in a CoLandGroupSpec",
            "explicit caller unconstrained solo re-enqueue even after fixes",
        )
    locations = clauses(content)
    clean = content.replace("\x60", "").replace("**", "").replace("\\|", "|")
    lines = clean.splitlines()
    for ring, expected in ((0, RING0), (1, RING1)):
        marker = f"Ring {ring} "
        matches = [
            line
            for line in lines
            if line.strip().startswith("- " + marker) and "groups" in line
        ]
        if len(matches) != 1 or tuple(
            re.findall(r"\b[A-Z]\d\d\b", matches[0])
        ) != expected + (("S07", "S06") if ring == 0 else ()):
            raise RuntimeError(f"Wrong Ring {ring} denominator")
    must(
        clean,
        "S07 folded into S06",
        "MAX_JOURNAL_FRAME_BYTES = 16_777_216",
        "MAX_BUNDLE_META_PAGE_BYTES = 16_777_216",
        "MAX_BUNDLE_META_PAGES = 65_536",
        "MAX_BUNDLE_META_PAGE_ROWS = 65_536",
        "MAX_MYERS_WORK_UNITS = 262_144",
        "RepoExternalOp(SegmentId, Digest)",
        "RepoExternalOp(repo_id, external_op_id)",
        "Idem(scope_repo, actor_or_node, idem_key)",
        "Principal(T_i.actor_id), GlobalId(T_i.actor_id)",
        "RepoBranchTip(repo_id, null)",
        "QueueOp::Withdraw reads {RepoQueue(repo_id, branch), RepoQueueSeq(repo_id)}",
        "QueueAdmissionFence.consumed",
        "ERR_AUTO_ENQUEUE_BLOCKED",
        "ERR_AUTO_ENQUEUE_UNLANDED_BASE",
        "ERR_QUEUE_CALLER_REVOKED",
        "is_head_landed(ch)",
        "sorted_by_cbor",
        "frozen pre_frame_queue_entries",
        "is_head_landed(ch) = (∃ h ∈ ch.heads, h ∈ ch.landed_revs)",
        "ERR_BUNDLE_META_CAPACITY_EXCEEDED",
        "ERR_JOURNAL_FRAME_TOO_LARGE",
        "MAX_INFLIGHT_PUT_DRAIN_MS = 600_000",
        "MAX_TREE_EXPANDED_PATHS = 1_048_576",
        "MAX_TREE_EXPANDED_DIRS = 1_048_576",
        "MAX_MANIFEST_CHUNKS = 16_384",
        "MAX_PACK_PUT_TIMEOUT_MS = 300_000",
        "37 Pairwise Prefix-Free",
        "ordinal < M - 2",
        "journal_clock_ms < M - 100_000_000",
        "MAX_HOST_MONO_DRIFT_MS = 500",
        "Unknown tags >= 22 fail closed",
        "lo <= len(utf8(s)) <= hi",
        "global tstr cap <= 65,536 B",
        "CBOR bool and unsigned int are strictly distinct types and never coerce",
        "nesting depth <= 32",
        "SetAccessGrant::SetPrimaryBranch",
        "RepoChange(repo_id, depends_on_change)",
        "M = i64::MAX = 9_223_372_036_854_775_807",
        "WRITER_READ_LEASE_MS = 10_000",
        "KernelTraceEvent = [1, ordinal: BoundedSqlInt, writer_epoch: PositiveSqlInt, machine: SegmentId, trace_kind: [0, SegmentId] | [1, SegmentId], pre_state_digest: Digest, post_state_digest: Digest, abstract_projection: cbor]",
    )
    must(
        clean,
        "len(pk_bytes) == 2_592, len(sig_bytes) == 4_627",
        "len(pk_bytes) == 64, len(sig_bytes) == 29_792",
    )
    registry = [s for s in lines if "prefixes)." in s]
    if (
        len(registry) != 1
        or tuple(re.findall(r'"wvn-([a-z0-9-]+)-v1\\0"', registry[0])) != DOMAINS
        or len(set(DOMAINS)) != 37
    ):
        raise RuntimeError(
            "Domain separator registry must enumerate all 37 reviewed names once"
        )
    must(
        clean,
        "MAX_LOG_FRAME_ENTRIES = 64",
        "MAX_PACK_PAYLOAD_BYTES = 134_217_728",
        "MAX_PACK_ENTRIES = 262_144",
        "FASTCDC_MIN = 262_144",
        "FASTCDC_NORMAL = 1_048_576",
        "FASTCDC_MAX = 4_194_304",
        "MAX_ARTIFACT_MEMBERS = 4_096",
        "MAX_UPLOAD_SESSION_LIFETIME_MS = 1_800_000",
        "MAX_RUNNER_CLOCK_SKEW_MS = 60_000",
        "ORPHAN_MIN_AGE_MS = 86_400_000",
        "continuous_now - last_uncontested_tip_ms >= 10_000",
        "min_seen_ordinal >= applied_log_len",
        "post-refresh applied_log_len > min_seen_ordinal",
        ">= 11_001 ms",
        "MAX_SINGLE_FRAME_CLOCK_JUMP_MS = 86_400_000",
        "MAX_TREE_EXPANDED_INLINE_BYTES = 268_435_456",
        "MAX_AUTONOMOUS_CLOCK_STEP_MS = 3_600_000",
        "MAX_FILE_CHANGE_TOTAL_CBOR_BYTES = 268_435_456",
        "MAX_SCOPE_PAGE_CBOR_BYTES = 25_165_824",
        "polled every <= 5_000 ms",
        "u8 0..5",
        "4 = PolicyOwner",
        "5 = ReleaseOwner",
        "per-directory Unicode 17.0.0",
    )
    # PS-MUT-00 includes the subordinate selector rows before PS-MUT-LOG-01.
    sections = {key: lines[i - 1] for key, i in locations.items()}
    sections["PS-CORE-03"] = "\n".join(
        lines[locations["PS-CORE-03"] - 1:locations["PS-CORE-04"] - 1]
    )
    sections["PS-MUT-00"] = "\n".join(
        lines[locations["PS-MUT-00"] - 1:locations["PS-MUT-LOG-01"] - 1]
    )
    sections["PS-PROJ-00"] = "\n".join(
        lines[locations["PS-PROJ-00"] - 1:locations["PS-PROJ-01"] - 1]
    )
    check_tags(sections)
    references(content)
    references(glossary)
    references(VECTORS.read_text(encoding="utf-8"))
    if references(rfc) != EXPECTED:
        raise RuntimeError("RFC does not reference all protocol families")
    for document, links in (
        (
            content,
            (
                "./architecture-rfc.md",
                "../GLOSSARY.md",
                "../formal/runner/review.toml",
                "./vectors/verify_ring0_vectors.py",
                "../formal/check.py",
            ),
        ),
        (rfc, ("./protocol-spec.md", "../GLOSSARY.md", "../formal/COVERAGE.md")),
    ):
        for path in links:
            if "](" + path + ")" not in document:
                raise RuntimeError(f"Missing normative backlink to {path}")
    return locations


def validate(pins):
    fields(pins, EXPECTED, "protocol map")
    for key, row in pins.items():
        fields(row, {"rfc", "groups", "evidence"}, key, {"blocks"})
        if "blocks" in row and not set(names(row["blocks"], key)) <= set(
            names(row["groups"], key)
        ):
            raise RuntimeError(f"Incorrect conflict assignment in {key}")
        if type(row["rfc"]) is not int or row["rfc"] < 1:
            raise RuntimeError(f"Invalid RFC anchor for {key}")
        extra = set(names(row["groups"], key)) - SCOPE
        if extra != CROSSINGS.get(key, set()):
            raise RuntimeError(f"Incorrect cross-ring links in {key}")
        names(row["evidence"], key, pattern=r"\w+\.[\w']+")
    if set(pins["PS-CORE-01"]["groups"]) != MAPPED:
        raise RuntimeError("Missing groups in the two-ring scope")


def check_map(catalog, review, register, evidence_links, links):
    """Check both directions at actual line addresses, including theorem identities."""
    source = clauses(PROTOCOL.read_text(encoding="utf-8"))
    pins = review["protocol"]
    rows = register.splitlines()
    group_index = [
        (match[1], i)
        for i, line in enumerate(rows, 1)
        if (match := re.match(r"^\| ([A-Z]\d\d) \|", line)) and match[1] in MAPPED
    ]
    groups = dict(group_index)
    if set(groups) != MAPPED or len(group_index) != len(MAPPED):
        raise RuntimeError("Missing or duplicated two-ring group backlinks")
    blocked = {g for item in pins.values() for g in item.get("blocks", [])}
    conflicts = {g for g in MAPPED if review["obligations"][g]["spec"] == "Conflict"}
    if blocked != conflicts:
        raise RuntimeError("two-ring blocker list differs from reviewed conflicts")
    mapped = {}
    for i, line in enumerate(rows, 1):
        if not line.startswith("| [PS-"):
            continue
        cells = [s.strip() for s in line.strip("|").split("|")]
        hit = re.fullmatch(
            r"\[(PS-[A-Z0-9-]+)\]\(\.\./docs/protocol-spec\.md#L(\d+)\)", cells[0]
        )
        if (
            len(cells) != 4
            or not hit
            or not all(cells)
            or hit[1] in mapped
            or source.get(hit[1]) != int(hit[2])
        ):
            raise RuntimeError(f"Incorrect or duplicate protocol map row {i}")
        key = hit[1]
        item = pins[key]
        mapped[key] = i
        back = " · ".join(f"[{g}](#L{groups[g]})" for g in item["groups"])
        flagged = item.get("blocks", [])
        if flagged and not cells[3].startswith(
            "**Conflict " + ", ".join(flagged) + "** "
        ):
            raise RuntimeError(f"Missing conflict marker in {key}")
        if not flagged and cells[3].startswith("**Conflict"):
            raise RuntimeError(f"Spurious conflict marker in {key}")
        if cells[1] != back:
            raise RuntimeError(f"Invalid group backlink in {key}")
        n = item["rfc"]
        if not cells[2].startswith(f"[RFC L{n}](../docs/architecture-rfc.md#L{n}) · "):
            raise RuntimeError(f"Incorrect RFC backlink in {key}")
        checked = evidence_links(catalog, key, "Partial", cells[2])
        if checked != item["evidence"]:
            raise RuntimeError(f"Incorrect reviewed protocol evidence in {key}")
    if mapped.keys() != EXPECTED:
        raise RuntimeError(
            f"Missing reviewed clauses {sorted(EXPECTED - mapped.keys())}"
        )
    for line in rows:
        hit = re.match(r"^\| ([A-Z]\d\d) \|", line)
        if (
            hit
            and hit[1] not in groups
            and any(k.startswith("PS-") for k, _ in links.findall(line))
        ):
            raise RuntimeError(f"Unexpected protocol links for {hit[1]}")
    for g, number in groups.items():
        attached = [
            (label, target)
            for label, target in links.findall(rows[number - 1])
            if label.startswith("PS-")
        ]
        expected = [
            (key, f"#L{mapped[key]}") for key in source if g in pins[key]["groups"]
        ]
        if attached != expected:
            raise RuntimeError(f"Incorrect protocol links for {g}")


def summary(review):
    count = sum(len(item["evidence"]) for item in review["protocol"].values())
    return f"PASS protocol  {len(EXPECTED)} clauses, {count} checked evidence links, 22 log tags, 37 domain separators"
