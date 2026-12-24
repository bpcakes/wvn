"""Run public wire fixtures without importing optional packages for status."""

import atexit
from functools import cache
from collections import Counter
import importlib.util
import os
import shutil
import subprocess
import sys
import tempfile
from . import ROOT, find_tool
from .wire import decode, encode

TIPS = {
    "published": "64743f14017ae926b529af431ca5cde755e132f0542596e0f43ad73e6bb22adb",
    "delegated": "d2cd5e180425ed0db82fd3f5339da29a7dcbe6074792dfc0f767993f35517834",
    "erasure": "94d2b576182bd47082ac6a36e9fbb60bc7764394906f1a5a277ce5db405b13e2",
    "consolidated": "44b6b1c049c5cc6ca95099d014eb2494ea2bc719b8f6f9dfed6155aaa8fb916c",
    "retry": "525ffcdf5d34bcb36c18b0f35ce67bc6fbef4ebc93bc6648f2725491f7263594",
}
# Counts cover typed decisions, including an expected false or null. Check each
# operation separately so adding an easy case cannot hide a missing boundary.
HISTORY = {
    203: 315,
    204: 183,
    205: 96,
    210: 55,
    212: 1,
    213: 2,
    218: 3,
    219: 5,
    227: 185,
    234: 5,
    235: 590,
    236: 3,
    237: 292,
    238: 72,
    239: 117,
    242: 79,
    243: 54,
    244: 147,
    245: 82,
    246: 27,
    247: 50,
    248: 603,
    249: 96,
    254: 28,
    256: 24,
    257: 616,
    262: 198,
    266: 62,
    267: 21,
    268: 2,
    269: 29,
    270: 22,
    271: 25,
    275: 78,
    276: 61,
    278: 901,
    279: 848,
    280: 38,
    281: 39,
    282: 10,
    283: 52,
    284: 36,
    285: 5,
    286: 60,
    287: 20,
    288: 174,
    289: 31,
    290: 215,
    291: 135,
    292: 145,
    293: 51,
    294: 53,
    295: 61,
    296: 352,
    297: 10,
    298: 30,
    299: 3326,
    300: 50,
    301: 96,
    302: 108,
    303: 296,
    304: 16,
    305: 98,
    306: 70,
    307: 85,
    308: 46,
    309: 1408,
    310: 48,
    311: 47,
    312: 882,
    313: 1240,
    314: 312,
    315: 50,
    316: 118,
    317: 7044,
    318: 282,
    319: 140,
    320: 604,
    321: 1327,
    322: 227,
    323: 131,
    324: 29,
    325: 145,
    326: 65,
    327: 109,
    328: 27,
    329: 39,
    330: 36,
    332: 119,
    333: 18,
    334: 112,
    335: 297,
    336: 188,
    337: 5,
    338: 388,
    341: 113,
    342: 19,
    343: 50,
    344: 23,
    345: 20,
    346: 24,
    347: 368,
    350: 30,
    351: 76,
    355: 131,
    357: 103,
    359: 45,
    360: 14,
    361: 42,
    362: 32,
    363: 30,
    365: 46,
    366: 47,
    367: 565,
    368: 78,
    369: 64,
    370: 12,
    371: 245,
    372: 65,
    373: 132,
    376: 403,
    377: 533,
    378: 140,
    379: 74,
    380: 155,
    381: 32,
    382: 24,
    383: 24696,
    384: 20,
    385: 36,
    386: 12,
    387: 114,
    388: 243,
    389: 297,
    390: 38,
    391: 328,
    392: 790,
    393: 281,
    394: 41,
    395: 3458,
    396: 49,
    397: 122,
    398: 175,
    399: 241,
    402: 5211,
    403: 459,
    404: 422,
    405: 61,
}
ORACLE_CASES = sum(HISTORY.values())


def check_counts(expected, found, source):
    changed = {
        op: (expected.get(op, 0), found.get(op, 0))
        for op in sorted(expected.keys() | found.keys())
        if expected.get(op) != found.get(op)
    }
    if changed:
        raise RuntimeError(
            f"Review {source} cases by operation (expected, observed): {changed}"
        )


RESULT = (
    "PASS pinned generator  16 SignedJournalFrames, 5 store and bundle runs, 13 complex valid histories, 88 checked negative controls",
    "PASS structural bounds  961 scalar and boundary cases across 22 entry tags including typed operator commands",
    "PASS byte parity  16 journal objects, 11 active Packs, 4 WVNBNDL1 streams, FastCDC, 16 Pack roles x 3 digest widths",
    "PASS Unicode 17.0.0  1,114,112 simple folds and NFC decisions, composition controls and exact pinned tables",
    "PASS online and post-purge replay  5 histories, 260 signature uses, 20 final streams and 83 SQLite cuts",
    "PASS prefix verification  297 Repository and full views, 97 distinct signed manifests including empty inventories",
    "PASS authority cuts  388 logged requests, 882 footprint histories and 1,327 grant comparisons",
    "PASS clocks  113 frame decisions, 565 disclosure decisions and 1,408 read certificates",
    "PASS historical membership  188 RetiredWidx comparisons, including a 7,001-member directory",
    "PASS physical inventory  112 purge cycles, 297 seed volume histories, 1,240 deletion paths, 312 orphan admissions",
    "PASS capacity  145 change admissions, 19 greedy FileChangePage layouts, 65 frame projections, 109 metadata pages",
    "PASS inventory  32 greedy layouts and 30 preflight decisions with 161,695-byte operator command fixture",
    "PASS inventory regression  blocked a 65,537-page filter when the full view fits in 65,536 pages",
    "PASS scope layout  227 comparisons of page and row lengths, including the published ScopeManifestPages",
    "PASS signed jobs  3,326 cold settlement decisions, 45 ExternalEffect cases and 7,044 Runner ledger comparisons",
    "PASS MergeTrain  27 receipt indexes, 39 cross-branch allocations, 36 retry observations and 38 autonomous and grouped landing decisions",
    "PASS residual diff  119 path decisions, 18 signed generator cases, 46 signed lock graph probes and 131 physical projections",
    "PASS restack  846 Markdown decisions, 1,148 alignments, 3,651 line merges and 47 irreversible path cases",
    "PASS protected paths and all four signed lock graph roles, including local workspace origins",
    "PASS PolicyCut  21 policy bindings, 30 landing checks and 576 policy edit cases",
    "PASS policy source  105 normalized declaration decisions over 7 Check fields and 11 branch fields",
    "PASS review  64 contributor and ancestry decisions, 12 archive policy guards and 50 fork basis checks",
    "PASS signed branch probes  HeadReconcile, 42 contribution decisions, required fresh TreePacks and inclusive retraction",
    "PASS Release checks  29 cut decisions and 103 branch projections",
    "PASS disclosure  76 filtered writer attestations, 604 manifest and inventory decisions and 14 consumer openings",
    "PASS upstream binding  43 decisions on nonce openings and downstream records",
    "PASS attachments  78 log, trace, IntentRecord and environment decisions across 256 KiB and two separate chunks",
    "PASS qualification  62 cases including distinct negative fixture, strict lease and pre-frame Pack identity",
    "PASS filtered inventories  78 SQLite cuts with 297 plans, 167 rejection cases and 5 physical Pack measurements",
    "PASS pre-append checks  65 frame and restore cases, 83 joined prefix cuts and 49 independent rejection probes",
    "PASS work budget  8,103 metered cases including NUL and shared Myers and Patience limits",
    "PASS authority replay  83 signed history cuts and 320 rejection cases including ExternalEffect retry evidence",
    "PASS approval  140 branch and clearing cases, 131 paired cuts, 114 primary branch decisions",
    "PASS publication  24,696 parent-delta comparisons, 24 autonomous origins, 20 Release provenance cases",
    "PASS policy  243 declaration, 262 source and 35 Enqueue policy cases, 36 duty sets and 78 local and qualified waiver decisions",
    "PASS receipt  155 live and 49 historical environment comparisons, 32 LeaseCheckJob bindings",
    "PASS retraction  533 cut, path, archive and overlap checks, 12 empty residual safeguards",
    "PASS queue  74 local removal observations, 328 co-landing preimages and 281 group and dependency cuts",
    "PASS queue authority  22 exchange probes, 19 shared-read cases, 3,458 status decisions and 122 filtered landing checks",
    "PASS product  790 effect bounds for signed cuts, local operations and independent mutations",
    "PASS filtered replay  175 decoded prefix probes including cross-branch admission, 241 raw journal decisions",
    "PASS Enqueue  active and candidate policy checks agree with full and filtered reference replay",
    "PASS permission  5,211 stop and replay cases, 459 solo and ancestor decisions, 422 credential checks and 61 live-parent observations",
    "PASS auto_enqueue  six signed histories, both views, all four declarations and caller reset",
    "PASS S03  sequence reservation rejects both group and ancestor pairs in both orders, split retries succeed",
    "PASS retraction overlaps  both views and native replay agree on four same-tip and multiple-shape histories",
    "PASS filtered reader  both disclosed Withdraw and Enqueue orders rejected on RepoQueueSeq",
    "PASS Shape 2  exact clean regions retained in signed full and filtered views with LF and CRLF",
    "PASS retraction replay  later erasure preserves dependency and Release eligibility in full and filtered views",
    "PASS MergeConflict  10 signed histories in both views and 38 journal queries",
    "PASS graph replay  1,248 DagSegment decisions, 692 lock graph decisions and 53 endpoint identifiers",
    *(f"PASS journal tip  {name} {tip}" for name, tip in TIPS.items()),
)


class Corpus:
    """Stream independent cases to the compiled oracle.

    Keep the generated inputs in an anonymous file. A single record fits
    the oracle transport but the complete set can exceed a GiB.
    """

    def __init__(self, stream):
        self.stream = stream
        self.version = stream.readline(4096).decode("utf-8").rstrip("\n")
        if not self.version.startswith("Tool OpenSSL "):
            raise RuntimeError("Missing vector tool identifier")
        self.start = stream.tell()
        counts = Counter(op for op, _, _ in self.records())
        check_counts(HISTORY, counts, "signed history")
        self.ops = set(counts)
        self.count = counts.total()
        if tuple(stream.read().decode("utf-8").splitlines()) != RESULT:
            raise RuntimeError("Incomplete interop results")

    def records(self):
        src = self.stream
        src.seek(self.start)
        while True:
            prefix = src.read(4)
            if len(prefix) != 4:
                raise RuntimeError("Truncated interop length")
            size = int.from_bytes(prefix, "big")
            if size == 0:
                return
            if size >= 4 << 20:
                raise RuntimeError("Oversized interop case")
            raw = src.read(size)
            if len(raw) != size:
                raise RuntimeError("Truncated interop record")
            yield decode(raw)

    def __iter__(self):
        for i, (op, args, expected) in enumerate(self.records()):
            yield (
                f"single-log interop [{i}] op={op}",
                encode([1, op, *args]),
                encode([1, 0, expected]),
            )

    def __len__(self):
        return self.count


def vector_runtime():
    """Use the same offline fixture dependencies for focused and complete replays."""
    if "WVN_VECTOR_PYTHON" in os.environ:
        cmd = [find_tool("WVN_VECTOR_PYTHON")]
    elif importlib.util.find_spec("blake3") and importlib.util.find_spec("zstandard"):
        cmd = [sys.executable]
    elif shutil.which("uv"):
        cmd = [
            "uv",
            "run",
            "--no-project",
            "--offline",
            "--no-python-downloads",
            "--python",
            "3.13",
            "--with",
            "blake3==1.0.12",
            "--with",
            "zstandard==0.26.0",
            "python",
        ]
    else:
        raise RuntimeError(
            "Set WVN_VECTOR_PYTHON to a Python with blake3 and zstandard. See formal/README.md."
        )
    # The reviewed generator uses the standard library compression.zstd.
    # The independent implementation uses the separately pinned zstandard.
    env = dict(os.environ)
    env.setdefault("WVN_GENERATOR_PYTHON", sys.executable)
    return cmd, env


@cache
def prepared():
    cmd, env = vector_runtime()
    stream = tempfile.TemporaryFile()
    try:
        # Own the entire subprocess scratch tree, including temporary
        # files that an interrupted reference verifier cannot remove.
        with tempfile.TemporaryDirectory(prefix="wvn-interop-") as work:
            reply = subprocess.run(
                cmd + ["-B", "-m", "runner.log_interop", "--oracle-inputs"],
                cwd=ROOT,
                env={**env, "TMPDIR": work},
                stdout=stream,
                stderr=subprocess.PIPE,
                timeout=2 * 60 * 60,
            )
        if reply.returncode:
            raise RuntimeError(
                "Single-log interop requires a generator Python with compression.zstd, "
                "blake3, zstandard and OpenSSL test support. See formal/README.md.\n"
                + reply.stderr[-2000:].decode(errors="replace")
            )
        stream.seek(0)
        cases = Corpus(stream)
    except BaseException:
        stream.close()
        raise
    atexit.register(stream.close)
    return cases.version, cases, frozenset(cases.ops)


def evaluate():
    version, cases, _ = prepared()
    return version, cases


def run():
    version, cases = evaluate()
    print(version, *RESULT, sep="\n", flush=True)
