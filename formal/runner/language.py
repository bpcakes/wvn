"""Audit native terminology in the glossary, architecture and proof guides."""
import re

from . import GLOSSARY, ROOT


SUCCESS = "PASS native terminology in glossary, architecture, protocol and formal documentation"


def check_language():
    """Flag high-confidence native aliases. Leave external and formal identifiers intact."""
    glossary = GLOSSARY
    names = set(re.findall(r"^\*\*([^*\n]+)\*\*", glossary.read_text(encoding="utf-8"), re.M))
    rules = {
        "Check": r"gates?|gate_id|gate_spec_digest|GateSatisfied",
        "Check identity": r"GateIdentity|execution_spec_digest|approved_envs",
        "Check driver": r"harness(?:es|_paths|_blobs)?|WVN_HARNESS_DIR|CheckHarness",
        "Task": r"wvn issue|sys\.issues|issue_(?:edges|changes|uid)|export_issues|IssueUid",
        "Slot": r"wvn ws|WorkspaceSlot|wvn-workspace",
        "Slot lease": r"worktree lease|workspace lock|lease_id",
        "Slotless command": r"checkout-less(?: commands?)?",
        "Upload session": r"upload leases?|staging pins?",
        "Reader pin": r"backup leases?|snapshot locks?",
        "Claim": r"task leases?",
        "Regenerator": r"VerifiedReconciler|reconcilers?",
        "Job recovery": r"key reconciliation|job reconciliation",
        "Queue entry": r"LandingTicket|tickets?",
        "Merge train": r"merge queues?",
        "Provenance": r"human_sponsor|session_thread_id|parent_lead_id|AgentProvenance",
        "Reconcile": r"wvn reconcile|RevisionOrigin::Reconcile",
        "Ephemeral capture": r"capture-tree",
        "Sponsor": r"optional[_ ](?:root[_ ])?sponsor|sponsor\s*[:=]\s*(?:None|NULL)|unsponsored (?:agent|actor)",
        "Runner": r"wvn-external-bridge|SubmitSignedReceipt|UploadSiblingArchive",
        "Revision": r"(?:ExpectedFinalRevisionId|expected_final_rev|RevisionId)\.base_revision",
    }
    if rules.keys() - names:
        raise RuntimeError(f"Unknown glossary entries {sorted(rules.keys() - names)}")
    patterns = [(term, re.compile(r"\b(?:" + rule + r")\b(?!\x60?†)", re.I))
                for term, rule in rules.items()]
    errors = []
    for path in [glossary, *sorted((ROOT.parent / "docs").glob("*.md")), *sorted(ROOT.rglob("*.md"))]:
        for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if path == glossary and line.startswith("_Avoid_"):
                continue
            prose = re.sub(r"\]\([^)]+\)", "]", line)
            for term, pattern in patterns:
                match = pattern.search(prose)
                if match:
                    errors.append(f"{path.relative_to(ROOT.parent)}:{i}  {match[0]!r}  use {term}")
    if errors:
        raise RuntimeError("Review native terminology\n" + "\n".join(errors))
    print(SUCCESS, flush=True)
