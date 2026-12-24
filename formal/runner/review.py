"""Pin the source documents and verify the evidence named in the register."""

from dataclasses import dataclass
import hashlib
from pathlib import Path
import re
import tomllib
from .links import LINK, resolve_link

from . import GLOSSARY, PROTOCOL, RFC, ROOT, graph, protocol
from .catalog import DOCUMENTS, fields, names
from .rings import GROUPS, MACHINES, MODULES, RING0, RING1

REGISTER = ROOT / "COVERAGE.md"
GUIDE = ROOT / "README.md"


SPEC = ("Conflict", "Partial", "Open", "Closed")
IMPL = ("Open", "Partial", "Closed")
INTERFACES = {"primitives", "filesystem", "packstore", "target"}
KERNELS = {
    "CoreReader",
    "TreeSplice",
    "CheckDecision",
    "ApprovalDecision",
    "PolicyDecision",
    "CheckedFrame",
    "SearchDecision",
}
SINGLE_LOG_DRIVERS = {
    "BoundaryOracle",
    "RefinementOracle",
    "ArchiveOracle",
    "ContentOracle",
    "DecisionOracle",
    "DelegationOracle",
    "DerivedOracle",
    "EvidenceOracle",
    "LogOracle",
    "LookupOracle",
    "MixedOracle",
    "QueueOracle",
    "ReceiptOracle",
    "TrainOracle",
}


@dataclass(frozen=True)
class Readiness:
    """Only unresolved groups are included, independently for each stage."""

    spec: dict[str, str]
    impl: dict[str, str]

    @property
    def conflicts(self):
        return {k for k, status in self.spec.items() if status == "Conflict"}

    def ready(self, implementation=False, module=None):
        """PS-CORE-01 gates Ring 0 first and each selected Ring 1 module later."""
        if any(g in self.spec for g in RING0):
            return False
        if not implementation:
            return True
        scope = GROUPS if module is None else RING0 + MODULES[module]
        return not any(g in self.spec or g in self.impl for g in scope)

    def summaries(self):
        for label, rows, states in (
            ("Spec", self.spec, SPEC),
            ("Impl", self.impl, IMPL),
        ):
            for n, scope in enumerate((RING0, RING1)):
                counts = [
                    f"{sum(rows.get(g) == s for g in scope)} {s}" for s in states[:-1]
                ]
                done = sum(g not in rows for g in scope)
                yield f"{label} Ring {n}  {', '.join(counts)}, {done}/{len(scope)} Closed"

    def report(self):
        yield from self.summaries()
        if not self.ready():
            n = sum(g in self.spec for g in RING0)
            conflicts = len(self.conflicts.intersection(RING0))
            group_label = "group" if n == 1 else "groups"
            conflict_label = "Conflict" if conflicts == 1 else "Conflicts"
            yield f"HOLD Spec  {n} unresolved Ring 0 {group_label}, {conflicts} Ring 0 {conflict_label}"
        else:
            yield "Spec  All 21 Ring 0 groups marked Closed with zero Conflicts. A current full record is required."
        if self.impl or self.spec:
            yield f"HOLD Impl  {len(self.impl)} unresolved implementation groups across both rings"
        for stage, rows in (("Spec", self.spec), ("Impl", self.impl)):
            for status in ("Conflict", "Partial", "Open"):
                group = [g for g in GROUPS if rows.get(g) == status]
                if group:
                    yield f"  {stage} {status}  {', '.join(group)}"


def implementation_evidence(name, decision):
    """Require reviewable layer results tied to Rust sources before advancing Impl.

    The register is a reviewed evidence index. Hashes detect stale inputs,
    they do not establish the semantics of future Rust test tools.
    """
    supplied = decision.get("evidence", {})
    layers = set(decision["layers"])
    if not isinstance(supplied, dict) or set(supplied) - layers:
        raise RuntimeError(f"Unknown implementation layer evidence for {name}")
    if decision["impl"] == "Open":
        if supplied:
            raise RuntimeError(f"{name} has implementation evidence but is marked Open")
        return
    if not supplied or (decision["impl"] == "Closed" and set(supplied) != layers):
        raise RuntimeError(f"{name} requires pinned Rust source and layer evidence")
    for layer, record in supplied.items():
        fields(record, {"sources", "report"}, f"{name} layer {layer}")
        for kind in ("sources", "report"):
            entries = record[kind]
            if not isinstance(entries, dict) or not entries:
                raise RuntimeError(f"Missing {kind} for {name} layer {layer}")
            for rel, expected in entries.items():
                file = (ROOT.parent / rel).resolve()
                if (
                    not file.is_file()
                    or file == ROOT.parent
                    or not file.is_relative_to(ROOT.parent)
                    or file.is_relative_to(ROOT)
                    or file.is_relative_to(ROOT.parent / ".git")
                    or (kind == "sources" and file.suffix != ".rs")
                    or (kind == "report" and file.suffix == ".rs")
                    or file.stat().st_size == 0
                    or hashlib.sha256(file.read_bytes()).hexdigest() != expected
                ):
                    raise RuntimeError(
                        f"Missing or stale {name} layer {layer} {kind} at {rel}"
                    )


def decisions(choices):
    if not isinstance(choices, dict) or set(choices) != set(GROUPS):
        raise RuntimeError("The readiness contract requires all 29 reviewed groups")
    for group, choice in choices.items():
        fields(choice, {"ring", "spec", "impl", "layers"}, group, {"evidence"})
        if type(choice["ring"]) is not int or choice["ring"] != int(group in RING1):
            raise RuntimeError(f"Incorrect ring assignment for {group}")
        if choice["spec"] not in SPEC or choice["impl"] not in IMPL:
            raise RuntimeError(f"Invalid readiness status for {group}")
        layers = choice["layers"]
        if (
            not isinstance(layers, str)
            or not layers
            or not re.fullmatch("A?B?C?D?", layers)
        ):
            raise RuntimeError(f"Invalid implementation layers for {group}")
        implementation_evidence(group, choice)


def load():
    review = tomllib.loads(
        Path(__file__).with_suffix(".toml").read_text(encoding="utf-8")
    )
    fields(
        review,
        {
            "version",
            *(key for _, key in DOCUMENTS),
            "protocol",
            "obligations",
            "changes",
            "interfaces",
        },
        "review.toml",
    )
    if not isinstance(review["version"], str) or not re.fullmatch(
        r"v[0-9]+(?:\.[0-9]+)+", review["version"]
    ):
        raise RuntimeError("Missing or invalid reviewed RFC version")
    decisions(review["obligations"])
    protocol.validate(review["protocol"])
    fields(review["interfaces"], INTERFACES, "external trust interfaces")
    if any(
        not isinstance(v, str) or not v.strip() for v in review["interfaces"].values()
    ):
        raise RuntimeError("Empty trust interface")
    if not isinstance(review["changes"], dict) or not review["changes"]:
        raise RuntimeError("Missing review.toml change map")
    for number, expected in review["changes"].items():
        if not re.fullmatch(r"[1-9]\d*", number):
            raise RuntimeError(f"Bad RFC line in review.toml: {number}")
        names(expected, f"RFC line {number}", pattern=r"\w+\.[\w']+")
    return review


def rfc_version():
    title = RFC.read_text(encoding="utf-8").partition("\n")[0]
    found = re.findall(r"\bv[0-9]+(?:\.[0-9]+)+\b", title)
    if len(found) != 1:
        raise RuntimeError("Expected one RFC version in the architecture title")
    return found[0]


def check_scope(review):
    actual_version = rfc_version()
    if actual_version != review["version"]:
        raise RuntimeError(
            f"RFC is {actual_version}, formal review is {review['version']}. "
            "Review the changed contract before updating the pins."
        )
    for path, key in DOCUMENTS:
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
        if actual != review[key]:
            raise RuntimeError(
                f"{path.name} changed to {actual}, reviewed {review[key]}. "
                "Review the specification mapping."
            )
    protocol.inspect(
        PROTOCOL.read_text(encoding="utf-8"),
        RFC.read_text(encoding="utf-8"),
        GLOSSARY.read_text(encoding="utf-8"),
        actual_version,
    )


def target_line(file, anchor):
    lines = file.read_text(encoding="utf-8").splitlines()
    ref = re.fullmatch(r"L([1-9]\d*)(?:-L([1-9]\d*))?", anchor)
    if ref:
        first, last = int(ref[1]), int(ref[2] or ref[1])
        if first <= last <= len(lines) and lines[first - 1].strip():
            return lines[first - 1]
    raise RuntimeError(f"Missing line {file.name}#{anchor}")


def check_links(*, recording=False):
    for doc in [RFC, GLOSSARY, PROTOCOL, *sorted(ROOT.rglob("*.md"))]:
        for label, target in LINK.findall(doc.read_text(encoding="utf-8")):
            resolved = resolve_link(doc, target)
            if resolved is None:
                continue
            file, anchor = resolved
            if (
                recording
                and file in (ROOT / "RESULTS.txt", ROOT / "traces/corpus.json")
                and not anchor
            ):
                # The output may be missing on the first recording.
                continue
            if not file.exists():
                raise RuntimeError(f"{doc.name} references missing file {target}")
            if anchor.startswith("L") and anchor[1:2].isdigit():
                line = target_line(file, anchor)
                control = re.fullmatch(r"`(\w+)` control", label)
                if (
                    doc == RFC
                    and control
                    and file.suffix == ".tla"
                    and f'"{control[1]}"' not in line
                ):
                    raise RuntimeError(
                        f"RFC control link misses {control[1]} at {file.name}#{anchor}"
                    )
            elif anchor:
                headings = re.findall(
                    r"^#+ (.+)$", file.read_text(encoding="utf-8"), re.M
                )
                if not any(
                    re.sub("[^a-z0-9_ -]", "", h.lower()).replace(" ", "-") == anchor
                    for h in headings
                ):
                    raise RuntimeError(
                        f"{doc.name} references missing heading {target}"
                    )


def evidence_links(catalog, name, status, evidence):
    """Only direct links to audited theorems or configured TLC properties can close a group."""
    source = False
    current = False
    checked = False
    references = []
    for label, target in LINK.findall(evidence):
        path, _, anchor = target.partition("#")
        if not path and label in protocol.EXPECTED and anchor:
            # The companion index checks both the exact group links and their destinations.
            continue
        file = ROOT / path
        if not file.is_file():
            raise RuntimeError(f"{name} references missing evidence {target}")
        line = target_line(file, anchor) if anchor else ""
        if file.resolve() == RFC.resolve() and line:
            source = True
        if file.suffix not in {".lean", ".tla"}:
            continue
        lean = file.suffix == ".lean"
        entries = catalog.proofs if lean else catalog.models
        entry = entries.get(file.stem)
        companion = catalog.deferred.get(file.stem) if lean else None
        if companion:
            if name in RING0 or name in protocol.EXPECTED:
                raise RuntimeError(f"{name} cannot cite deferred Ring 1 evidence")
            if name in RING1 and name not in MODULES[companion.module]:
                raise RuntimeError(f"{name} requires its own module evidence")
            entry = companion
        if not entry or file != entry.path:
            raise RuntimeError(f"{name} references unregistered evidence {target}")
        checked = True
        if not anchor:
            continue
        if lean:
            item = re.match(r"^(?:theorem|lemma)\s+([^\s(:{]+)", line)
            matched = item and item[1] in entry.audit
        else:
            item = re.match(r"^(\w+)\s*==", line)
            matched = item and re.search(
                r"^(?:INVARIANT|PROPERTY) " + item[1] + r"$",
                file.with_suffix(".cfg").read_text(encoding="utf-8"),
                re.M,
            )
        if not matched or label != file.stem + "." + item[1]:
            raise RuntimeError(
                f"{name} has incorrect evidence label or line for {label} at {target}"
            )
        references.append(label)
        current |= companion is None
    if not source or not checked:
        raise RuntimeError(f"{name} requires an RFC line and a checked model or proof")
    if status == "Closed" and not references:
        raise RuntimeError(
            f"{name} closure requires an audited theorem or configured TLC property line"
        )
    if name in RING0 and status == "Closed" and not current:
        raise RuntimeError(f"{name} closure requires direct single-log evidence")
    return references


def check_changes(catalog, review, register):
    expected = review["changes"]
    seen = set()
    heading = f"## Evidence for the {review['version']} changes\n"
    section = register.partition(heading)[2].split("\n## ", 1)[0]
    for line in section.splitlines():
        if not line.startswith("| ["):
            continue
        cells = [c.strip() for c in line.strip("|").split("|")]
        if len(cells) != 3 or not all(cells):
            raise RuntimeError(f"Incomplete change map row: {line}")
        row = re.fullmatch(
            r"\[[^]]+\]\(\.\./docs/architecture-rfc\.md#L(\d+)\)", cells[0]
        )
        if not row or row[1] not in expected or row[1] in seen:
            raise RuntimeError(f"Unreviewed source in change map: {cells[0]}")
        number = row[1]
        seen.add(number)
        linked = evidence_links(catalog, f"RFC line {number}", "Partial", line)
        if sorted(linked) != sorted(expected[number]):
            raise RuntimeError(f"Wrong checked evidence for RFC line {number}")
    if seen != set(expected):
        raise RuntimeError(f"Missing change map lines: {sorted(set(expected) - seen)}")


def open_obligations(catalog, review):
    """Validate both columns, references, trust scope and the shared denominator."""
    rows = {}
    covered = set()
    register = REGISTER.read_text(encoding="utf-8")
    check_changes(catalog, review, register)
    for boundary, text in review["interfaces"].items():
        if f"| {boundary} | {text} |" not in register:
            raise RuntimeError(f"Undeclared or stale trust boundary {boundary}")
    for line in register.splitlines():
        if not re.match(r"^\|\s*[A-Z]+\d+", line):
            continue
        cells = [cell.strip() for cell in line.strip("|").split("|")]
        if len(cells) != 6 or not all(cells):
            raise RuntimeError(f"Incomplete obligation row: {line}")
        name, spec, impl, evidence, gap, conformance = cells
        if name in rows or spec not in SPEC or impl not in IMPL:
            raise RuntimeError(f"Duplicate obligation or invalid status: {line}")
        evidence_links(catalog, name, spec, evidence)
        if (gap == "Closed") != (spec == "Closed"):
            raise RuntimeError(f"{name} Spec status and remaining proof work disagree")
        covered.update(
            target.partition("#")[0]
            for _, target in LINK.findall(evidence)
            if "#" in target
        )
        rows[name] = spec, impl, conformance
    changes = set(rows) ^ set(GROUPS)
    if changes:
        raise RuntimeError(
            f"Unreviewed change to obligation inventory: {sorted(changes)}"
        )
    # Each active module has a direct theorem or configured TLC property.
    # Ring 1 studies are indexed for Stage 2 and never support Ring 0 closure.
    section = register.partition("## Supporting proofs by group\n")[2].split(
        "\n## ", 1
    )[0]
    group_targets = {
        row[1]: f"#L{n}"
        for n, line in enumerate(register.splitlines(), 1)
        if (row := re.match(r"^\| ([A-Z]\d\d) \|", line))
    }
    for line in section.splitlines():
        if not line.startswith("| ["):
            continue
        parts = [p.strip() for p in line.strip("|").split("|")]
        backlink = LINK.fullmatch(parts[0])
        if (
            len(parts) != 2
            or not backlink
            or group_targets.get(backlink[1]) != backlink[2]
        ):
            raise RuntimeError(f"Incorrect group evidence backlink {parts[0]}")
        references = evidence_links(catalog, backlink[1], "Partial", parts[1])
        if not references:
            raise RuntimeError(f"Missing checked anchor for {backlink[1]}")
        covered.update(
            target.partition("#")[0]
            for _, target in LINK.findall(parts[1])
            if "#" in target
        )
    for entry in [
        *catalog.proofs.values(),
        *catalog.models.values(),
        *catalog.deferred.values(),
    ]:
        relative = entry.path.relative_to(ROOT).as_posix()
        if relative not in covered:
            raise RuntimeError(f"Missing register entry for {relative}")
    remaining = Readiness(
        *({k: r[i] for k, r in rows.items() if r[i] != "Closed"} for i in (0, 1))
    )
    for expected in remaining.summaries():
        if f"**{expected}**" not in register.partition("\n## ")[0]:
            raise RuntimeError(
                f"Stale obligation totals in COVERAGE.md. Expected {expected}"
            )
    for name, (spec, impl, conformance) in rows.items():
        decision = review["obligations"][name]
        if (spec, impl) != (decision["spec"], decision["impl"]):
            raise RuntimeError(f"{name} Spec or Impl differs from review.toml")
        if not conformance.startswith("**" + decision["layers"] + "** "):
            raise RuntimeError(f"{name} conformance layers differ from review.toml")
    protocol.check_map(catalog, review, register, evidence_links, LINK)
    return remaining


def check_labels(version):
    for path in sorted(ROOT.rglob("*")):
        if path.suffix not in {".md", ".lean", ".tla", ".cfg"}:
            continue
        if path.is_relative_to(ROOT / "history"):
            continue
        # Exclude tool release URLs from the architecture label check.
        text = path.read_text(encoding="utf-8")
        prose = re.sub(r"\]\(https?://[^)]+\)", "]", text)
        protocol.references(prose)
        labels = set(re.findall(r"\bv[0-9]+(?:\.[0-9]+)+\b", prose))
        stale = labels - {version}
        if stale:
            raise RuntimeError(
                f"Stale architecture label in {path.relative_to(ROOT)}: {sorted(stale)}"
            )
        if (
            path in {GUIDE, REGISTER, ROOT / "STORAGE.md", ROOT / "specs/README.md"}
            and version not in labels
        ):
            raise RuntimeError(
                f"Missing reviewed version {version} in {path.relative_to(ROOT)}"
            )


def check_inventory(catalog, review, *, recording=False):
    check_labels(review["version"])
    if set(MACHINES) != set(catalog.models):
        raise RuntimeError(
            "The Stage 1 suite must contain exactly the eight single-log TLC machines"
        )
    graph.inventory(catalog)
    oracle = catalog.select("oracle").proofs
    if "Oracle" not in oracle or "transport" not in oracle["Oracle"].audit:
        raise RuntimeError("Missing executable oracle driver or decision domains")
    # Only dependencies of the actual driver count. A disconnected file in
    # the same directory cannot satisfy the executable-oracle obligation.
    linked = {"Oracle"}
    for name in reversed(oracle):
        if name in linked:
            linked.update(oracle[name].imports)
    drivers = {n for n, p in oracle.items() if p.path.parent.name == "oracle"}
    missing = (KERNELS | SINGLE_LOG_DRIVERS | drivers) - linked
    if missing:
        raise RuntimeError(
            f"Unlinked decision domains in Oracle.lean: {sorted(missing)}"
        )
    if not catalog.models or any(
        not v.controls or not v.witnesses for v in catalog.models.values()
    ):
        raise RuntimeError("Missing models, controls or witnesses")
    remaining = open_obligations(catalog, review)
    guide = GUIDE.read_text(encoding="utf-8")
    if "](specs/README.md)" not in guide:
        raise RuntimeError("Missing proof index link in the guide")
    if any(review[key] not in guide for _, key in DOCUMENTS):
        raise RuntimeError("Guide does not match the reviewed input digests")
    check_links(recording=recording)
    return remaining
