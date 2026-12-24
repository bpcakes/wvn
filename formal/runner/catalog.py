"""Read the reviewed inventory and derive the Lean build order from imports."""

from collections import Counter
from dataclasses import dataclass, field
from graphlib import CycleError, TopologicalSorter
import hashlib
from pathlib import Path
import re
import tomllib
import shutil

from .rings import MODULES
from . import GLOSSARY, PROTOCOL, RFC, ROOT, VECTORS


# One source list for input freshness, scope pins and the reader guide.
DOCUMENTS = (
    (RFC, "rfc_sha256"),
    (GLOSSARY, "glossary_sha256"),
    (PROTOCOL, "protocol_sha256"),
    (VECTORS, "vectors_sha256"),
)


@dataclass(frozen=True)
class Proof:
    path: Path
    namespace: str
    audit: tuple[str, ...]
    imports: tuple[str, ...]


@dataclass(frozen=True)
class Model:
    path: Path
    scope: str
    states: int
    progress: tuple[str, ...]
    witnesses: tuple[str, ...]
    controls: dict[str, str]
    invariants: tuple[str, ...]
    projection: dict | None = None
    helpers: tuple[Path, ...] = ()

    def install(self, directory):
        for source in (self.path, *self.helpers):
            shutil.copyfile(source, Path(directory) / source.name)


@dataclass(frozen=True)
class Companion:
    module: str
    path: Path
    audit: tuple[str, ...]
    namespace: str

    def load(self):
        return proof(
            self.path, {"namespace": self.namespace, "audit": list(self.audit)}
        )


def companions():
    """Inventory the registered Ring 1 files without loading their proofs."""
    manifest = ROOT / "specs/modules.toml"
    rows = tomllib.loads(manifest.read_text(encoding="utf-8"))
    fields(rows, MODULES, manifest.name)
    files = {}
    for module, section in rows.items():
        if not isinstance(section, dict) or not section:
            raise RuntimeError(f"Missing proof inventory for {module}")
        for key, row in section.items():
            fields(row, {"area", "namespace", "audit"}, f"{module}.{key}")
            names([row["area"]], module, pattern=r"[a-z][a-z0-9_]*")
            names([key], module, pattern=r"[A-Za-z][A-Za-z0-9_]*")
            names([row["namespace"]], module, pattern=r"\w+(?:\.\w+)*")
            audit = names(row["audit"], module, pattern=r"[\w']+")
            if key in files:
                raise RuntimeError(f"Duplicate module proof {key}")
            path = manifest.parent / row["area"] / (key + ".lean")
            files[key] = Companion(module, path, audit, row["namespace"])
    return files


@dataclass
class Catalog:
    areas: dict[str, str]
    proofs: dict[str, Proof]
    models: dict[str, Model]
    deferred: dict[str, Companion] = field(default_factory=dict)

    def stage2(self, module=None):
        """Compile only the selected companion studies and their dependencies."""
        if module is not None and module not in MODULES:
            raise RuntimeError(f"Unknown Ring 1 module {module}")
        selected = {
            n: p.load()
            for n, p in self.deferred.items()
            if module is None or module == p.module
        }
        if not selected:
            raise RuntimeError("Missing selected Ring 1 studies")
        ordered = build_order({**self.proofs, **selected})
        needed = set(selected)
        for n in reversed(ordered):
            if n in needed:
                needed.update(ordered[n].imports)
        return {n: p for n, p in ordered.items() if n in needed}

    def companion_digest(self, module=None):
        paths = [
            p.path
            for p in self.deferred.values()
            if module is None or module == p.module
        ]
        return fingerprint(paths)

    def select(self, area):
        """Keep an area's TLC models and the transitive imports of its proofs."""
        if area is None:
            return self
        if area not in self.areas:
            raise RuntimeError(
                f"Unknown area {area!r}. Choose from {', '.join(self.areas)}"
            )
        needed = {name for name, p in self.proofs.items() if p.path.parent.name == area}
        # In reverse dependency order each parent contributes its imports
        # before those imports are visited, including across area boundaries.
        for name in reversed(self.proofs):
            if name in needed:
                needed.update(self.proofs[name].imports)
        return Catalog(
            {area: self.areas[area]},
            {n: p for n, p in self.proofs.items() if n in needed},
            {n: m for n, m in self.models.items() if m.path.parent.name == area},
        )


def fields(table, required, label, optional=()):
    if not isinstance(table, dict):
        raise RuntimeError(f"{label} must be a table")
    missing = set(required) - table.keys()
    extra = table.keys() - set(required) - set(optional)
    if missing or extra:
        raise RuntimeError(
            f"{label} has missing fields {sorted(missing)} or unexpected fields {sorted(extra)}"
        )


def names(items, label, *, pattern=r"[A-Za-z_]\w*", empty=False):
    if (
        not isinstance(items, list)
        or not (items or empty)
        or not all(isinstance(s, str) and re.fullmatch(pattern, s) for s in items)
    ):
        raise RuntimeError(f"Invalid or missing names in {label}")
    if len(set(items)) != len(items):
        raise RuntimeError(f"Duplicate names in {label}")
    return tuple(items)


def description(value, label):
    if not isinstance(value, str) or not value.strip() or len(value.splitlines()) != 1:
        raise RuntimeError(f"Expected a single line of text in {label}")


def proof(path, data):
    fields(data, {"namespace", "audit"}, path.name)
    ns = data["namespace"]
    if not isinstance(ns, str) or not re.fullmatch(
        r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", ns
    ):
        raise RuntimeError(f"Invalid Lean namespace for {path.name}")
    audit = names(data["audit"], path.name, pattern=r"[\w']+")
    source = path.read_text(encoding="utf-8")
    imports = re.findall(r"^[ \t]*(?:public\s+)?import[ \t]+([\w.]+)", source, re.M)
    local = tuple(i for i in imports if i.split(".")[0] not in {"Init", "Std", "Lean"})
    if not re.search(r"^namespace\s+" + re.escape(ns) + r"\s*$", source, re.M):
        raise RuntimeError(f"Namespace {ns} missing in {path.name}")
    declarations = re.findall(
        r"^[ \t]*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([^\s(:{]+)",
        source,
        re.M,
    )
    unknown = set(declarations) - set(audit)
    if unknown:
        raise RuntimeError(
            f"Unregistered Lean theorems in {path.name}: {sorted(unknown)}"
        )
    printed = re.findall(r"^[ \t]*#print[ \t]+axioms[ \t]+(\S+)", source, re.M)
    if Counter(printed) != Counter(audit):
        raise RuntimeError(
            f"Missing or unexpected #print axioms entries in {path.name}"
        )
    return Proof(path, ns, audit, local)


def auxiliaries(model_path, spec, declared):
    """Pin each local library by its Repository path and imported name."""
    paths = names(
        declared,
        model_path.name,
        pattern=r"[a-z][a-z0-9_]*/[A-Za-z][A-Za-z0-9_]*\.tla",
        empty=True,
    )
    sources = tuple(ROOT / "specs" / p for p in paths)
    imported = set()
    for line in re.findall(r"^EXTENDS +(.+)$", spec, re.M):
        imported.update(name.strip() for name in line.split(","))
    standard = {"Naturals", "Integers", "FiniteSets", "Sequences", "TLC"}
    if imported - standard != {p.stem for p in sources} or len(
        imported - standard
    ) != len(sources):
        raise RuntimeError(f"Unregistered or unused TLA+ library for {model_path.name}")
    for source in sources:
        text = source.read_text(encoding="utf-8")
        if not re.search(r"^-+\s*MODULE\s+" + source.stem + r"\s*-+", text, re.M):
            raise RuntimeError(f"Incorrect TLA+ library name in {source.name}")
        if re.search(r"^\s*(?:CONSTANTS?|VARIABLES?|ASSUME|AXIOM)\b", text, re.M):
            raise RuntimeError(f"Expected a stateless TLA+ library in {source.name}")
    return sources


def model(path, data):
    fields(
        data,
        {"scope", "states", "progress", "witnesses", "controls"},
        path.name,
        {"invariants", "projection", "helpers"},
    )
    description(data["scope"], f"{path.name} scope")
    if type(data["states"]) is not int or data["states"] <= 0:
        raise RuntimeError(f"Invalid distinct state count in {path.name}")
    controls = data["controls"]
    if not isinstance(controls, dict) or "Safe" in controls:
        raise RuntimeError(f"Invalid controls in {path.name}")
    names(list(controls), f"{path.name} controls")
    for mode, invariant in controls.items():
        names([invariant], f"{path.stem}.{mode} invariant")
    progress = names(data["progress"], f"{path.name} progress")
    witnesses = names(data["witnesses"], f"{path.name} witnesses")
    extra = names(data.get("invariants", []), f"{path.name} invariants", empty=True)
    spec = path.read_text(encoding="utf-8")
    if not re.search(r"^-+\s*MODULE\s+" + path.stem + r"\s*-+", spec, re.M):
        raise RuntimeError(f"TLA+ module name must match {path.name}")
    for mode in controls:
        if f'"{mode}"' not in spec:
            raise RuntimeError(f"Missing control {path.stem}.{mode}")
    definitions = set(re.findall(r"^(\w+)\s*==", spec, re.M))
    checks = {"TypeOK", *controls.values(), *extra}
    missing = {"Spec", *checks, *progress, *witnesses} - definitions
    if missing:
        raise RuntimeError(f"Missing TLC checks in {path.name}: {sorted(missing)}")
    overlaps = (set(witnesses) & (checks | set(progress))) | (checks & set(progress))
    if overlaps:
        raise RuntimeError(f"Conflicting TLC checks in {path.name}: {sorted(overlaps)}")
    required = ["SPECIFICATION Spec", 'CONSTANT Mode = "Safe"']
    required.extend("INVARIANT " + n for n in checks)
    required.extend("PROPERTY " + n for n in progress)
    cfg = path.with_suffix(".cfg")
    if sorted(cfg.read_text(encoding="utf-8").splitlines()) != sorted(required):
        raise RuntimeError(f"{cfg.name} differs from the reviewed checks or bounds")
    projection = data.get("projection")
    if projection is not None:
        counts = {"edges", "compared", "cases"}
        if not isinstance(projection, dict):
            raise RuntimeError(f"Expected a projection table in {path.name}")
        fields(projection, counts | {"sha256"}, path.name)
        if (
            any(type(projection[k]) is not int or projection[k] < 1 for k in counts)
            or projection["compared"] > min(projection["edges"], projection["cases"])
            or not isinstance(projection["sha256"], str)
            or not re.fullmatch(r"[a-f0-9]{64}", projection["sha256"])
        ):
            raise RuntimeError(
                f"Invalid Safe graph projection counts or digest in {path.name}"
            )
    return Model(
        path,
        data["scope"],
        data["states"],
        progress,
        witnesses,
        controls,
        extra,
        projection,
        auxiliaries(path, spec, data.get("helpers", [])),
    )


def build_order(proofs):
    graph = {name: p.imports for name, p in proofs.items()}
    for name, imports in graph.items():
        missing = set(imports) - graph.keys()
        if missing:
            raise RuntimeError(
                f"Unregistered imports in {name}.lean: {sorted(missing)}"
            )
    try:
        return {name: proofs[name] for name in TopologicalSorter(graph).static_order()}
    except CycleError as exc:
        raise RuntimeError("Lean import cycle: " + " -> ".join(exc.args[1])) from exc


def load():
    areas, proofs, models = {}, {}, {}
    expected = set()
    for path in sorted((ROOT / "specs").glob("*/suite.toml")):
        area = path.parent.name
        if not re.fullmatch(r"[a-z][a-z0-9_]*", area):
            raise RuntimeError(f"Invalid area name {area}")
        suite = tomllib.loads(path.read_text(encoding="utf-8"))
        fields(suite, {"title"}, path, {"lean", "tlc"})
        description(suite["title"], f"{path} title")
        areas[area] = suite["title"]
        if not (suite.get("lean") or suite.get("tlc")):
            raise RuntimeError(f"No proofs or models registered in {path}")
        expected.add(path)
        for key, suffix, inventory, parse in (
            ("lean", ".lean", proofs, proof),
            ("tlc", ".tla", models, model),
        ):
            entries = suite.get(key, {})
            if not isinstance(entries, dict):
                raise RuntimeError(f"{path} requires a {key} table")
            for name in sorted(entries):
                if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
                    raise RuntimeError(f"Invalid module name {name!r} in {path}")
                if name in inventory:
                    raise RuntimeError(f"Duplicate {key} module {name} in {area}")
                source = path.with_name(name + suffix)
                inventory[name] = parse(source, entries[name])
                expected.add(source)
                if key == "tlc":
                    expected.add(source.with_suffix(".cfg"))
                    expected.update(inventory[name].helpers)
    if not areas:
        raise RuntimeError("No formal suites found")
    deferred = companions()
    if set(deferred) & set(proofs):
        raise RuntimeError("Ring 1 studies cannot also be Stage 1 proofs")
    expected.update(p.path for p in deferred.values())
    actual = set()
    for p in ROOT.rglob("*"):
        if p.is_symlink():
            raise RuntimeError(
                f"Use one canonical file, found symlink {p.relative_to(ROOT)}"
            )
        if p.is_relative_to(ROOT / "history"):
            continue
        if p.suffix.lower() in {".lean", ".tla", ".cfg"} or p.name == "suite.toml":
            actual.add(p)
    if actual != expected:
        delta = sorted(str(p.relative_to(ROOT)) for p in actual ^ expected)
        raise RuntimeError(f"Unregistered or missing formal files: {delta}")
    return Catalog(areas, build_order(proofs), models, deferred)


def inputs():
    """Hash every active input, including a new, unregistered file during a run."""
    deferred = {p.path for p in companions().values()}
    files = [file for file, _ in DOCUMENTS] + [ROOT / "lean-toolchain"]
    for path in ROOT.rglob("*"):
        if path.is_symlink():
            raise RuntimeError(f"Unexpected symlink {path.relative_to(ROOT)}")
        if path.is_relative_to(ROOT / "history") or path in deferred:
            continue
        if path.suffix.lower() in {".lean", ".tla", ".cfg", ".md", ".py", ".toml"}:
            files.append(path)
    return fingerprint(files)


def fingerprint(files):
    digest = hashlib.sha256()
    for path in sorted(files):
        digest.update(path.relative_to(ROOT.parent).as_posix().encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()
