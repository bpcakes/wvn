"""Cross-check selected decisions on entire finite Safe graphs, including off-witness edges."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from . import corpus, finite, oracle, projection


def wrapper(model):
    """Observe the original Next after it binds both ends of a transition.

    Support the reviewed Init / Work / terminal-stutter form. Evaluating
    the named predicates on an already bound edge avoids a second,
    independently maintained copy of the transition relation.
    """
    src = model.path.read_text(encoding="utf-8")
    work = re.search(r"^Work\s*==\s*(\w+(?:\s*\\/\s*\w+)*)\s*$", src, re.M)
    if not work or not re.search(r"^Spec\s*==\s*Init\s*/\\\s*\[\]\[Next\]_", src, re.M):
        raise RuntimeError(f"Unsupported Safe graph shape in {model.path.name}")
    actions = re.split(r"\s*\\/\s*", work[1])
    fields = corpus.variables(model)
    csv = ",".join(fields)
    source = "\n".join([
        "---- MODULE Observe ----", "EXTENDS Naturals, Sequences, FiniteSets, TLC",
        f"VARIABLES {csv}", f'S == INSTANCE {model.path.stem} WITH Mode <- "Safe"',
        f"vec == <<{csv}>>",
        r'Start == S!Init /\ PrintT(<<"WVNI",vec>>)',
        r"""Move == S!Next /\ PrintT(<<"WVNE",vec,vec',<<""" +
        ",".join("S!" + a for a in actions) + ">> >>)",
        "====", "",
    ])
    return source, actions, fields


def parse(out, actions, fields, states):
    """Count all generated states before deduplicating equal labeled transitions."""
    initial, sources, targets, terminal, edges = set(), set(), set(), set(), set()
    count = 0

    def state(raw):
        return corpus.compact(dict(zip(fields, raw["tuple"], strict=True)))

    for match in re.finditer(r'^<<[ \t]*"WVN[IE]",.*(?:\n[ \t]+.*)*', out, re.M):
        record = corpus.Value(match[0]).parse()["tuple"]
        count += 1
        a = state(record[1])
        if record[0] == "WVNI":
            initial.add(a)
            continue
        b = state(record[2])
        flags = record[3]["tuple"]
        if any(type(x) is not bool for x in flags):
            raise RuntimeError("Invalid Safe action mask")
        chosen = [tag for tag, hit in zip(actions, flags, strict=True) if hit]
        sources.add(a)
        targets.add(b)
        if a == b and not chosen:
            terminal.add(a)
        elif a != b and len(chosen) == 1:
            edges.add((a, chosen[0], b))
        else:
            raise RuntimeError(f"Ambiguous or missing action on a Safe edge {chosen}")
    totals = re.search(r"([\d,]+) states generated, ([\d,]+) distinct states found, "
                       r"0 states left on queue", out)
    if (not totals or tuple(int(x.replace(",", "")) for x in totals.groups()) != (count, states)
            or not initial or len(sources) != states or initial | targets != sources
            or terminal & {a for a, _, _ in edges}):
        raise RuntimeError("Incomplete Safe state graph or inconsistent terminal stutters")
    # Every changing edge must be reachable from an actual Init state.
    successors = {}
    for a, _, b in edges:
        successors.setdefault(a, set()).add(b)
    reached = set(initial)
    queue = list(reached)
    while queue:
        for b in successors.get(queue.pop(), ()):
            if b not in reached:
                reached.add(b)
                queue.append(b)
    if reached != sources:
        raise RuntimeError("Disconnected Safe graph")
    return sorted(initial), sorted(terminal), sorted(edges)


def observed(java, jar, model, search):
    name = model.path.stem
    source, actions, fields = wrapper(model)
    workers, fp, seed = search
    with tempfile.TemporaryDirectory(prefix="wvn-graph-") as work:
        root = Path(work)
        shutil.copyfile(model.path, root / model.path.name)
        (root / "Observe.tla").write_text(source, encoding="utf-8")
        (root / "Observe.cfg").write_text("INIT Start\nNEXT Move\n", encoding="utf-8")
        proc = subprocess.run(
            [java, "-Xmx512m", "-XX:+UseParallelGC", "-Djava.io.tmpdir=" + work, "-cp", jar,
             "tlc2.TLC", "-workers", workers, "-fp", fp, "-seed", seed, "Observe"],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
    if proc.returncode or "No error has been found." not in proc.stdout:
        raise RuntimeError(f"Safe graph observation failed for {name}\n" + proc.stdout[-1500:])
    initial, terminal, edges = parse(proc.stdout, actions, fields, model.states)
    cases = []
    compared = 0
    digest = hashlib.sha256()

    def include(value):
        digest.update(oracle.frame(corpus.compact(value).encode()))

    include([name, initial, terminal])
    for i, (src, action, dst) in enumerate(edges, 1):
        include([src, action, dst])
        selected = list(projection.decisions(name, action, json.loads(src), json.loads(dst),
                                            f"{name} edge {i}"))
        compared += bool(selected)
        for label, request, response in selected:
            include([request.hex(), response.hex()])
            cases.append((label, request, response))
    if name in finite.MODELS:
        if compared != len(edges):
            raise RuntimeError(f"Incomplete outgoing transition comparison for {name}")
        for i, (op, args, expected) in enumerate(finite.observations(name, actions, initial, terminal, edges)):
            request = oracle.encode([1, op, *args])
            response = oracle.encode([1, 0, expected])
            include([request.hex(), response.hex()])
            cases.append((f"{name} graph {i} op={op}", request, response))
    if name == "SweepRace":
        if compared != len(edges):
            raise RuntimeError("Incomplete Landing edge coverage")
        disabled = list(projection.disabled(initial, terminal, edges))
        if len(disabled) + len(edges) != model.states * len(projection.EVENTS):
            raise RuntimeError("Incomplete Landing action complement")
        expansions = list(projection.atomic(initial, terminal, edges))
        if len(expansions) != model.states:
            raise RuntimeError("Incomplete Landing L3 expansion coverage")
        for extra in (disabled, expansions):
            for _, request, response in extra:
                include([request.hex(), response.hex()])
            cases.extend(extra)
    evidence = dict(edges=len(edges), compared=compared, cases=len(cases), sha256=digest.hexdigest())
    return evidence, cases


def summaries(suite):
    for name, model in suite.models.items():
        p = model.projection
        if p:
            yield (f"PASS Safe graph {name}  {p['compared']}/{p['edges']} changing edges compared, "
                   f"{p['cases']} Lean decisions, SHA-256 {p['sha256']}")


def inventory(suite):
    names = {name for name, model in suite.models.items() if model.projection}
    if (names != projection.ADAPTERS.keys() or names != finite.MODELS.keys()
            or {m.number for m in finite.MODELS.values()} != set(range(len(names)))
            or any(suite.models[n].projection["compared"] != suite.models[n].projection["edges"]
                   for n in names)):
        raise RuntimeError("Safe graph inventory differs from the decision adapters")
    return sorted(names)


def fixtures(java, jar, suite, search):
    for name in inventory(suite):
        model = suite.models[name]
        evidence, cases = observed(java, jar, model, search)
        if evidence != model.projection:
            raise RuntimeError(f"Review the {name} Safe graph and decisions. Observed {evidence}")
        yield from cases
