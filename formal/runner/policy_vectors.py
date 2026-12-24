"""Source and compiled policy correspondence (PS-WIRE-POL-02).

TOML syntax belongs to tomllib. For the two Digest declarations these
fixtures use the tagged string form and supply typed bytes to the oracle.
"""

from copy import deepcopy
import re
import tomllib

from . import core_wire as w
from .content_fixtures import GEAR, observation, preimage
from .log_fixtures import FixtureKey, digest, named
from .wire import encode, require


def typed(source):
    try:
        doc = tomllib.loads(source.decode("utf-8"))

        def ident(x):
            alg, sep, data = x.rpartition(":")
            if not re.fullmatch(r"[a-fA-F0-9]{64}|[a-fA-F0-9]{96}|[a-fA-F0-9]{128}", data):
                raise ValueError("Digest bytes")
            width = {64: 1, 96: 2, 128: 3}[len(data)]
            if sep and alg != str(width):
                raise ValueError("Digest algorithm")
            return [width, bytes.fromhex(data)]

        for t in doc.get("checks", {}).values():
            if "check_spec_digest" in t:
                t["check_spec_digest"] = ident(t["check_spec_digest"])
            if "approved_env_fingerprints" in t:
                t["approved_env_fingerprints"] = list(
                    map(ident, t["approved_env_fingerprints"])
                )
            for name in ("drivers", "driver_paths"):
                if not isinstance(t.get(name), dict):
                    continue
                for path, obj in t[name].items():
                    if isinstance(obj, str):
                        t[name][path] = [ident(obj), None]
                        continue
                    if not isinstance(obj, dict) or set(obj) - {"digest", "executable"}:
                        return b""
                    mask = obj.get("executable")
                    if "digest" not in obj or type(mask) is not bool:
                        return b""
                    t[name][path] = [ident(obj["digest"]), mask]
        return encode(doc)
    except (ValueError, TypeError, AttributeError, UnicodeDecodeError):
        return b""


def declarations():
    """Every setting, missing table, unknown field and alias is exercised."""
    key = [1, b"d" * 32]
    code = encode(
        [
            1,
            "a",
            ["test"],
            True,
            False,
            False,
            True,
            {"test.sh": [key, True]},
            ["src/**"],
            3,
            1,
        ]
    )
    spec = named("check-spec", code)
    env = [1, b"e" * 32]
    check = [spec, "linux", 1, ["primary"], [env], 60, 3]
    branch = [False, False, 8, 4, 0, [0, 1, 2], True, True, ["a"], ["a"], ["regen"]]
    policy = [
        1,
        [0, 1, 2, 3, 4, 5],
        2,
        ["cache"],
        ["local"],
        {"a": check},
        {"regen": [2, "a", ["Cargo.lock"], 0]},
        {"main": branch},
        {"beta": [["main"], "a", ["a"], 0]},
        [["payroll", "main", ["test"], 0]],
        [["*.zip", 1]],
    ]
    raw = encode(policy)
    require(w.policy(w.canonical(raw)), "full source policy")
    doc = tomllib.loads("""
policy_owners = ["GlobalAdmin", "RepoAdmin", "Lead", "HumanReviewer", "PolicyOwner", "ReleaseOwner"]
min_break_glass_owners = 2
slot_preserve_caches = ["cache"]
slot_local_projections = ["local"]
[branches.main]
auto_enqueue = false
auto_land = false
max_batch_size = 8
max_parallel_lanes = 4
assurance = "guided"
approver_roles = [0,1,2]
require_human_sponsor = true
independent_sponsor_approval = true
ready_checks = ["a"]
landing_checks = ["a"]
carry_forward = ["regen"]
[checks.a]
platform = "linux"
assurance = "protected"
variants = ["primary"]
max_age_ms = 60
min_discovered_tests = 3
command_argv = ["test"]
strict_inputs = true
is_diff_relative = false
git_bundle_base = false
idempotent_hermetic_dup_safe = true
driver_paths = ["test.sh"]
scope_rules = ["src/**"]
flake_retries = 1
[regenerators.regen]
tier = 2
check_id = "a"
allowed_paths = ["Cargo.lock"]
lock_format = "cargo"
[releases.beta]
source_branches = ["main"]
build_check_id = "a"
release_checks = ["a"]
on_release_check_failure = "alert_only"
[[consumers]]
downstream_repo = "payroll"
downstream_branch = "main"
check_ids = ["test"]
mode = "required"
[[export_rules]]
glob = "*.zip"
mode = "skip"
""")
    doc["checks"]["a"].update(check_spec_digest=spec, approved_env_fingerprints=[env])
    data = [[spec, code]]
    facts = [observation(1, preimage(11, code))]

    def case(x, want=True, *, config=raw, records=data, obs=facts):
        return 388, [config, encode(x), records, obs], want

    yield case(doc)
    yield case({}, False)
    yield case(doc, False, records=[])
    yield case(doc, False, obs=[])
    yield case(doc, False, records=[[spec, code + b"x"]])
    yield case(doc, False, config=raw + b"x")
    yield case(doc, None, obs=[*facts, [1, facts[0][1], key[1]]])
    yield case({"unknown": {}}, False)
    yield case({"policy": dict(policy_owners=[0])}, False)

    # Verify both directions. No field may be invented in either source.
    for name, value in doc.items():
        absent = deepcopy(doc)
        del absent[name]
        yield case(absent, False)
        yield case({name: value}, False)
        if isinstance(value, dict):
            target, fields = next(iter(value.items()))
            yield case({**doc, name: {"unlisted": fields}}, False)
            yield case({**doc, name: {target: {}}}, False)
            for k, v in fields.items():
                for change in (None, "alias", "wrong"):
                    changed = deepcopy(doc)
                    row = changed[name][target]
                    del row[k]
                    if change == "alias":
                        row[k + "_"] = v
                    if change == "wrong":
                        row[k] = True if type(v) is int else 1 if type(v) is bool else False
                    default = k in {
                        "platform", "assurance" if name == "checks" else "other",
                        "is_diff_relative", "git_bundle_base", "idempotent_hermetic_dup_safe",
                        "command_argv", "auto_enqueue", "auto_land", "max_batch_size",
                        "max_parallel_lanes", "approver_roles", "on_release_check_failure"
                    }
                    yield case(changed, change is None and default)
            yield case({**doc, name: {target: False}}, False)
        elif name in ("consumers", "export_rules"):
            row = value[0]
            for k in row:
                yield case({**doc, name: [dict(row, **{k: None})]}, False)
            yield case({**doc, name: [dict(row, other=True)]}, False)
            yield case({**doc, name: []}, False)
        else:
            yield case({**doc, name: None}, False)

    for section, ident, from_key, to_key in (
        ("checks", "a", "command_argv", "command"),
        ("checks", "a", "driver_paths", "drivers"),
        ("branches", "main", "carry_forward", "approval_carry_forward"),
    ):
        changed = deepcopy(doc)
        row = changed[section][ident]
        row[to_key] = row[from_key]
        yield case(changed, False)
        del row[from_key]
        yield case(changed)
    for k, v in doc["branches"]["main"].items():
        yield case({**doc, k: v}, False)
        altered = deepcopy(doc)
        altered[k] = altered["branches"]["main"].pop(k)
        yield case(altered)
        yield case({**altered, k: None}, False)
    alias = deepcopy(doc)
    alias["release_tracks"] = alias.pop("releases")
    yield case(alias)
    yield case({**doc, "release_tracks": doc["releases"]}, False)

    def revise(**args):
        changed = deepcopy(doc)
        replaced = changed["checks"]["a"]
        for k, v in args.items():
            if v is None:
                replaced.pop(k, None)
            else:
                replaced[k] = v
        return changed

    yield case(revise(driver_paths=["test.sh", "test.sh"]), False)
    for pin, allowed in ((True, True), (False, False), (None, True), (1, False)):
        yield case(revise(driver_paths=None, drivers={"test.sh": [key, pin]}), allowed)
    yield case(revise(check_spec_digest=None, driver_paths=None, drivers={"test.sh": [key, True]}))
    # A non-executable entry may only be declared with an explicit false bit.
    changed = w.canonical(code)
    changed[7] = {"test.sh": [key, False]}
    script = encode(changed)
    sid = named("check-spec", script)
    candidate = deepcopy(policy)
    candidate[5]["a"][0] = sid
    for bit in (None, True, False, 0):
        src = revise(check_spec_digest=sid, driver_paths=None, drivers={"test.sh": [key, bit]})
        yield case(src, bit is False, config=encode(candidate), records=[[sid, script]],
                   obs=[observation(1, preimage(11, script))])
    yield case(revise(check_spec_digest=None, command_argv=None), False)
    yield case(revise(strict_inputs=None, command_argv=None), False)
    yield case(revise(check_spec_digest=None), False)
    bare = revise(**{k: None for k in ("command_argv", "driver_paths", "strict_inputs",
                  "is_diff_relative", "git_bundle_base", "idempotent_hermetic_dup_safe",
                  "scope_rules", "flake_retries")})
    yield case(bare, records=[], obs=[])
    yield case(revise(**{"approved_env_fingerprints": None}), False)
    yield case(revise(variants=None), False)
    yield case(revise(assurance=True), False)
    yield case(revise(max_age_ms=True), False)
    yield case(revise(strict_inputs=1), False)
    yield case(revise(approved_env_fingerprints=[key]), False)
    yield case(revise(check_spec_digest=key), False)
    yield case(revise(min_discovered_tests=2), False)
    yield case(revise(driver_paths=[]), False)
    simple = [1, [0], 1, [], [], {}, {}, {
        "main": [False, False, 8, 4, 1, [0, 1, 2], False, False, [], [], []]
    }, {}, [], []]
    yield case({}, config=encode(simple))
    nested = typed(b'branches = {main = {approver_roles = [0,\n# in an array\n1,2,\n]}}\n')
    require(nested, "nested multiline TOML array")
    yield 388, [encode(simple), nested, [], []], True
    for bad_text in (
        b'branches = {main = {approver_roles = [0,1,2],}}\n',
        b'branches = {main = {\nassurance = 1}}\n',
        b'branches = { # outside array\nmain = {assurance = 1}}\n',
        b'heads = 14:36\n', b'heads = 00:00:00\n', b'h = 0.0\n',
        b'h = 2026-03-01\n', b'k = "\\x61"\n', b'k = "\\e"\n',
    ):
        syntax = typed(bad_text)
        require(not syntax, "TOML 1.0 closed value types")
        yield 388, [encode(simple), syntax, [], []], None
    for k, v in (("ready_checks", ["a"]), ("require_human_sponsor", True),
                 ("min_break_glass_owners", 2), ("auto_land", True)):
        yield case({k: v}, False, config=encode(simple))


def variant(k, source):
    if k == "inline_arrays":
        return source.replace(
            "[branches.main]\nassurance = 0\napprover_roles = [0,1,2]\n",
            "branches = { main = { assurance=0, approver_roles=[0,\n# comment\n1,2,\n] } }\n",
        )
    if k in ("check_spec_digest", "approved_env_fingerprints"):
        return re.sub(
            k + r".*", lambda m: re.sub(r"[0-9a-f]{64}", "ab" * 32, m.group()), source
        )
    if k == "variants":
        return source.replace('["default"]', '["other"]')
    if k == "baseline":
        return source
    return source + 'strict_inputs = true\nscope_rules = ["**/*.rs"]\n' + k + ' = ["other"]\n'


def documents(tool, temp, f, *, cached=None):
    """The source and CBOR are real files in the newly signed revisions.

    Check acceptance independently. Require the exact pinned behavior in
    a separate comparison so a changed reference forces a new review.
    """
    from .branch_vectors import Branch
    from .consumer_vectors import build, pinned
    from .receipt_vectors import observations

    queue = Branch(tool, temp, f)
    queue.repo = "payroll"
    keys = [
        FixtureKey(tool, temp, a, label)
        for a, label in (
            (2, "alice_root"),
            (1, "bob_rotated_mldsa"),
            (1, "node_primary_mldsa"),
        )
    ]
    for k, rejection in (
        ("baseline", None),
        ("inline_arrays", None),
        ("check_spec_digest", "check_spec_digest disagrees"),
        ("approved_env_fingerprints", "approved_env_fingerprints disagrees"),
        ("driver_paths", "drivers disagrees with CheckSpec"),
        ("variants", "variants disagrees"),
        ("command_argv", "command disagrees with CheckSpec"),
    ):

        def contents(repo, source):
            return variant(k, source) if repo == "payroll" else source

        if cached is not None:
            current = cached(k)
        else:
            current = build(f, *keys, 1, declarations=contents)
            reason = (
                "ERR_POLICY_TOML_CBOR_MISMATCH: [checks.rust:compile]." + rejection
                if rejection
                else None
            )
            if k in ("command_argv", "driver_paths"):
                reason = (
                    "ERR_POLICY_TOML_CBOR_MISMATCH: [checks.rust:compile] " + rejection
                )
            reference = pinned(temp, current, 0, denial=reason)
            require(
                reference == (reason is None), "policy declaration reference changed"
            )
        packs, members, facts, decoder = observations(current, "payroll")
        sources = [
            [list(it) for it in packs.items()],
            [],
            list(facts.values()),
            decoder,
            GEAR,
            [],
        ]
        tree_id = w.canonical(current.frames[4])[3][1][2][2]
        root = w.canonical(members[(*tree_id, 1)])
        subtree = root[3][0][1][1][0]
        files = {".wvn/" + p: a for p, a in w.canonical(members[(*subtree, 1)])[3]}
        text = members[(*files[".wvn/policy.toml"][1][0], 3)]
        raw = members[(*files[".wvn/policy.cbor"][1][0], 3)]
        cfg = named("policy", raw)
        spec = dict(w.canonical(raw)[5].items)["rust:compile"][0]
        data = members[(*spec, 11)]
        syntax = typed(text)
        require(
            syntax and cfg == w.canonical(current.frames[-1])[3][1][2][1][4],
            "source and compiled landing policy",
        )
        yield (
            388,
            [raw, syntax, [[spec, data]], [observation(1, preimage(11, data))]],
            rejection is None,
        )

        def admit(want=None, *, reader=sources, after=files, content=text, doc=syntax):
            return (
                389,
                [b"payroll", 1, reader, encode({}), encode(after), content, doc],
                want,
            )

        yield admit([cfg] if rejection is None else None)
        # Bind the same TOML decision to the exact candidate header, root
        # and path. A malformed source cannot use the bootstrap fallback.
        pub = w.canonical(current.frames[4])[3][1][2]
        for branch in ("main", "unconfigured"):
            op = [0, [1, branch, pub[0], pub[1], None, None]]
            cmd = queue.client(16, [op], "queue_policy_" + k + branch)
            result = [True, branch == "main"] if rejection is None else None
            yield 389, [encode(cmd), None, sources, text, syntax], result
        if k == "baseline":
            # Only (PublishRevision, origin=0, new_status=0) defers
            # source equivalence. A checked kind 13 opening is still
            # mandatory for every present compiled file.
            draft = {".wvn/policy.toml": files[".wvn/policy.toml"]}
            for tag in (10, 12, 16, 17):
                for origin in (0, 1, 3, 5, 6):
                    for state in (0, 1, 2):
                        context = [tag, origin, state]
                        defer = context == [10, 0, 0]
                        for item, result in (
                            (admit(), [cfg]),
                            (admit(after=draft), [] if defer else None),
                            (admit(doc=b""), [cfg] if defer else None),
                            (admit(reader=[sources[0], [cfg], *sources[2:]]), None),
                        ):
                            yield 389, item[1] + context, result
            for extra in ([11, 0, 0], [10, 7, 0], [10, 0, 3]):
                yield 389, admit()[1] + extra, None
            # Compiling exactly the same bytes from a prior source-only
            # draft establishes the first binding.
            initial = admit()[1]
            yield 389, [*initial[:3], encode(draft), *initial[4:], 10, 1, 1], [cfg]
            yield admit(content=text + b" ")
            for malformed in (b"", b"\x80", typed(b"a=\n")):
                yield admit(doc=malformed)
            for hidden in [digest(text), digest(raw), cfg]:
                yield admit(reader=[sources[0], [hidden], *sources[2:]])
            for path in files:
                for i in [2, 3]:
                    altered = deepcopy(files)
                    altered[path][1][i] = True
                    yield admit(after=altered)



def enqueue(tool, temp, base, *, probe=True, emit=None):
    """Fork before any branch tip exists. Only the candidate can name the branch."""
    from .branch_vectors import Branch
    from .consumer_vectors import pinned
    from .log_fixtures import signed_branch
    from .receipt_vectors import observations

    b = Branch(tool, temp, base)
    for repo, tag, body in w.canonical(base.frames[4])[3]:
        require(tag == 10 and repo in {"acme", "payroll"}, "publication prefix")
        b.repo = repo
        change, rev, root = body[:3]
        for branch in ("main", "unconfigured"):
            op = [0, [1, branch, change, rev, None, None]]
            cmd = b.client(16, [op], "queue_policy")
            signed = signed_branch(
                base, 6, [(1230, [cmd])], b.media, b.requests, b.alice, b.writer
            )
            if branch == "main":
                packs, members, facts, codec = observations(signed, repo)
                source = [
                    [list(it) for it in packs.items()], [], list(facts.values()), codec, GEAR, []
                ]
                cfg, = ([a, d] for a, d, k in members if k == 13)
                declared = w.canonical(members[(*cfg, 13)])
                names = dict(declared[7].items)
                top = dict(w.canonical(members[(*root, 1)])[3])
                require(set(names) == {"main"}, "one configured branch")
                require((".wvn" in top) == (repo == "acme"), "policy presence")
                if repo == "acme":
                    sub = top[".wvn"][1][0]
                    file = dict(w.canonical(members[(*sub, 1)])[3])["policy.cbor"]
                    blob = file[1][0]
                    require(members[(*blob, 3)] == members[(*cfg, 13)] and
                            declared[5].items, "non-bootstrap compiled policy")

            # A bootstrap fallback on one side cannot waive the candidate's branch map.
            expected = repo == "payroll" or branch in names
            if probe:
                for view in (0, 1 if repo == "acme" else 2):
                    reason = (None if expected else
                              f"ERR_UNCONFIGURED_BRANCH: branch {branch!r} missing from candidate PolicyConfig.branches")
                    require(pinned(temp, signed, view, denial=reason) == expected,
                            "Enqueue policy and pinned replay must agree")
                if emit:
                    emit(repo, branch, expected)

            def cut(active, result, *, hidden=(), entry=cmd):
                reader = [source[0], list(hidden), *source[2:]]
                return 389, [encode(entry), active, reader, b"", b""], result

            yield cut(None, [True, expected])
            yield cut(cfg, [expected, expected])
            if branch == "main":
                for hidden in (rev, root):
                    yield cut(None, None, hidden=[hidden])
                if repo == "acme":
                    for hidden in (sub, blob, cfg):
                        yield cut(None, None, hidden=[hidden])
                yield cut(root, None)
                wrong = deepcopy(cmd)
                wrong[2][0][1][2] = "chg_other"
                yield cut(None, None, entry=wrong)
                yield cut(None, None, entry=[repo, tag, body])
