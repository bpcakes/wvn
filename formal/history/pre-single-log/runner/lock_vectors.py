"""Independent graph closure, version binding and Tier 2 fixtures."""
from itertools import product

from .protocol_vectors import change
from .wave3_vectors import LOCK
from .wire import encode


def closure(es, roots):
    # Work-list traversal independent of the Lean saturation schedule.
    result = set()
    todo = list(roots)
    while todo:
        node = todo.pop()
        if node not in result:
            result.add(node)
            todo.extend(e[1] for e in es if e[0] == node)
    return result


def saturation():
    for mask in range(512):
        edges = [[n//3, n % 3] for n in range(9) if mask & (1 << n)]
        roots = [mask % 3]
        live = closure(edges, roots)
        for claim in (sorted(live, reverse=True), sorted(live ^ {1}), [*live, *roots], []):
            yield 180, [edges, roots, claim], len(claim) == len(set(claim)) and set(claim) == live
    for n in (0, 1, 7, 31):
        edges = [[i, i+1] for i in range(n)]
        for roots in ([], [0], [n], [n//2, n]):
            yield 180, [edges, roots, sorted(closure(edges, roots))], True


def binding():
    for f in (0, 1):
        for size in (1, 39, 40, 41, 63, 64, 65):
            for digit in ("a", "F", "0", "t"):
                oid = digit*size
                valid = size in (40, 64) and digit != "t"
                body = change(LOCK, [1], f)
                body[2][1][1][2:] = ["git+repo#"+oid, oid]
                yield 181, [[encode(body), [b"a", b"b"], [b"a"]]], [f, 2, 1, 3] if valid else None
                body[2][1][1][2] = "git+repo#HEAD"
                yield 181, [[encode(body), [b"a", b"b"], [b"a"]]], None
    data = [encode(LOCK), [b"a", b"b"], [b"a"]]
    yield 181, [data], [0, 2, 1, 3]
    for keys, roots in (([], []), ([b"a", b"a"], [b"a"]), ([b"a", b"c"], [b"a"]),
                        ([b"a", b"b"], [b"b"]), ([b"a", b"b"], [b"a", b"a"])):
        yield 181, [[data[0], keys, roots]], None
    for field, value in (([3], []), ([3, 0, 2], 3), ([3], LOCK[3]*2),
                         ([2, 1, 1, 2], "registry+"), ([2, 1, 1, 3], ""),
                         ([4], []), ([4], ["a"]), ([4], ["a", "b", "b"]), ([4], ["a", "b", "x"])):
        yield 181, [[encode(change(LOCK, field, value)), *data[1:]]], None


LOCAL = [0, ["app", "1", "Cargo.toml"]]
V1 = [1, ["lib", "1", "registry+index", "a"]]
V2 = [1, ["lib", "2", "registry+index", "b"]]


def assigned(nodes, keys, edges=(), fmt=0):
    live = sorted(closure(edges, ["app"]))
    return [encode([1, fmt, nodes, list(edges), live]), [x.encode() for x in keys], [b"app"]]


def intent():
    only = assigned([LOCAL], ["app"])
    dependency = [["app", "selected", 0]]
    one = assigned([LOCAL, V1], ["app", "selected"], dependency)
    two = assigned([LOCAL, V2], ["app", "selected"], dependency)
    ambiguous = [assigned([LOCAL, V1, V2], keys, dependency)
                 for keys in (["app", "selected", "other"], ["app", "other", "selected"])]
    for x in ambiguous:
        yield 181, [x], [0, 3, 1, 3]
    files = [[1], [1], [1], [1], [[b"app", b"1", b"Cargo.toml"]]]
    yield 182, [*([ambiguous[0]]*4), *files], True
    yield 182, [*([ambiguous[0]]*3), ambiguous[1], *files], False
    for field in range(1, 5):
        yield 182, [one, one, one, one, *change(files, [field], [])], False
    yield 182, [one, one, one, one, *change(files, [4, 0, 1], b"2")], False
    yield 182, [one, one, one, one, *change(files, [0], [1, 2])], False
    for a, b, p, x in product(range(3), repeat=4):
        graphs = (only, one, two)
        # Each versioned graph contains exactly one external and one
        # corresponding edge. Both are reachable from its only root.
        left = x == 0 or x in (a, b)
        additions = not b or p == b or b == x
        removal = not p or b == p or p == a or p != x
        yield 182, [graphs[a], graphs[b], graphs[p], graphs[x], *files], left and additions and removal
    isolated = assigned([LOCAL, V1], ["app", "selected"])
    yield 182, [isolated, only, isolated, isolated, *files], False
    yield 182, [one, only, isolated, isolated, *files], True
    yield 182, [one, one, one, assigned([LOCAL, V1], ["app", "selected"], dependency, 1), *files], False
    yield 182, [one, one, one, assigned([LOCAL, V1], ["app", "selected"], [["app", "selected", 2]]),
                *files], False
    yield 182, [one, one, one, [one[0], [b"x"], []], *files], None


def cases():
    yield from saturation()
    yield from binding()
    yield from intent()
