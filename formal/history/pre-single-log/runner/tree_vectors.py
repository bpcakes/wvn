"""Independent Tree DAG, scoped projections and Submit fixtures."""
from itertools import product

from .pack_vectors import FILE, TREE, DIRECTORY, EMPTY_TREE, BLOB
from .projection_vectors import LINK, MODULE_TERM, sides, ROOT, HASH
from .protocol_vectors import change, prefix
from .wave3_vectors import CLAIMS
from .wire import encode, require

NAMES = ("a/gen/merged", "a/x", "hidden")
MERGE = [4, [MODULE_TERM, sides(FILE, LINK)]]
STORED = (
    bytes.fromhex(
        "28b52ffd603d003d020074038401f4f4848262783082008558202d1ebfa706ba230165250f7447"
        "96a92accba5e1b6fa357983b65319da33f8e93f4f40d826278313233040007505140af4601352e"
        "8e2a03"),
    bytes.fromhex(
        "28b52ffd643d003d020074038401f4f4848262783082008558202d1ebfa706ba230165250f7447"
        "96a92accba5e1b6fa357983b65319da33f8e93f4f40d826278313233040007505140af4601352e"
        "8e2a03073509cb"),
)


DIGESTS = [bytes.fromhex(value) for value in (
    "927744d5f6731a6adaa6cfe76317f30e815062429ae293f25f389b2fcb3965f8",
    "2abd5ebbf7b2e2b8848fe6ef515bb09a20375c9d16aa52e2f4ca23e34d7f48e1",
    "4497f9322d0fde571752490513d983cf3171feeea76fbe483852f5843fd5171a",
    "c34fae4e4c9d09842c4f1ea25df3cf6c60800f63d4ae778f755d480667774d6f",
    "c982c0ec6f1efb71d3ceacfb6ae68420e083ab8a780abb515b228efb514a7daf",
    "f36721d59c61ba863a885fbe6190687171edbac83d8dd9af12e9de7a2ee31c28",
    "89947d01761427caf73ff9a2f213439c896828f8b63b2252f85f5afc3c2e868e",
    "3d40ba5960b8826eaafe7b618950785a66ea72d688898d2642b05bbe51cf9f03",
    "0055ccac6af813194eee3e6e683a98a8bb0e87bd5a555c2aeaa4cba7d480b3f0",
    "0635fbb9d271e78dab706b366126f08940491cbbca4d94d0ab521b5dc8595f7e",
    "71119954b96af348724d6845ede6279e7a84737c4b8ecbbcdc4b62b306723e0f",
    "4de0f524b22164b295f56c368f1385c6ef06a7299f1e0ac044084cbebb215807",
    "918df4d0072db48a533a8f8af1650282d07d355dbbf4b86a158a968d2b8c9d77",
    "1de5e65a24f80eaf3b43810b9cc50bb46e268eb7f0b85c207affba94944a1a46",
    "89964d6cfc93d419b8e4782a820bbbfe3736c8e23154accde0c3b70e943bfd29",
    "144a8aaf5687294671d4dd889a899b6aa81236cb8682341379a7f87d6a84cbec",
    "5052f835946d95ec25a622e858df2a0e3ca89e084d186c920adf8248fd963b0e",
    "0127b74a17c3f42386668ac05eb5900241eb13bfff5931f58b602b2b4d9a59c8",
    "24178644f0b2828678f46962b658c16db9b6c9d0074fc2e80a376bfe9710e823",
    "98e13f571a4888969132c33a21fa0988c70f236e3428ffe15c2ac172b9af8a3b",
    "36ba88abc60ec58ad75be6da39c65dba315de5dc6fff9e3e72f533dc291b83f7",
    "0178389df278e3774cd317729121f2573325d0922df388ea40b59e7ef2391a5c",
    "06ef0a903f604685f70ff9f422da9a6b542fa117ef192a281f96e19c6c12d9c4",
    "f04711c49dc96e32185f09f59a9292a11946d5d6922467689a5c2a6114fed4fd",
    "a97a2b1d9f0850a84e052a0bafd55c3a48b780fc51df9685653a2c8df3736c75",
    "5803ce49f4a5436e92c0bf270b72d5ed462544a2dc89ebd695fa96d32ac15a8f",
    "a8e0c4c9d947be3a65aace22d721ff91054b178e4561aebc88101d4f13a2acbd",
    "124e6ae50c44b500a0c7f22c4ae30189567380c4f5d3718a55e0824bb5456ca9",
    "aa13b76d06bdead2361eed3ac3259c2f76c16953a44270cb524b8209f682f1a9",
    "6ea19a94163f2fd7f16dc07cd9caf099fcaaaafe199041a9a24ee3408ac683b9",
    "709e90f686e998890a9b29012c45924e1aeb3f5ccab7cd3ce19c07aefdf7fe2b",
    "166a9b9a076c70b9c5778e9f22b2d62211edd4eb8debb4ab35af187421d19b03",
    "6eafb505337752524803fd9c6687d77f78a726323fbb8d5e6e613b891e5f6add",
    "c842f7c86e3855bf47ee5b57aec1e753211a8d58ccc972009ddbe11d559720b7",
    "8b5f7c4d81592725c946da973278ab0418187b28e50e0ffac5ff011e74e98ab1",
    "c060a6598883e539dff6cdaeaf01aef9d8b543b6516ddf7f38417b630961b6f7",
    "c056e2135adae10ca6c4e5b7c8bb121f43ce02de8a7c97752bdef37165f4614b",
    "bb333303fa79518e328991d2863666e3792be123e651b28ef055fa86984a12dd",
    "c7953031a443d28d8b8b1d3d76348e49e1d622e1905bd3cdcd69d4d6bd7e41e0",
    "2348bdffd2e361774e917adef187e117925a78792d19c33f10383eccbc08d34e",
    "ecc0c2fbd14bf45a41ee30aa3690a599addafdf36cb67adc86b7eb4e7c6f6b55",
    "80010f94cabb7865df8eb545c514f6076be551b69aa968fd669870cb9adb3461",
    "477b5e0981fe707538317e98d98ef24e3d73d2267b4777d81a84bf0f9afc2cf6",
)]


def visible(ns, allow, deny):
    return [any(p is None or name == p or name.startswith(p+"/") for p in allow)
            and not any(p is None or name == p or name.startswith(p+"/") for p in deny)
            for name in ns]


def fixed(preimage, index):
    if __name__ == "__main__":
        from blake3 import blake3
        require(blake3(preimage).digest() == DIGESTS[index], "Wrong reference digest")
    return DIGESTS[index]


class TreeFixture:
    def __init__(self):
        self.index = {}
        self.points = {}

    def add_record(self, domain, obj):
        raw = encode(obj)
        pre = prefix(domain)+raw
        if pre not in self.points:
            key = fixed(pre, len(self.points))
            self.points[pre] = key
            require(key not in self.index, "Duplicate fixture ID")
            self.index[key] = raw
        return self.points[pre]

    def tree(self, rows):
        conflict = any(x[0] == 4 or (x[0] == 2 and x[1][1]) for _, x in rows)
        # Our only Conflict fixture includes a Submodule base.
        submodule = any(x[0] in (3, 4) or (x[0] == 2 and x[1][2]) for _, x in rows)
        key = self.add_record("tree", [1, conflict, submodule, rows])
        return [2, [key, conflict, submodule]]

    def snapshot(self, flags, hidden=LINK):
        # Return the root, a, and a/gen, in that order. Empty child directories
        # are absent and the empty root exists.
        conflict, file, link = flags
        gen = self.tree([["merged", MERGE]]) if conflict else None
        a = self.tree(([["gen", gen]] if conflict else [])+([["x", FILE]] if file else [])) if conflict or file else None
        root = self.tree(([["a", a]] if a else [])+([["hidden", hidden]] if link else []))
        return [x[1][0] if x else None for x in (root, a, gen)]

    def requests(self):
        for flags in product((False, True), repeat=3):
            self.snapshot(flags)
        second = self.snapshot([True]*3, [1, [b"other"]])[0]
        require(self.snapshot([True]*3)[0] == ROOT, "Wrong nested Tree")
        empty = self.add_record("tree", EMPTY_TREE)
        published = self.add_record("tree", DIRECTORY)
        require(TREE == published, "Wrong Directory")
        bad = [self.add_record("tree", [1, c, m, [["a", [2, [key, c, m]]]]])
               for key, c, m in ((empty, False, False), (HASH, True, True), (ROOT, False, False),
                                 (ROOT, True, False), (ROOT, False, True), (TREE, False, True))]
        catalog, table = list(self.index.items()), list(self.points.items())
        # Only public source bytes are needed to open the unfiltered input.
        for allow, deny in (([None], []), (["a"], []), (["a/gen"], []), (["a/x"], []),
                            ([None], ["a/gen"]), ([None], ["hidden"]), (["a"], ["a/x"]),
                            ([], []), (["a/gen", "hidden"], []), ([None], [None])):
            ok = visible(NAMES, allow, deny)
            claim = encode([*CLAIMS[:10], allow, deny, *CLAIMS[12:]])
            for i, p in enumerate((None, "a", "a/gen")):
                sub = "" if p is None else p+"/"
                paths = [name[len(sub):].encode() for name, yes in zip(NAMES, ok)
                         if yes and name.startswith(sub)]
                entire = (any(q is None or (p is not None and (q == p or p.startswith(q+"/"))) for q in allow)
                          and not any(q is None or p is None or p == q or q.startswith(p+"/") or p.startswith(q+"/")
                                      for q in deny))
                for dict_scope in (True, False):
                    for key in (ROOT, second) if not ok[2] else (ROOT,):
                        target = self.snapshot(ok)[i]
                        args = [claim, key, catalog, table, p.encode() if p else None, dict_scope]
                        expected = ([paths, target, self.index[target], entire and bool(paths) and dict_scope]
                                    if target else None)
                        yield 177, args, expected
        args = [encode(CLAIMS), ROOT, catalog, table, None, True]
        for key in (*bad, HASH, b""):
            yield 177, change(args, [1], key), None
        for p in (b"", b"/", b"hidden", b"a//gen", b"absent", b"a/x"):
            yield 177, change(args, [4], p), None
        for key in self.snapshot([True]*3):
            for other in ([(i, raw) for i, raw in catalog if i != key],
                          [(i, raw if i != key else self.index[TREE]) for i, raw in catalog]):
                yield 177, change(args, [2], other), None
            yield 177, change(args, [3], [(pre, h) for pre, h in table if h != key]), None
        yield 177, change(args, [0], encode(change(CLAIMS, [9], 2))), None

    def submits(self):
        from .wave3_vectors import ALICE, A, B, TREE_A, TREE_B, HEADER, PROV, REV, SUBMIT, envelope
        from .protocol_vectors import ULID
        from .pack_vectors import EMPTY

        require(self.add_record("rev", HEADER) == REV, "Wrong initial Revision")
        token = change(change(CLAIMS, [7], "thr_1"), [9], 3)
        def trial(req, header, tree_id, claim=token, fresh=(), expected=True, modules=False):
            revision = self.add_record("rev", header)
            # Exclude unpublished candidates from the visible old store. Permit
            # only their separately attested identity preimages for derivation.
            members = [[REV, encode(HEADER)], [TREE, encode(DIRECTORY)]]
            args = [encode(req), envelope(claim), header[-1], 0, True, True, 1, b"ds", b"chg_1",
                    ULID.encode(), ALICE.encode(), req[5], req[6], list(fresh), modules,
                    members, list(self.points.items())]
            return 178, args, [revision, encode(header), tree_id, self.index[tree_id]] if expected else None

        first = trial(SUBMIT, HEADER, TREE, fresh=[BLOB])
        yield first
        yield trial(SUBMIT, HEADER, TREE, expected=False)
        for i, bad in ((2, 2000), (3, 1), (4, False), (5, False), (6, 2), (7, b"other"), (8, b"other"),
                       (9, b"0"*26), (10, b"other"), (11, [REV]), (12, REV), (13, []), (16, [])):
            yield 178, change(first[1], [i], bad), None
        for field, value in ((1, 2), (2, "other"), (3, "other"), (4, "0"*26),
                             (5, [REV]), (6, REV), (8, 2)):
            yield 178, change(first[1], [0], encode(change(SUBMIT, [field], value))), None
        for field, value in ((8, "wrong"), (9, 1), (9, 2), (10, []), (11, [None]), (12, []), (13, [None])):
            yield 178, change(first[1], [1], envelope(change(token, [field], value))), None

        def next_rev(edits, target, **kw):
            req = [*SUBMIT[:5], [REV], REV, edits, 1, "edit", "again"]
            header = [1, "ds", "chg_1", REV, [REV], edits, target, True, 1, "edit", PROV, 1410]
            return trial(req, header, target, **kw)

        disabled = [4, []]
        yield next_rev({"main.rs": disabled}, EMPTY)
        copy = [0, [*FILE[1], [REV, "main.rs"], BLOB]]
        dest = [0, [*FILE[1], None, None]]
        new_root = self.tree([["copy", FILE], ["main.rs", FILE]])[1][0]
        for read, write, fresh in product((False, True), repeat=3):
            claim = change(change(token, [11], [] if read else ["main.rs"]), [13], [] if write else ["main.rs"])
            kwargs = dict(claim=claim, fresh=[BLOB] if fresh else [])
            yield next_rev({"copy": copy}, new_root, expected=read and write, **kwargs)
            yield next_rev({"copy": dest}, new_root, expected=read or fresh, **kwargs)
            yield next_rev({"main.rs": disabled}, EMPTY, expected=read and write, **kwargs)
            for side in ([FILE, sides(FILE, LINK)], [None, sides(FILE, LINK)]):
                blob_conflict = [1, True, False, [["copy", [4, side]], ["main.rs", FILE]]]
                conflict_id = self.add_record("tree", blob_conflict)
                yield next_rev({"copy": [3, side]}, conflict_id, expected=read or fresh, **kwargs)
        # Identical term multisets with different occurrence provenance.
        for obj, key in ((A, TREE_A), (B, TREE_B)):
            require(self.add_record("tree", obj) == key, "Wrong Conflict root")
            yield next_rev({"link.txt": [3, obj[3][0][1][1]], "main.rs": disabled}, key)
        for bad in ([REV, "missing"], [HASH, "main.rs"]):
            yield next_rev({"copy": change(copy, [1, 5], bad)}, new_root, expected=False)
        for allow in (False, True):
            tree_id = self.add_record("tree", [1, False, True, [["main.rs", [3, [b"x"*20]]]]])
            yield next_rev({"main.rs": [2, [b"x"*20]]}, tree_id, modules=allow, expected=allow)
        for fresh, ok in (([], False), ([HASH], True)):
            lfs = change(copy, [1, 6], HASH)
            yield next_rev({"copy": lfs}, new_root, fresh=fresh, expected=ok)
        args = next_rev({"copy": dest}, new_root)[1]
        for i in range(2):
            yield 178, change(args, [15], [args[15][i]]), None
            yield 178, change(args, [15, i, 1], b"unreadable"), None

    def selection(self):
        leaf = [1, False, False, [[f"x{i}", FILE] for i in range(4)]]
        key = self.add_record("tree", leaf)
        parent = [1, False, False, [["a", [2, [key, False, False]]], ["hidden", LINK]]]
        root = self.add_record("tree", parent)
        for z in STORED:
            preimage = b"\x01\x01\x01"+z
            self.points[preimage] = fixed(preimage, len(self.points))
        if __name__ == "__main__":
            import zstandard as zstd

            for z in STORED:
                params = zstd.get_frame_parameters(z)
                require(params.content_size == 317 and params.window_size == 317 and not params.dict_id,
                        "Unexpected compressed Tree parameters")
                require(zstd.ZstdDecompressor().decompress(z, allow_extra_data=False) == encode(leaf),
                        "Unexpected compressed Tree")
        claim = change(CLAIMS, [10], ["a"])
        members = [[k, self.index[k]] for k in (root, key)]
        args = [encode(claim), root, members, list(self.points.items()), b"a", [[z, encode(leaf)] for z in STORED]]
        for i, j in product((0, 1), repeat=2):
            yield 179, [*args, STORED[i], STORED[j]], [84+4*i, 84+4*j, i, j, int(i == j)]
        for bad in ([*args, STORED[0], b""], [*args, STORED[0], STORED[1][:-1]],
                    [*change(args, [5, 1, 1], encode(DIRECTORY)), *STORED],
                    [*change(args, [0], encode(change(claim, [11], ["a/x1"]))), *STORED]):
            yield 179, bad, None

    def approvals(self):
        from .wave3_vectors import ALICE, BOB, APPROVAL, HEADER, REV, envelope, A, TREE_A
        from .protocol_vectors import VECTORS, ISSUER
        entry0, entry1 = (i[-1][0] for i in VECTORS[:2])
        genesis = encode(entry0)
        create = [encode(entry1), True]
        def grant(who, tag=5):
            return [encode([tag, ["ds", who, 2, ALICE, "grant", b"\x99"*32]]), True]

        def admit(name, kind, sponsor, key):
            return [encode([2, [name, kind, sponsor, key, ALICE, "principal", b"\x82"*32]]), True]

        def trial(actor, root, kind, runtime, events, thread="thr_2"):
            claims = [*CLAIMS[:3], actor, kind, root, runtime, thread, "ds", 8, *CLAIMS[10:]]
            review = [*APPROVAL[:6], actor, root, kind, thread, 1290]
            return [genesis, [create, *events, grant(actor)], [], envelope(claims), 1290, True,
                    encode(review), b"ds", b"chg_1", [REV], True, 2, True, True,
                    [[REV, encode(HEADER)], [TREE, encode(DIRECTORY)]], list(self.points.items())]

        bob = admit(BOB, 0, BOB, b"\x81"*32)
        ok = trial(BOB, BOB, 0, None, [bob])
        require(ok[6] == encode(APPROVAL), "Wrong ApprovalRecord")
        yield 183, ok, True
        # Nothing in the declared control history enrolls or grants Bob.
        yield 183, change(ok, [1], [create]), False
        yield 183, change(ok, [1], [create, bob]), False
        yield 183, change(ok, [1], [*ok[1], grant(BOB, 6)]), False
        yield 183, change(ok, [1, 1, 1], False), None
        yield 183, change(trial(ALICE, ALICE, 0, None, []), [13], False), False
        yield 183, trial(BOB, BOB, 0, None, [bob], thread="thr_1"), False
        for subject in ([1, ALICE], [1, BOB], [3, bytes(16)], [4, ISSUER]):
            yield 183, change(ok, [2], [encode(subject)]), False
        for col, wrong in ((4, 2000), (5, False), (7, b"other"), (8, b"other"), (9, []),
                           (9, [REV, HASH]), (10, False), (11, 3), (14, ok[14][:1]), (15, [])):
            yield 183, change(ok, [col], wrong), False
        for i, bad in enumerate((2, "other", "other", HASH, HASH, TREE, "x", ALICE, 1, "other", 1291)):
            yield 183, change(ok, [6], encode(change(APPROVAL, [i], bad))), False
        for human, independent in product((False, True), repeat=2):
            for sponsor, kind, events in ((ALICE, 0, []), (BOB, 0, [bob]),
                                         ("fleet", 1, [admit("fleet", 1, "fleet", b"\x83"*32)])):
                agent = admit("agt", 2, sponsor, None)
                a = trial("agt", sponsor, kind, "agy", [*events, agent])
                a[12:14] = [human, independent]
                yield 183, a, (not human or kind == 0) and (not independent or sponsor != ALICE)
        changed = change(change(HEADER, [6], TREE_A), [5], {"link.txt": [3, A[3][0][1][1]]})
        blocked_rev = self.add_record("rev", changed)
        bad = change(ok, [9], [blocked_rev])
        bad[6] = encode(change(change(APPROVAL, [3], blocked_rev), [4], TREE_A))
        bad[14:] = [[[blocked_rev, encode(changed)], [TREE_A, encode(A)]], list(self.points.items())]
        yield 183, bad, False

    def cases(self):
        yield from self.requests()
        yield from self.submits()
        yield from self.selection()
        yield from self.approvals()
        require(len(self.points) == len(DIGESTS), "Unused tree digest")


def cases():
    yield from TreeFixture().cases()


if __name__ == "__main__":
    count = sum(1 for _ in cases())
    print(f"PASS {len(DIGESTS)} independent digests in {count} typed Tree cases")
