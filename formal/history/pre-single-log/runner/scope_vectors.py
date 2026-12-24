"""Cross-check file and directory expansion at the whole-tree limit."""
from itertools import product

from .pack_vectors import FILE, BLOB
from .protocol_vectors import change, prefix
from .wire import encode, require

ANSWERS = (
    "6239d8021792e62284aa3e83f27a26c1c5fb98359852f6abbcb2623b6763f824",
    "99962d2e8c9e84803eb969a7fc97644661a7cbaad6accb7805bd03c7d36a97ab",
    "910a8c6f74b1e462e34748a69711eec00a3b68f6d720d178aefdf2758cefabca",
    "5e2fa4c536c428861934a0dd2ea71f23bdf098a063a18bb84bf88c549e537cbc",
    "fee06b8ebedcc505c4e26bcee57e1b8ddf81a999b5aa17d71ad42c65a209caaf",
    "fb06ad6220528b86dc9b9e52eabcc45ccadc12385a74cf593140c60355a77323",
    "37d0bb6c7f4fc5456266f781f8fb1bf29824b24247723379cecbbda816849fa9",
    "13f35ef64d3690117f55874fb79c02998683fbffb8e7fd426d19cd187bd8d288",
    "f8b991e44b88380072f40277b546f8a82946967042e961bbb47b47d152578051",
    "1a45e2665c106e3bd39b4ec8828798e7e99e8d2595d39b95878871bb25adada8",
    "21c50a9cc9535315c2ecd1fb07aaa9514a837b66d0e29b176eb89ebde0d6bc00",
    "4bfcbc04d772c1a7fc91a78b05ccd3944f11d457b91d0e040bca51c7111142e7",
    "d6584f0fc4aadfb9312d1120f1997f5554cfbb58fc209732ece37a5d25a10fc0",
    "6c7bbec6f136743d9514728e9874e10d60741d1178e2b4cacddfa979347694a8",
    "3c8af6bc34065585e27320786bc42ae1f431b38048480e1c64cc1204b7b8a6db",
    "9f20b8798f61bf9a9f622080b144d7a16dee8362fe3ba7176faa464c1e6c617a",
    "10e06e39bf17376bf4af6136bc0744eb14b5e2e4a5d6aafa6693acbda8c51b54",
    "0f50b9ee0292eea28b3e14c84cabbf81132dc9e7efdf3240c1ff13d4c93ea514",
    "927744d5f6731a6adaa6cfe76317f30e815062429ae293f25f389b2fcb3965f8",
    "90412116c855dab7d33a577ba92911808094265707bef5562cd6952aba195611",
    "880c594d0c2cc8ef9e17dda48e6f7955072c9734477ee680f41403b997cecd3c",
    "420cbe0f18d407214406ceb25168e76e583b351ee82a6d58f2185d330f51fc00",
    "645cd280ece396dbca6da11141e0edc37cd5cc1a82d7998451cdba210c6c0ac5",
    "8bdac58912dc1f068dddae75fd80a45e4a36cb7cf4b652130444d3d28e5c9939",
    "a4223d82728911bddd18539019e578ae65e2b67d494d0741dcc9fc23a9e82628",
    "81499ace8324bc5f78693beb8a524cf9f164876d277434d3c57040eedad977b4",
    "dd25596ef0153a936cddfdd1e6a1b9724837b957f0df6fa3fb7e9f212837fc74",
    "8182fc6ad995a409af59dbcd3b5e6fdccc602163bf538e798f4801d4e9eaf71c",
    "2a20f262d29162bc3bc0c9e43fff401ac573477b4de720381432d030d210178c",
    "ebfc2a46aba781c7f691e0dab1fcfae32453dcae27e55faed4a67998d5080947",
    "542febd4a353aaba310df33f8f1b7fec10305934761668658e10b60b4cc7579f",
    "ecd04dce69526b5ac61e7e95af3d8abcf4d67f92cb858b0ebcb0420a89d23971",
    "f66d896e18201e165244a50f65c423a8c0bf69e7db6dd698639be96df638bc69",
    "893d8e08ea3668d10d1fe90fa321c766fd4e13ffe44515c3e19c85f982167eef",
    "67e62d62745e787d5338ef6a49971616b3d8e0add16f5c8b0bdfe24e4d7556b6",
    "04706ae0e61db2fc1ca2592c96f60b1dc5513ff22cdc531fefe5c069c86fddd0",
    "c3dd331ce5eef8f454b876a063cc212d354d93c2885f92b3cf3bb158dafe4257",
    "cf978a74d605549aa9c1a636d859038533d6d4cc40d9b63c86c7995c9995acda",
    "d4520a751a9839c24ebcf4349f0259538cddccd2d570dab3e53a71259dfcab53",
    "da2b739747ff50c2f30de3b5a3bf65e8f2017c8d3ae7af847832a5e634108a55",
    "8ef6c7f5e7034e97fe78cdf3f748cc546e146a5f1b6cb26a0101bcae96726294",
    "8590c6d6bd65ec95fa9d41cd38ca77a8ec9f161df30c8abca994d88246daa414",
    "cf62c1e900a34d8c89a20dfef314b781824370f658e87334886c6f2fab6c599a",
    "e2db71bb4c2f3a54a4a7f02ac4e19060845fc2fd4e1843acad050ec68c1b9b7d",
    "b81aa8f857c022cd6e93071b95763fc873d96f0ee04f0cc08c0d2ebfdedfdcf0",
    "24bac9c3fcc9f22852f97c1306f4202ec48362b7396e0619bd7c69ec9860eb16",
    "d4c39114f2b40bd8e58a0b0b710e8982aa523ffed82b2b30dd0fa6db4379148c",
    "56f3c51c9580fcbf27de390f56f990b03f68c98fdbb0107ec0d7909e7a094cac",
    "c43416b98b26fcfb34a200647abcffc95a780f59ade036273caff1eb14fc133d",
    "e4e829bb744e4f39bede305f31d402dec4edad73f19895209546640ac5bca885",
    "3a7c78cd08a2719fa2fce12ce61ca85c893028b9a64ea576d1c7fbad0c08e2db",
    "a1a80844291d97b429b6971d1d535bdbe9c13cdc80945ca89572cb744fca81cf",
    "38ba341a553c5368912fc90bc6593b7385aac29183857dbf05e20337b7d2a375",
    "f18253a080a345ac98402ca64dbe49ca9153f2ed720eb0c6f48b21ebf64f39ca",
    "5207200350d839ea92170cf46fe57f88302b066a41306ee9b929abbc2ac5bf99",
)


def fixture(digest):
    layers = []
    members = []

    def store(rows, module=False):
        raw = encode([1, False, module, rows])
        key = digest(prefix("tree")+raw)
        members.append([key, raw])
        return key

    layers.append(store([["f", FILE]]))
    for _ in range(17):
        directory = [2, [layers[-1], False, False]]
        layers.append(store([["a", directory], ["b", directory]]))
    empty = store([])
    oid = bytes(range(20))
    executable = change(FILE, [1, 3], True)
    child = store([["f", executable], ["link", [1, [b"../outside"]]]])
    root = store([["d", [2, [child, False, False]]], ["module", [3, [oid]]]], True)
    # Listing a directory observes *all* child names, including those
    # outside the expansion. Symlink targets remain uninterpreted bytes.
    entries = {"d/f": [0, [BLOB, True, 13]], "d/link": [1, [b"../outside"]], "module": [2, [oid]]}
    dirs = [[None, ["d", "module"]], ["d", ["f", "link"]]]
    tests = []
    for flags in product((False, True), repeat=5):
        chosen = {k: v for (k, v), on in zip(entries.items(), flags[:3], strict=True) if on}
        listed = [d for d, on in zip(dirs, flags[3:], strict=True) if on]
        tests.append((root, [1, False, chosen, listed]))
    tests.extend([(root, [1, True, entries, dirs]), (empty, [1, True, {}, [[None, []]]])])
    data = [(key, record, digest(prefix("scope")+encode(record))) for key, record in tests]
    return layers, members, data


def known_answers():
    # Keep one answer per distinct preimage. The native oracle accepts
    # only a partial function, so repeated keys cannot grant extra facts.
    expected = iter(ANSWERS)
    by_input = {}

    def digest(raw):
        if raw not in by_input:
            by_input[raw] = bytes.fromhex(next(expected))
        return by_input[raw]

    image = fixture(digest)
    require(next(expected, None) is None, "Unused reference value")
    return image, [[k, v] for k, v in by_input.items()]


def cases():
    (layers, members, inputs), table = known_answers()
    for depth, key in enumerate(layers):
        args = [key, depth, members, table]
        yield 186, args, [2**depth, 2**(depth+1)-1, depth <= 15]
        yield 186, change(args, [1], depth+1), None
        yield 186, change(args, [2], members[1:]), None
    for i, _ in enumerate(layers):
        yield 186, [layers[-1], 17, members, table[:i]+table[i+1:]], None

    for key, doc, scope_id in inputs:
        selected = [doc[1], [] if doc[1] else [s.encode() for s in doc[2]],
                    [] if doc[1] else [d[0] and d[0].encode() for d in doc[3]]]
        args = [key, encode(doc), scope_id, selected, members, table]
        yield 187, args, [len(doc[2]), len(doc[3])]
        yield 187, change(args, [2], bytes(32)), None
        yield 187, change(args, [3, 0], not doc[1]), None
        if not doc[1]:
            for i, element in ((1, b"d/f"), (2, None)):
                old = selected[i]
                replacement = [x for x in old if x != element] if element in old else [*old, element]
                yield 187, change(args, [3, i], replacement), None

    # Supply a fresh hash fact for each alternate manifest so failures
    # must come from the shape or the link to the source Tree.
    key, doc, _ = inputs[-2]
    mutations = [([2, "d/f", 1, 0], bytes(32)), ([2, "d/f", 1, 1], False),
                 ([2, "d/f", 1, 2], 14), ([2, "module", 1, 0], bytes(20)),
                 ([2, "d/link", 1, 0], b"inside"), ([3, 1, 1], ["f"]), ([3, 0, 1], ["d"]),
                 ([3, 1, 1], ["link", "f"]), ([3], doc[3][:1]), ([3], list(reversed(doc[3]))),
                 ([3, 0, 0], ""), ([2], {})]
    for path, bad in mutations:
        raw = encode(change(doc, path, bad))
        yield 187, [key, raw, bytes(32), [True, [], []], members, [*table, [prefix("scope")+raw, bytes(32)]]], None


if __name__ == "__main__":
    from blake3 import blake3

    _, answers = known_answers()
    for raw, expected in answers:
        require(blake3(raw).digest() == expected, "Scope input mismatch")
    print(f"PASS {len(answers)} Tree and manifest preimages")
