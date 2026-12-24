"""Streaming FastCDC cuts for sharded WIRE-PACK-03.

The table contains the first eight bytes of each specified primitive
result. Running this module directly regenerates all 256 entries.
"""
from .wire import require

PREFIX = b"wvn-fastcdc-gear-v1\0"
GEAR = bytes.fromhex(
    "b724354150c131e96021a76707125f2b6c4d3932471dddbcce6a1478e7cb63298fb188af4666538bb34bc6e748a07e49"
    "f536dd7ec44b07e566a28fc97b6aa65ef4594abd43210b04540cc4cb590c36e7f06933c59db1325e79e94746f2f13e7e"
    "66182d9066d85a0697c36050184c98bf760f5c25289d4a72582f1d5b8d3322ac244e07cbf299bc0a7e8158079cda4639"
    "60cb3170a0e6b285ed2e07c842c6f57e5775b9a862255ac294415d8d42c6eebebbfe793e96f4800fab188bce699e6b41"
    "7572b5f7bb9e4707c8824c8e71b82be19e7834fea20f1f2cc295a5ac4c28d245183b0c80436bde2d9778e1eb3e206462"
    "07ccffb1e8187ac2ebdc0282ae92e32b8f29fe539a2573b6f8d233d8217b011a4bcbf8139152fee577ee2592abd7c8d4"
    "239a73e0c6c7bee9789bc2fa72e4adf6887e3b687da58ef4541243b74344f661e5e8242825880ab402540277bc67c8e3"
    "a38685ec41541ea4759066429dd27da06871ade489b4068522b906b70cbb267e414702816d38f2c65e03611347ecaf18"
    "e180519c45fd121c5584ff5e3769654fe8fd3b1e0eed4c2bdd525330c155b7ca7a8d4674627f44dd37af6844b5b6b7d2"
    "af89a6fb9134564efd7229a4867778baca32e4b6bf65f9940f71597375f00b0d757d45d3d9719de9f786034a2a798f0f"
    "f3fb765557ced272122f837fd3951de2ae64439b7e4c194275c4e58798ddf30956a970a4840957fba674eded4415d838"
    "a4f5b6ac49814c837a2be869126baa0a3c6b2284d5bf9579b0e43b51cf19a4e5f66c9105a1ac21f3dcf69bc4e17e64d8"
    "8e54cea755ab3256a1b487b563dcdfcb659526cd75e3234866f8a9e1e10abb7f33c2af3f51bdf9befeeda3aaaa4ed201"
    "565834b77163b4e730f0668dac1f76f69997960d491393fd0e233a1bcaf17d8e8d49b59c101ed837803b28fa28cf7bcb"
    "9047abd6c57f27304653f6482d6f6082c2617f371617e2f4e5f65170520140076c654ff6939ce764565b243f158e11cf"
    "8faee6e811a6756dfb1a6327b34349c4757b964ed6648689f8877a7c746822d2e7eae7955fa50fb82a8c72581c854bd6"
    "358bd07c14a774ab5d67f7f45a52841ea5282311829402c5cf9ac8357fd8d230ace4e2d6aa6a0115fc99c0743283531c"
    "3b82aa0cab562d011c41a7d26e22713d7e27f605986cf52611bda0af54b82c30c5c099dc5d4cbdc4d64f61e2c0f4e8b3"
    "c32c4ad1cd5478f39e213752b67cd27daeac2a71015c3f83f4a879006434808559242f061a9dda451473b8d60a37f92f"
    "7ad99bca200f4b7cb6cd00e5d6e873e8bc8ce63f840cb5218e296c4a65e4611288535200d78b8a17dfe1def289abe381"
    "2bc2e5763a6d787fea14580794e7d1b71acc16a3d319b24adc8a66dc9061f97203e6a6be75ef22d00bfa56cb429d8429"
    "53be731a2d205b2d7ef46145b99ac28e465e9c485f39675bf409e5ab9fc110989d78bdd8c32866b89c8b93ea2fbf54fd"
    "3a015c6fb608da9055612be2e945b86188fe1b75ba087592a672408a0b5f70dfb98a07eec23972e38c7244a29b078aae"
    "930b46f60819a76df6d55d713228f213ee50e84b69bb51a382d324b0612128adee46d068e1897d6bdf16d7df7bfbf0e6"
    "4a5333eb04b8a3e9c1d47bfb4bd08cc4d3e1fcdd2350526a1df6bc8f2ee2f738f6520b72a08d368b4d7c724063d29872"
    "e4f0234769515561189b5defde414e27ff2c6ada64a3b1af5dfb966652cd7d54077035446754ceb189899e492341473b"
    "203acf4d08d4cc51a2810ac95d7341baea765bdbc4710cc71f45400c6003e07c4291947454a7af102000ca26d9db106a"
    "f1b8efb8bb5b895b0c87b5d45d44928da7f2f0006037a20971e7f4b07fcf244649bd542760383200b025be3d90016c9b"
    "5a909bd56476a532ea5ea1e32993c5a8bdcbb605e2c355653b898e78e66919aa320b0c853872bf8eb532a43a2b48c577"
    "869044d36316b4f18e3b9bd6cdfd36f302b5ca7711956b25cfbc64520852f137c7532b8f79dbe2fe59010cabfa1d0896"
    "efaffc10c0d697bd0a52a957b51e2f48853367c3ed003737092a1dc856bd955f96808b0bdcf98ba0a41206d4aeea9245"
    "24eb7841c6d654dc9e9833bfd5d3a1924907ac36be6789c11dd81e545845edf8fe49bffe0719635bc90400b5c91fb20d"
    "7b5b609faef650d157ec756f0faf8d5b2793de167b1160d155c34b322f253ea05a2e95e082cf326be5aac416efedf350"
    "b1e8a811a65c1fef58652fdc60a55f5692d1b60a1a3fc35cda3afe73e0c9807bdea13e1d64e3b70158eef89cd45bd192"
    "2124dc4f693316eb36a722d6ea2714aff8018c8aa413342da3736c0d73bd917cec3ef4a3555f608967276e4550bd2a5c"
    "fea0122998ace7ba2a1d0c838655396b227e3df171660c8cf85750152841dbde0fc67286e073f4a726bc05bdaf9ee896"
    "1e65d2425d3bd4c7e6bf59ca477f7665cdd23be607320f7a6faeaecfa0d77a458d8ffa4be1d5b4918f93a015dc2915ae"
    "dac1d3dfd26a457d8759479596e12a938f520a2887ecfd9d618bd9a86a10e88241325b6c79983fc4ee0e154e841e3a4d"
    "74297980ec55215673f73755306d4e2a0d31d22e61f1da71f728d5e58698b6530205735dd3944b132ea1f86e271c0a3f"
    "10d3fcbbbafc9138c126ee86c0d6f8d17d0452ec0a33c75952072cb42ed06d08d6666b4a7bd0977491563a8963bd75b9"
    "3cf7a8195542ba8fd52b538d2b0947db8a4731766c9aae603863d099414455e0de7c909342288e192c73f4aaed68ed02"
    "237ff50b2091d0c7271ddf2ff24791dd00b0c647b920e06112a6bcf2f13b911fa0ada9492968a38b3dd5e27c97171541"
    "7b5bc7069596fe73afba5d6835d0d1ac987e74c4d076c18b69ea1f66c578af61")
VALUES = [int.from_bytes(GEAR[i:i+8], "little") for i in range(0, len(GEAR), 8)]
LOW, NORMAL, MAXIMUM = 262144, 1048576, 4194304
SMALL, LARGE, WORD = 0x0003D90F03530000, 0x0000D90F03530000, (1 << 64)-1


def scan(position, fp, raw):
    emitted = []
    for c in raw:
        position += 1
        fp = (2*fp + VALUES[c]) & WORD
        mask = SMALL if position < NORMAL else LARGE
        if position == MAXIMUM or (position >= LOW and fp & mask == 0):
            emitted.append(position)
            position = fp = 0
    return [position, fp, emitted, emitted+([position] if position else [])]


def cases():
    for value in range(256):
        yield 152, [value], PREFIX+bytes([value])
    for n in (0, 1, LOW-2, LOW-1, LOW, NORMAL-2, NORMAL-1, NORMAL, MAXIMUM-2, MAXIMUM-1):
        for fp in ((0,) if n == 0 else (0, WORD, 1, 1 << 63)):
            for payload in (b"", b"\0", b"\xff", bytes(range(256))):
                yield 151, [GEAR, n, fp, payload], scan(n, fp, payload)
    # Force just a small-mask bit, all-zero masked bits, or a bit common to both.
    for desired in (0, SMALL ^ LARGE, 1 << 16):
        for c in (0, 1, 128, 255):
            fp = ((desired + (VALUES[c] & 1) - VALUES[c]) & WORD) // 2
            for n in (LOW-2, LOW-1, NORMAL-2, NORMAL-1, MAXIMUM-2, MAXIMUM-1):
                payload = bytes([c, 1, 2])
                yield 151, [GEAR, n, fp, payload], scan(n, fp, payload)
    for table, n, fp in ((GEAR[1:], 0, 0), (GEAR+b"0", 0, 0), (GEAR, 0, 1), (GEAR, MAXIMUM, 0)):
        yield 151, [table, n, fp, b"\x00"], None
    # Carry the exact count and fingerprint through independent requests.
    body = bytes(range(256))*1025
    output = scan(0, 0, body)
    yield 151, [GEAR, 0, 0, body], output
    first = scan(0, 0, body[:LOW-1])
    last = scan(*first[:2], body[LOW-1:])
    require(first[2]+last[3] == output[3], "Chunk stream split changed the result")
    yield 151, [GEAR, 0, 0, body[:LOW-1]], first
    yield 151, [GEAR, *first[:2], body[LOW-1:]], last


if __name__ == "__main__":
    from blake3 import blake3

    actual = b"".join(blake3(PREFIX+bytes([i])).digest()[:8] for i in range(256))
    require(GEAR == actual, "FastCDC gear table differs from sharded WIRE-PACK-03")
    print("PASS 256 FastCDC gear words")
