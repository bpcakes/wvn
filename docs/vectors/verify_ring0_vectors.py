#!/usr/bin/env python3
"""Reproducible Ring 0 v0.34 Pure-PQC Vector Generator & Standalone 2050 Stranger-Test Verifier.

Dependencies: Python 3.11+ standard library (using stdlib `compression.zstd` on Python 3.14+ for
`0x01`/`0x03` zstd frames) and OpenSSL 3.5+ / 4.x (`openssl` on PATH with FIPS 204 `ML-DSA-87` and
FIPS 205 `SLH-DSA-SHAKE-256s`). Zero third-party Python packages and zero `wvn` server/SQLite deps.

Capabilities:
  1. Standalone 2050 Verification CLI:
     - `--verify-store <dir> --trust-genesis <hex> [--expect-tip <hex>]`: two-pass parser-free
       verification of a raw `PackStore` directory (`journal/0..N.cbor` + flat S3 or `LocalPackStore`
       `a-p` nibble `packs/**`, tolerating unreferenced `< 24 h` staging uploads and non-redacting
       `ConsolidatePacks` draining packs while rejecting any unpurged `RedactContent` bytes).
     - `--verify-bundle <file.wvnbndl> --trust-genesis <hex> [--expect-tip <hex>]`: streaming
       verification of a full or single-repository `WVNBNDL1` `PortableBundle` file.
     - `--export-sample <dir>`: writes the complete 16-frame reference store and 4 `WVNBNDL1`
       bundles (`full`, `acme`, `payroll`, `web`) to `<dir>` and verifies every one via the CLI path.
     - `--dump-json <file>`: writes machine-verified CBOR hex vectors, byte sizes, and digests.
  2. Complete Ring 0 Wire & Rule Enforcement:
     - All 37 domain separators (`PS-CORE-02`), all 22 `LogEntry` tags (`0..21`), all 16 `.widx`
       pack member kinds (`1..16`, including `16 = RetiredWidx`), all 3 `WVNPACK1` flags (`0x00`,
       `0x01`, `0x03`), full `HashAlg` agility (`1 = Blake3_256`, `2 = Sha384`, `3 = Sha512`),
       `[0-3]` epoch-encoded `FixedUlid` pack `incarnation_ulid`s, and `<= 16 MiB` frame & `<= 16 MiB`
       (`0..65,536`-row greedy all-filter-preflighted) bundle meta-page wire bounds (`MAX_JOURNAL_FRAME_BYTES`, `MAX_BUNDLE_META_PAGE_BYTES`).
     - Single-node-per-epoch `WriterNode` frame signatures (`epoch_owner[e]`), `<= 1 h` autonomous
       frame clock cap + `<= 24 h` signed frame cap + `GlobalAdmin`-quorum `AdvanceClock` (`tag = 9`),
       salted `ScopeTag_i` + `BodyDigest_i` stubs (`2^256` hiding), cold-recomputable `req_hash`
       (`LoggedRequestPreimage` over logged fields only) + `CallerAuth` + full `RoleId` permission
       matrix, and per-repo keyed-PRF `TokenClaims.repo_grant_commitments` (zero foreign path leaks).
     - Full recursive `TreeClosure`, Unicode 17.0.0 NFC + `simple_casefold_u17` `RepoPath`s, exact
       `O(N log N)` `ApplyFileChanges(base_tree, file_changes) == tree_id` (`<= 256 MiB` cap),
       normative `O(N log N)` Patience+Myers+POSIX-`diff3` `CleanAutoRestack3Way` + case-insensitive
       exact-fence `ProseGuard` + 4-condition Tier-2 `LockfileGraph`, tree-bound `.wvn/policy.cbor`
       ↔ `.wvn/policy.toml` (`ERR_UNCONFIGURED_BRANCH`), keyed-PRF `UpstreamBindCommit` `Required`
       consumers, `TerminalKind = 3` (`NeverStarted`), `widx_digest`-bound `RetiredPackRef` +
       `RetiredWidx` (`kind = 16`), and salted erasable prose/env/diagnostic/chunked-trace/log blobs.
"""
from __future__ import annotations

import argparse
import base64
import bisect
import copy
import hashlib
import json
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import tomllib
import zlib
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Any

try:
    from compression import zstd as _stdlib_zstd
except ImportError:  # pragma: no cover
    _stdlib_zstd = None

try:
    import blake3 as _c_blake3  # optional C accelerator when present; zero-dep pure-Python fallback below
except ImportError:  # pragma: no cover
    _c_blake3 = None


# ============================================================================
# 1. Core Limits, Domain Separators & Epoch-Encoded FixedUlid Codec
# ============================================================================

M_SQL_MAX = (1 << 63) - 1
MAX_ORDINAL_EXCLUSIVE = M_SQL_MAX - 2
MAX_CLOCK_EXCLUSIVE = M_SQL_MAX - 100_000_000
WRITER_READ_LEASE_MS = 10_000
MAX_RUNNER_CLOCK_SKEW_MS = 60_000
MAX_AUTONOMOUS_CLOCK_STEP_MS = 3_600_000     # 1 hour max un-signed autonomous/checkpoint step
MAX_SINGLE_FRAME_CLOCK_JUMP_MS = 86_400_000  # 24 hours max signed step without GlobalAdmin AdvanceClock
MAX_CONSECUTIVE_UNSIGNED_JUMP_MS = 43_200_000  # 12 hours max on back-to-back non-GlobalAdmin jumps
MAX_SCOPE_PAGE_CBOR_BYTES = 25_165_824       # 24 MiB (< 32 MiB .widx kind 14/15 cap)
MAX_FILE_CHANGE_TOTAL_CBOR_BYTES = 268_435_456  # 256 MiB total FileChangeSet admission cap
MAX_CMD_CBOR_BYTES = 262_144                 # 256 KiB SignedRootOperatorCommand cap
MAX_JOURNAL_FRAME_BYTES = 16_777_216         # 16 MiB SignedJournalFrame cap across bare, full, other & all repo filters
MAX_BUNDLE_META_PAGE_ROWS = 65_536           # Greedy 0..65,536-row column cap per BundleMetaPage (InventoryPlan.lean)
MAX_BUNDLE_META_PAGE_BYTES = 16_777_216      # 16 MiB greedy BundleMetaPage CBOR cap (preflighted across all filters)
MAX_BUNDLE_META_CAPACITY = 65_536 * MAX_BUNDLE_META_PAGE_ROWS  # 4,294,967,296 (2^32) upper count ceiling
MAX_MYERS_WORK_UNITS = 262_144               # Metered Myers frontier + snake line-probe allowance (MyersBudget.lean)
MAX_PATIENCE_WORK_UNITS = 1_048_576          # Shared Patience anchor-scan line allowance across both sides (MyersBudget.lean)

KIND_MAX_UNCOMPRESSED = {
    1: 52_428_800,   # Tree: 50 MiB
    2: 4_194_304,    # ChunkManifest: 4 MiB
    3: 262_144,      # WholeBlob: 256 KiB
    4: 4_194_304,    # FastCDCChunk: 4 MiB
    5: 65_536,       # RawDict0: 64 KiB
    6: 52_428_800,   # RevisionHeader: 50 MiB
    7: 4_194_304,    # IntentRecord: 4 MiB
    8: 4_194_304,    # SignedJobSettlement: 4 MiB
    9: 4_194_304,    # SignedReceipt: 4 MiB
    10: 4_194_304,   # ScopeManifest: 4 MiB
    11: 4_194_304,   # CheckSpec: 4 MiB
    12: 4_194_304,   # EnvFingerprint: 4 MiB
    13: 4_194_304,   # PolicyConfig: 4 MiB
    14: 33_554_432,  # ScopeManifestPage: 32 MiB
    15: 33_554_432,  # FileChangePage: 32 MiB
    16: 25_165_824,  # RetiredWidx: 24 MiB (max 1024 + 81 * 262,144 = 21,234,688 B)
}
TREE_PACK_KINDS = {1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16}
DATA_PACK_KINDS = {3, 4, 5}
REDACTABLE_KINDS = {3, 4, 5}

CROCKFORD32 = "0123456789ABCDEFGHJKMNPQRSTVWXYZ"
CROCKFORD_REV = {ch: idx for idx, ch in enumerate(CROCKFORD32)}
FIXED_ULID_RE = re.compile(r"\A[0-3][0-9A-HJKMNP-TV-Z]{25}\Z")
SEGMENT_ID_RE = re.compile(r"\A[A-Za-z0-9._-]{1,128}\Z")
SLASH_ID_RE = re.compile(r"\A[A-Za-z0-9._-]+(?:/[A-Za-z0-9._-]+)*\Z")
SCOPED_ID_RE = re.compile(r"\A[A-Za-z0-9._-]+(?::[A-Za-z0-9._-]+)?(?:/[A-Za-z0-9._-]+)*\Z")

PROSE_EXCLUDED_BASENAME_RE = re.compile(r"\A(?:agents|claude|gemini|skill|copilot|cursor).*\.md\Z", re.DOTALL)
PROSE_EXCLUDED_SEGMENTS = {".claude", ".codex", ".agents", ".github", ".cursor", ".wvn", "tests", "__tests__"}
_U17_TABLES_B85 = (
    'c-rlndsI|cp6}P*=TsF1Y7$I`pqZHI?lrUe&aAAPyL!^Irt4HSjZ9*9qBBXDOfr9r+>V{tNu*;!(#gHuUA#dMK|w@R1eAxUD2RX}'
    'FGZdTih?2{BJ%JpqN1X8f8XCZRT`7dw4J_l=a0*&`t0A{`}h0p_v4f{S)Aq}@y9+RqStsv#4(TDD_ZFJI{C}b{Xcig!~U<(_rV;J'
    'q(?H+M~rY(oTJChKUn8f=@FO6`z5-izK3e@V14iF^@%~Ex9|~D#8fd&JSH9&PY7Qzot`Jfcf?cDPd+XDsi<D*JLlm#JS%32=U$j8'
    'o)Lec%i=G^cRi&IJyfUOC%*T~FWD;(<U=-E(fj@H&l>ttE#0+t^S;*yzeCv%RgV(Ad;N`={7MJPhtmI+i?IzoG*m->^L3s04U<WJ'
    'x#|yE>RmPTP}4k?n&k<rYUI2}@(V+DVyN+T3J$#95dZc|3Kv<0^$F{5t&83j?+WX*_XR&6ekwkt*cXDISIPY|y|Pyx`}=SaA*0L@'
    'f*&P<n{5Rhy&qX5`Fg##!^E{Hvruf7b)B&K47G{DWSS&YC+_8!t>1a5u}bd?-!R8y@7Fc+o4fD6mNN9UHs|J89=HDWSG@d)YW-u&'
    '6yj`4hA|T2E0f-krFihq)N2`{ejjT5+S=*ybE1p)fT2IzGeT=`kbL&=n&<vK#3O(|w~}zjOhc+J^%|+3wz&LQHAz@QzGan))E=tQ'
    '2n~3@=>L_M@H%=P1%FlXFX{Ww^i7l2zp}0p)@S|*=l{Uf{VVHy%T((XW8Lu(n|T%fo%N=$ZeJ&6M3{&E;Ks#6anRCxM)a<{ud-q)'
    'ZKgj!uk@O%c`&I~jjW$~l&VqS++Jf&_P*5n&_2S?|1e^8!usE=k6Hi0DlGrVN-xl~a#&uqdRyM7v{GRa)_=ALT7~{!s;ugf-X;TK'
    'U2Ih?PY=CACX*Dk{NDN*@e^wjtv5>~7M;nmR#@M#PPe{h%~PzAl2_tu)=dfp7bAtWZn|fZ+P+lME~{CXw`2&>_=96~V)36kAda~o'
    '>qBRh@}&-)WyooIP&M;wHpXvyl&|RDw^{J;K0G0Z?1p$(8R27Y$c1{0!;u%yfD_7>YP;w`2bS!|YlRGOnhD`R1P}?t0ZYtM2Ii9#'
    '1eGAD1VJSTxpR;<2WfMVHYbjh=fZX#GUg#;9x~=}TAW#t!N>?kMldph;pMGx$_PP52r@#D5dw=4<c6RIzd#KZKxF|`7C>bIau*_P'
    'A<`BiZ6Ru~2)3cf2t`IHGD0~GH3&mS7&5|;5e6@xhm+ao+}<b@2?WGI0s;yk0f8|41rP|^UjTuzkbuBMNWg61okS`v2(A_YL2$JI'
    '2!iqgAP7zu070-=0K5dJ?*cDD`CZ^8D8CE5gpPO@co{11MNk=Y(6)uZ92B$=m;<wgz#O<=2+WB!tMX?s`xWqWczHjcTK)=J^a1b+'
    '(mnuQL0vvbG@ImHWGn*aB4ZIS7rBcP$=^Jb77ENmX`#Tp1V{-~wbx*_7<dh4i-Ff*yBK&K86N|$qe348uS4Zy;B}~c47`EpC%_ws'
    'eu9n-Mtj46U=$t(1f%dUAb1HRAQ*KC1A@^9VZfUx=riCg;B%HR`fsByUjT2Tv%dh|Mv-46n!hXOWujS`=4mn*Qdp+>FJu66Lx4HJ'
    'LSP;c3IqdT1cfF#)ldo31B!*~v2Z<>sK*RVryg^fr4pbUgy=y)tRCY)?ib(?QIRj9q<4Xz1MhP^(AH3bLK5skIgsTFa+jOHUttVi'
    'LW|$UDx8bOu?XeU!bjagIH01!xhU`$bAlPL49y1uQXm0Ah%Nwv5M2PwL3AN72hoMVJVZl*d5DGruOYe^cn#6TKro_VKro_V!0UOK'
    '8^9aDCwWx&m(ia063rGFfN=}q1;+bEKDt2f!B9P*4T)nM$azo=jYYcN!J&EwzXg0AWnL-;bqO_CiWQWCQTy+r(&R0EY>@@r4=EO+'
    'C>KJeL6Ygr3=8&^EapZ|DFl^D3tY^gd`!BH%<Y_C#w=%6vTlQ+Tgh4t%o@&bU^Wv?@-WMXDfe$>nimE!%?n%M3a@Y)-x!ija<vz9'
    'R&j2wSB%+*<QVgFvV!O*%Q(G^txDOdi>-FCRR!nnCC#VhxEIFaI`L<6r59G)PU19~%<?v7vR53-*l^Q0rHrV^V^*XeXRc(Ooy>G*'
    'IqR?TisBNZxVCXDgX@^ptTVzMMwweU{QxtUt@bi=Ic2Yrp1?Ag&nb=Ur-<cNVxg4zQ#z+m_LL*UCT9MWqr?`HR||P`>X9i@))AkO'
    'hlyRPEby)J^^)6&iYz65U#1bMY0Pxy8fG>#hgrldCVn6rr&mv>%1rN`{<zGZUPW>aQOaWC8?xldswWj$LHwRvNhF`lHJn~VJV(Y)'
    'bv>mJtDl10{S-NRs*2<s;*aEVziz)5<$k|vKgwn9r<DIK_dnhB^lxO1|51O7+)t!*|1N(?toIiRc+~&*a{r9#8Dz)YKcjm_5)IzW'
    'mYI^+K2s=Q%S@!5nt4{r`e(~$dCNAUNgiT$F;5Vu%GzhkDEI2KW6w(B__IQm%yQ16*+#TdigT8)Ts{jP*35!cHZzY|Gz%V*XO+$R'
    'P;Pu~>vR3zk<l-fy(ncYGoG2iTuM}B3h@VW7pGJa6<JNBrNb%p#62b%uo3$N@Kfvn{}cFWE+pWm+aVDYy8mD){(=KJ8*1+Wv!V75'
    'FdMq>0JE{<yaUYM0*Ro|B>-FM0zIHuxE|xn6torqLE9j0gGRnN1{xg5e?(Eg<ij7+`d#2<MBf8mM)B_fFJmgd2fU2p-{VWdR!G1c'
    'cwY$bbM#YZAqVp3!22x0$@{?1(UA9nR}lSxppb-}@dFOzE6DtSHBj{rfLGz<L*P|Z>_gyH*nbGjMRXA`7tuwW1_z6Pxp1&(i@r05'
    '>pOF}9*fgs2<GV>7^(;J^nMK0`|+QEU$cZlehs_^EM^JCEk-+D)7!CFZ^vsWd@=Ak)IJ7YhwjJFrTYmEg^%@s?js!21JdFc2l5Tz'
    '6P9583GfEoegeFK)_np5Z@>u#1Y<nHfM8^Vq3ywXqr>!o?low17zgrSaMk$~_!l_;6nGPx@@K%CX!vKqn^67?coWt640sdDp8@}h'
    '=x>03h01UE`i<!4eAU54=nLR&D1QOGjRt%HyvOZf_qbSnj(fRF#?l!P0L2g>ARbaY?hg_A{Xq{X=G0?OJr=LW49!SAhJbuUAf^X&'
    '31=^QKryEtbLz2pJr=LWBK4TzB}Vtc7j9H-0T6`xEdYYhl?$L7q*rl)9t7!CT%ZR*dKDMwL6Ba>1$q#qS8)Lcat@p>1m>Wig}^)@'
    'lqF<@!pA(lm{2{Krxz2d2lMn|LiJ#tUQDPS%+pH?)dRYUvKKv|m{X5A^;o<fi`Qe3dMr|p<?1oiDi{c33H1wuez5K`Ob>!}mtlGk'
    'th)@;gJ9idm>vY{p2Kv{Z(&k?4!niv=bVNzJ_p`H-+vxSH?{4S6@2$eB~!>w4pWVA1=j)ba3fxC#OwLawSo!T6vH;fuuU;+Qw-Y_'
    '!#2gREo0j<wk<Pk%M9Bx!?uiV>HfmHX{?)O=%yLEX@+i^p<B+n<*Zw7=$0G0<%Vv#QKxdFPUS|O(%CkhZPN|gbi+2?uuV5?(+%5n'
    '!?u!bE7`Wvu&p#~D-GL9!?x0}tu$;i*fxW0GYs1d!#2aP%`j{;4BHIDwuWtM*tW*7tubtC4BHx`Z?af7i*>UM-7G^l%h1g-bQ@T='
    'fpr@U-3CLq!O(3m>eOJ=se$W+n|3O_IBjHYJq$O(dcH5OV8U~=;knuH+-!JmHas^Qo|_HZLbfer+d{*((6B8uYzqzBLc_Muu-$HP'
    'K5)x-K5*A}K5*lAy6^qer_Kj%`pyUL`%dH5ukea!FjfSGs=k7BDb*vPUhcGTPg=bvjU`?o4aN#VPKw7@ipN)q$5)ESSBl41ipN*E'
    ';j7&6RqpXs?(tRb@m22eRqpXs?(vmw_)0f?rF(p(dwivPe5HGQrF(p(dwew;zM2hR%^qLP9$(EKU(Ft0%^qLP9$$rquR_CDp~qLD'
    '$5)}pSE0vOp~qLD+ZWA>7-kfYrPD~$M;2C+V*1Xf>!+}O3iOFi_xmT2bVa2_p|?_fXVHC?TlCS;eU)4EJl$6s+q>Udot}5sblAum'
    '2hTzW&q#;9)5I{NjQ3cl=Y3Y8)OsVP?<+CPD5lf%K75aT-eaHl*k=Q4Hn7hI!>9h<D`Xw7xjL*l(x^9b>iNAnh8e|lGGUR;x&?S;'
    '*Wb>?d_`$Cx}w>lPXN6unl1YB*1IB$on#p=>Q49TI+1e44xxyMp9m58lZ{doT2%3K{&h4|CI?pF=M>^}nM#}`J2>SC^Dy!6WaR7$'
    'x+ldE6`4SMTILdIuOiNrRh+(;*}&;dL_euPJWZmHJTM#1Y=9jY<oH=O8Dsex%QslQNwmn@EZ^buh#<(3L6BoujwOCi=CEAAEMyiD'
    'Uyze*dzYEQ>C1!QvxMbR<_=~V(I(>N3lTrR<S}_NxWatJTei;62$Avtvz>W}*~vW0>}DQko?xD2o?@ORDsqtJA?66tA}<pKaW$ok'
    'u{_4|b(XKQJi+n=%Xe75L$aUTPqMdM8<G(+O%{c~=N4u$b33z?S;j19Rx)=p_b_Xibs?zXK9=`0n?g{-_7IfV9)i*jvwWE4qbwg~'
    '`54Q`SU$n>i4fE<k9}U|lq<}u%rT-W?-C=D716Xx3Nd~_2+^{Zq^1nQp_3FXSwlFRPgqkU4IC<==%HMaVv9&>LiEO7!srD;w2M%a'
    'NV&U~5hhXy%d!a(M<^q+hj9Efp>LS5Cyp}C<q)oxLS-$bUC$##bwPQMum!HxRS`ONQS|&N!hr;e4lXA&H&FCgBuQDxgqA%NO+QFD'
    'hk_>05)Pv9m@JaYb5ZU_!oFrg=TSm3${4;#2zNpcrS$@rGYKVIA?+mG-c3lnN_ws_!umUe=2%LL$|JZ?zpgaGsqLtJHKBika1Txg'
    'P(}-E>(Q|{w-Am&Z=iy(0{zl+g0QTQP<$ITog}nwCcVR`ZbCR}h1$0PYsLxHsKHg#;5zi2>4bLl2KVzl)TI)GH(X9wUQ38Yk6$^5'
    '9zqx2L4|72FNHOPrBH4=PMByR<e(aRG4Orc&^edTUX0czc;3}b(QR2I#lhkp$~_xR(e;gxP{vk_<!BDfQ0MSNsLL(F<tQ`@UfMB-'
    'uA_nV1%zvuNEa}I4XtpBk=}&P-cp2FvV)Mmhj0+cgxP+~*qfLt1M4t>t1zILiOzk5)fnVl^l9?|A$}C2aE&mIuDgtp$%EOYctY-a'
    'OdpJ8`UaT6{hmThZ%o$u6nD#;QNQcxusi$FN_0duM*2GbMRO31zO}{O?Ynkkw9xk@==;$T)C%ikKMLQmfp7zpp$XG$)iy!`#$zig'
    'xdWY3f!xz|6pexBo@~M;c&@?B$!K*C_rWu$B$nSK8Z(K;EX7)lLl14m1c^tB?qF$LYbVrUeXPL}k4LSJW5~{5LI2(6F(-?Q7`(0M'
    '$q6_pT8|>J2G3!#ZbH{3pd<FxV@h?nXIKpCT!>CwhEYAsbG!|eMBxRP2WK&9Vo>hDd34x4LOZ(nG|+~Y55P+e=IJg}axGkSpp~mI'
    'jJL4?<U*yp0&5>LA|1_YMb$>IAGBV_GQEMxk6BlXtsnzqd2A)+)}lLi#$YO=rm;XChPD$^xeFH2=;w9lrXA?S-DqzcHkkwHjf541'
    'PFU2Un`(>bH1F9aq!@1_sSi_r6J|sUww5Z);y&Okungndg)y&2L3><ewmeZvF_9(}QGvm`n=Mswc{|1uC@8^v!4}kq-K-of--@X+'
    'j2Ur&R~g245IBThTZ^qZW;1#NsKp{Kz@9UR@wfz}VqT44@RG1*#(;LL{Q=CY6f`;-qjeK~up0kwDhG?{5*AYtwzM3KU<$U8YBZ}E'
    'XaYKbF5o1v6zxp{YO!;LV`OS?x))+R_PRP?4D%owOXDI&@K%%?-Pm}NvEQ#mw})c{D}hezr*W$ZJFyvY*PTJ<xQYq8F^jKb`CW>('
    '(#(mX-p#`{SBBvkL9aQ{i480vtr7iqd!xJmj&8!FfiwX0pc6~ciTkis9RUV*pksFu4r4ML2S%~|Z^6<yhAuvcE{^l`bAP?Nvv*)^'
    '?Zb|_rU?#!E)2kUoBJ5c1iFA**yecO<)wQ9tD^O!dr;Q(yGJJfG8%~CDL(6-gjX?8F<9cefwkBuvM#u1=LujOXu&RD3$$TWw|fTa'
    '4tBT`x7|Zl?HQ=USVEU^3f)Q~)M1QbR=5YM20P{i(3<8RH$IszrnyIONxFLkE3m-EFoGG_0B&G+oZRdlP+l%4irqt-u+2Tb%Xhl('
    'B`qCZ)SbZ5VZz$aXvm#Z(Mq6s1I>VrN<!yd!rp2!NUD*u<#C@KK6LT(DfjV_qds*$f>`e(lu@55#5kn5>>v%Wf>}j8#5~OGWFBE2'
    'Wp)wiTE_BmW)JfOvzK%GnEjk`n&mSr53)SO@-TCRIm$d|lv2rcs9~QqY*piP=Sg`uL5-z%fF1-pzaulU)m_=Dl$jhpCO2{zNiT#s'
    'YJQF?WC@3BRN0uPR_9Ryh244Tk7Pu?+MG|8QTgibeAOxw^40o$RguY@{zF;Mafz@ZpX};6{TjW@6{@=mRSvfmk^+T$3e`y=D~i<O'
    'B4luQ*DT9Q)NLi|=rSSK)tl(UVWAObAuKdPim#_o(e<(nvGBgAE7U$MhkH!)5%P>4Dtbtt@kSxLb1Y|bEOb%ULq!iS-4`$47q8qG'
    'uih8Oax8Dk%3R&eE<IHAIJ?<(U({1C-%lm6woMg#um@EDbwEx8&DQ>P!r0Px0}(iEZ}W+p?cV0wfprUM7fAFnHvJ>OAaD~{vxG7#'
    'Nn;qXrP$G0k(3T;1K%HU?rqL>?}4Xsy=jMp6p0h?6q)XZupbx$ZUSk)GPcJ1hYW9$(Ku;h^4vGd<~;Z5(*s-s?gFkaV{<Ci=?ZqN'
    '7F;k-0cTcH+IdJ<ff$_k>u~?7fYbzx069pz0VHE{?gY*NQAKX>hFt`d0`<Vkt?uJ69nv94<D1<l|0V3{2aAygEX6*b0I3Ahc3?A~'
    'orP4%F-SLo7#skrfgC;xfPyWgat^pqiv1hMLq2c}(IH5eKBSF}zHvA;sy%2bC8NE#bQ~*pUm&jmt9DX`3sMY@?M|F7Igr9bY2J8_'
    '^V&*O9T?mVPq?WKLAu26O~52@8kf=mp!nA`J`f6Uaoz)r0t1vDxtA;_N!W%HtrXY^@Eg|hMw&MFAZ_38Wgr{}bq?1JX#9wV?kuJE'
    '?4|8?07>V8GnBp>N8<sY8@L68<D}fRnC9?e<7RT?09iLeYQl-xR_{JaS-R~xPfLIeKrztgxy$f7X)?~(OyDH29oM@fKnJexiCt92'
    '9!Qf&8-Wyw19=d*+D*ARIF%a^Ed;iHLY;)9d%#+}V%&su;S=NXbOBh>PnKtJjhetUsu|~b#;3-mDvpG~FzQ9DyEMRw1AYziw%|?g'
    'c<h&s|7@TS=mhrSaBC(Xw{hW(1`c<)?`juEC^HFC7Sd7=3;iIhhmhNe%R5kjSKr)=q<aF=s^3s4xL@R7rKBT}4pPz>gsg7&y<<19'
    '^g3xI>>}KTbP)fUvFa8{HMr9s0EUsa5|@<f9{2T;?<}Lh1Q3mD`nua>wgb^(TrMvGrC%7gnnvKzUDCJ(-AlOS^xZ?_T!j62H>~V;'
    'UwkrwmH&%oCxpAeO<)V|`x~(XHsES>CW@xw8oWdl#gbGo=)Ng+0C9<w=ER*T4Jb>ZXlgRyHm*<!c(vL5TXF}X;<x&@5f`i85%(1<'
    'nqM)2%-_+R#9eFWD)LYbX?cd#c>T`8+DgX#D?5wQDu8|K36sC4YB=4uv1{3sGzMhk5K4h{xSVBqz!x^Y-y~e-*Glw5IKMBE@<F`M'
    '@oyG<ojZe!yv<hQYQB04NeuwMkDLdJBixtt7N8xNEFqQrGB+;aQWz11PAsSBeq0ZmfqbMnal<-{x0?0QSWuA808U&UV`?b(45aWF'
    'j4|$#5xDs`06UOYu#Z$4f#ZlCZ@>WHx>>!Sq%^!d-*&lgpFPc#mfJ$;N3@_7Jq+p85N?53MkQEKkrB8u#=#4uvNBY+os`Rf6<APf'
    'hTVHu6tE7j6X#)(f}b@KfVDs=&b{p{0egTUpsLGi{06cXcj7a^7F>*TA?<-Q9P56U=|ox!qHRDgu=5x>INw7!dYn+S1hWcn^Vfit'
    'OJFff8H12E_mOlGDyM<%r_k-E;Q-MN&#zd+z$j3-6c=qE2{-kDrS3a>0dO9O!4G!b32+K2951`K5bcL_1{l6TWpv{$y$>i$#CSm3'
    'O;?AlS1EI73=@7Sh8I}xx$g5#|0sTFEVzaC;nl4U$i(gcCQy8jGNO`cBwF$7TNQ96lMBPXwATHWa5#a^pNl{$UWcy&Dfks}YZ9ep'
    'LaM;)L-$7f(gsW-dMlrhR)Amg(n&7?KP#oJz|U<(TmwoQLUb=)I7)CZ=HjiRA%`+nZy;Ps#jyhP<0WKC0i~6sVa*kK8}B5HLSSbR'
    'r48Wiy>ul`54^(X<5$jl;2v-=9Y3S(^fumNYVljf-AZI+U@r%TcOhCwDierC*OQdAkC4(p*o_}Px>n;5g>(;y#;eUTU?s2{aJG5Z'
    'St??#%(^t&>73mUT%O(JY8CWyOeZXzrF2$0rKHtCZvb>q=4hfp$ODSvRAq$fyIzw{n-V2YxdJ0>&qUd##n?Jrfi#KZq-lvXCCZtN'
    'qTdy`#AZs8eu*|U*=AmDQ<H4%u0T2*>5!yDu}TxmrA(EAUi;`|+@&e2r4pse7}d8zQwvnFN}5*Ll-0IwSKvC^ZCBv9BGyQ`-X>|t'
    '*GtooGBZb>a0PCVrW~8dv#IM;zYR9Ez-HNGJM0RiBbE+OIv{C$H%Un^jx-2#I5ufYyQ0LYa*68OqM5czugy^3AziM(Z8o0~#jnJs'
    '?v&m;(4tD|vq$>vw5hwLxyq*QLRz)WTx)x#-geRzIH8EWQXUfOKAWjg`t7%=4bt3VQ=8CGI$`N(JwkJwR<)D|rP!(pIzbO=vO|hP'
    'ijt_xB-MMp;?<^^&MC)Tfk$lSE^273I3mr*Y^GyUNmk`@)wjo{c1iC(6y766uQc`BO#RYtz^1HHMW3XOK4&uxO1}%#TdEk4<|{V!'
    '5~@I_FCC|JUXDm{PRa{X(wRD>iAz#kk)l&kQdPN9^)6Pt1~oBeQ^%y~hD{l_b-Ds4ZO`396P=of(8Rbj#b_c*n;EAK(y(eGQJZiD'
    'j%k8U<r`8=Xre?_k~A?P#SLx7xYp+iyd_1lX1XIycctHQZCa|<?mD5+AxuXwoxODEhD#YK1-&TJVVkRovqBzJlyFr>s=nEp47VxK'
    'm|l^#XQFM>V$pWm6yv2SL7JAznZuY~2{zL*>9^FTrr69YZ0a&JnT}mLZ|PLsqlpz#(ndqu%z2vjnvyA%XjR6lzLlCvucH~#lwngc'
    'F}<=dy{;=_t(4g|Nn3rkGz}{=b1}U(N>i>)<lEFN)o-IsEwovRY|2V%O&}fEbS%?}TPQ`5lv|{vGq+h&Ius>dl?keEt7a;eURyA|'
    '%B1%d<+>|yyUk}*@hi2d<<h$hjoKxBs-<7KO|6pVJv7gdR%0{Q*`C>p?!TpoeNtW(YJ<(xB>fs~>V9c%wW-Z$E1lYONYj~2NALkD'
    '+odR0#SJ>9HF-#i!-}$0mCID`Y{lz<W;%}<cGPC><{5TWnvdH|$EA{@$`z{b37gt2y-%U=6H=U%rqedlY3X;yrevt%6lU0Yn@HEx'
    'v(oP(^_eQpNb^;jdKtB#)0|FlI=V-xqouqkB^}<wnz$^*RVj`rN}4LuRqt(z*I7+mv#Hml>84G&j!Aac_M8i?4A(@YCaz0UtR|v0'
    'xk~eo$2?2W#8S+&Ynr%A`>_<aG*PN5%QQhJ{!L9}X#UqR)ox3XqM0V8>7Mjkp-oGp!6|?GqC-Sm0_q&quHmV9n%JPpO`5qtyF-od'
    'Q|^+HLYv;Cq6{DsXLDim(?qo<_i5&ODz#H?rNmBoSQ8zZ?9$9fP?a{DvRPFR+9q9ro7B7H>z?9rEt4k{(XA*)6|dvUxGP=B*ThCm'
    '7HQ@}F7FhIxP$WUD#{r|;<>y!P1I<zK{M~=@`|~<PE8!rWVdEMit-NFlr5^-j`E7QJQtVOtB7NY(xrIyaCzG_u~m~hG;@h|ljfKv'
    'iZxlLnM)~l$C7FjE6H<U8jT=@xzBdk#9<^HvWZSxjC0&PXrro~B^;4M5Qk}soKPkp-m=9yXWxc&hfLbNGqqc;y-)ONqDPbcnz>J#'
    'F`&@^p47w%O`g`wr?eSoD52bPP7@=Vyrh{gXfv)r<-8_FHF;SxU({w?)kdj+OUi^RVde$&%SFQGS^W@CD-q7wYf$1^+db-!Z7PY|'
    ')i`I{4=+<=cgKod4iRHfDjl-IF*VLE;_WX~Id)U0G&w|^#dnomWY{lIPqjEiyv4V`E(+~0w2?xr=y8Z87Uj4@9&^Y|7M}{cs3gsF'
    'Wx^p6Ext{5(QJ1*<HQBW1@d;zA(AZ0s6&o8WRYdcaXS)kJH#@J?}%ND+FzJ-IGt@`hXW@2$bYN2Vi%h&%65m`=9ucVi*Wn%I~__X'
    '*KN!$wpe_V?IMNiHf|SNExzmRBHRA_euuJ`t9QdLiY>|^hwO037K_g|yV!1jzKbR>)zB{5EWWjNQD=9N=Ac8I<x1YRivt$rv_tkg'
    'WUIxe!!8clpC2NVWpdIk4qANs?c%ik`5O-98Wj<E*ddZF0o{}zIN%W5ECIugNNU5lqlyeVEtVq|r?X>btk*qPzNy114_j|ht0KKn'
    'q|?jXWtHKS6<BALy;d5OJ}XVorC#cQRc3g}K~jztiC(eJWI1G=q>;O1l}TRmid7l2-X;IzWRol>tlY)cd*u0$Rd#X_om@nRm$}<2'
    '521*9t2~J!PN9gCUg{aEtn`v+xrkmaVwj7#Y?Xap@~Tz2#zkD`B5rXJ7m0&vHz`j%cEgK&-SncOe%J%ICkT_4a}dv4TVo~)M9vhE'
    'J4I}q;-cBTVG8W?h-)16Q=QHzYv)u9b?wxV=)@{n=<9T@SGW7}==(;5cg$^_?%y_jID+D>Pd(lAlxTa(8GhlfQ~icr?K4~a{M$$f'
    'Z1r0eUKQB%w9C2SC$;_;Y5KSLPjB=WP5xNVt^T9VD*-Jt{M%+gcSd4()2lr*O}#T8@0)p^I_Tug!KlHVGVi(AmCi<=m={sOIOY;&'
    'A~WelG=Dj9@H@LXWe>BKIJ@peRCw=;?d|O;N(I(eC85o?7vf1<q_bBUfjDZr<0^e_v!?FUXw%uEspS-APT8+fULzsV`xwOI+C5sl'
    '5q1$}4~VfVPE4;zyNI?2#M+f`S`@P*fJh(;hz4SSSm-XXi$r@sl3j^IEWs|8+5?u^m3SyD0TO^jU@4FUEQ9WHyGW%~5V*oF(kMKk'
    'thS3aNXWE{wVaS+7aQyWd3Gfk`nh(o(H@X*S5n|&Ij{mq1=4_(Kst0c(F(Q)Y_%(^5G$fZYY!;4D;ZE&4P*jqfVIFnAPc%BcCo`A'
    'u+vUUtJE&a>;dH@o=|q#MU_3E8p*ruVvjwbhLh{<Vjrr!*De~k$}P0Ok<dyDniCG&#Swcz7YsY?;;22Ko5U>jgk7Ap2b^Lj19mZJ'
    '4;Zp5>rsI-c5&7oFl<+{QKuXr7uW!71oD7<=$^BS3-*9ZcBKHZ^LBC39&p*N6hdJWPy}oSwg6j!VxYu<DOT^m5*Q<nJX=mK&Zq|*'
    ';-Dj--GOP;Na?lyHz_?!J?RjAj(}5+8?MHqVs#*9V<vMe@ye_NEVnZc5+|RInvG*9el{j+BC&tUhS|IviEF0R5qp(=oYKfT&8&Zs'
    '*x^0EDOd0|bCob|9*20HQzszaV$m5yVmQzboDPDAD2UNP$d7{<Pbe@AKs-aJ_1a8arEEdM)*zH$9E7@@L&ACB0&p?tbWc>-wA2vz'
    'Y@5&RVs<bOGmkL4n8%ns%wA?6v!6LI9~C;w@-TCBK1#hZUtFD!E5x<=Vw{B=^TkaTZp|0BS(uzJ?vfDeyDkJf;W$@ma|m}na~rdS'
    'xr4crS;5@JtYTI(Ynk;Ss8R#Vjm+i{RH-9G9120Xogv}~3tb_in}y>cqKAdv5OFdD*NB^BGJ68J1>7cFFx?Bev|&ZcfM`xoF}(&8'
    ')Y8n_GN0AiDoR;{pukj=tzL9)``OkUTnmbG)byy-Oxc>J`nTn&V|0gz%vZ<gkciG#W2sU}2#&~<eD$)caYkdl>fMm9TAK3J;qWz)'
    'qN-5!-d(6F)rIO<cokhNir{p2ks2O*<+xH&qF!2dw)B<kdXvbd@5XwQHK*QmgW8ct(Smvtt=If|6B@sv-qf^e<ldCg9uwBb2!c3q'
    'uE#Xu6Yvx9$j`qeP4Rgo1No)ccjcq~sZ8aeROQi}TopnW(p9-ZVR;RL)rz2xRMrWRs)&_F(mF-vDI$krDutUAxmhvHcR<*oD27y`'
    'h!Q<(CzPd^N)h+>KdiB$Yt;!6D*o7pM1D=0S62a=*C0hlfuLfd6|qE!Byr#AO)(<=hWpYwA}p`Sp9y-TQ^?<m-^oWDKRkYN>f_?a'
    ';sy0D*zMQ<y)XV<`Aqztq^Z=y^fs-3){95`{N&p`FZ_pH>Mj4Izh}j_nUIhCr_2|Bwx{K(+K<G4?nl;sWUl?F$o!b_JdsaihKP(1'
    '5gQ^R`4b&Nr-W#nFJkZy^cL6i;{WMKaSL_wzvQ3gW99Cr|F;YAeqg}xSRasmz9H}7_>{*aKM(8pKY|ZWe1*X02^s%u?;;^QpC>HQ'
    'ADNKfDCpyL_SYOaCGeR##U=2=%pLwbu}M~jsdpprpH+qB@1K88eB<+^EH(d7Jo2-B+MjXFe%(WR+r@k#T7N7K<O^d1Dlfo49SE_9'
    '!rcV|8<X`e$#)Bc_)nOWR{EOc!Ldgx>&b7(ixXdS9r#oKe1O=32aacxl<lb|<qvs|O*4tL^i890IDIKDb5l*ClfH%Yt)2Fjmj1hl'
    'CdJD}AqPl)SR*{c<S*}-vrehv|9}7F@BVc{uJQU4t_1t7|0MpbPyC<D(ONP0>mE5*e8VHZ5<5TDDa3!t&$>q$r`=C|%e!BA(YL)l'
    '2D~U9@o5?tv%mfGe*nF*1@-'
)


def _load_u17_tables() -> tuple[dict[int, int], dict[int, tuple[int, ...]], dict[int, int], dict[int, int]]:
    raw = zlib.decompress(base64.b85decode(_U17_TABLES_B85))
    pos = 0

    def get_u() -> int:
        nonlocal pos
        val = shift = 0
        while True:
            b = raw[pos]
            pos += 1
            val |= (b & 0x7F) << shift
            if not (b & 0x80):
                return val
            shift += 7

    def get_s() -> int:
        u = get_u()
        return (u >> 1) ^ -(u & 1)

    n = get_u()
    ccc: dict[int, int] = {}
    p = 0
    for _ in range(n):
        p += get_u()
        ccc[p] = raw[pos]
        pos += 1
    n = get_u()
    exp: dict[int, tuple[int, ...]] = {}
    p = 0
    for _ in range(n):
        p += get_u()
        ln = raw[pos]
        pos += 1
        exp[p] = tuple(get_u() for _ in range(ln))
    n = get_u()
    join: dict[int, int] = {}
    p = 0
    for _ in range(n):
        p += get_u()
        join[p] = get_u()
    n = get_u()
    fold: dict[int, int] = {}
    p = 0
    for _ in range(n):
        p += get_u()
        fold[p] = p + get_s()
    return ccc, exp, join, fold


_U17_CCC, _U17_EXP, _U17_JOIN, _U17_FOLD = _load_u17_tables()


def _is_int(v: Any) -> bool:
    return type(v) is int


def _is_bool(v: Any) -> bool:
    return type(v) is bool


def _req_int(v: Any, lo: int, hi: int, field: str) -> int:
    if type(v) is not int or not (lo <= v <= hi):
        raise ValueError(f"invalid int {field}: {v!r} (expected {lo}..{hi})")
    return v


def _req_bool(v: Any, field: str) -> bool:
    if type(v) is not bool:
        raise ValueError(f"invalid bool {field}: {v!r}")
    return v


def _req_utf8(v: Any, lo: int, hi: int, field: str) -> str:
    if type(v) is not str:
        raise ValueError(f"invalid tstr {field}: {v!r}")
    blen = len(v.encode("utf-8"))
    if not (lo <= blen <= hi):
        raise ValueError(f"invalid tstr UTF-8 byte length {field}: {blen} not in {lo}..{hi}")
    return v


def _req_bytes(v: Any, lo: int, hi: int, field: str) -> bytes:
    if type(v) is not bytes or not (lo <= len(v) <= hi):
        raise ValueError(f"invalid bstr {field}: len={len(v) if isinstance(v, bytes) else type(v).__name__}")
    return v


def validate_segment_id(s: Any, field: str = "SegmentId") -> str:
    if not isinstance(s, str) or not SEGMENT_ID_RE.match(s) or s in (".", ".."):
        raise ValueError(f"invalid {field}: {s!r}")
    return s


def validate_slash_id(s: Any, field: str = "SlashId") -> str:
    if not isinstance(s, str) or not (1 <= len(s) <= 128) or not SLASH_ID_RE.match(s):
        raise ValueError(f"invalid {field}: {s!r}")
    if any(seg in (".", "..") for seg in s.split("/")):
        raise ValueError(f"invalid {field} traversal segment: {s!r}")
    return s


def validate_scoped_id(s: Any, field: str = "ScopedId") -> str:
    if not isinstance(s, str) or not (1 <= len(s) <= 128) or not SCOPED_ID_RE.match(s):
        raise ValueError(f"invalid {field}: {s!r}")
    for part in s.split(":"):
        if any(seg in (".", "..") for seg in part.split("/")):
            raise ValueError(f"invalid {field} traversal segment: {s!r}")
    return s


def is_nfc_u17(s: str) -> bool:
    """Exact standalone Unicode 17.0.0 NFC check (matching UnicodePath.lean, independent of host Python UCD)."""
    if s.isascii():
        return True
    dec: list[int] = []
    for ch in s:
        c = ord(ch)
        if c < 128:
            dec.append(c)
        elif 0xAC00 <= c < 0xD7A4:
            i = c - 0xAC00
            dec.append(0x1100 + i // 588)
            dec.append(0x1161 + (i % 588) // 28)
            t = i % 28
            if t:
                dec.append(0x11A7 + t)
        elif c in _U17_EXP:
            dec.extend(_U17_EXP[c])
        else:
            dec.append(c)
    i = 0
    n_d = len(dec)
    while i < n_d:
        if _U17_CCC.get(dec[i], 0) > 0:
            j = i + 1
            while j < n_d and _U17_CCC.get(dec[j], 0) > 0:
                j += 1
            dec[i:j] = sorted(dec[i:j], key=lambda x: _U17_CCC.get(x, 0))
            i = j
        else:
            i += 1
    out: list[int] = []
    first: int | None = None
    marks: list[int] = []
    last_d = 0
    for c in dec:
        d = _U17_CCC.get(c, 0)
        comp: int | None = None
        if first is not None and (last_d == 0 or last_d < d):
            if 0x1100 <= first < 0x1113 and 0x1161 <= c < 0x1176:
                comp = 0xAC00 + ((first - 0x1100) * 21 + (c - 0x1161)) * 28
            elif 0xAC00 <= first < 0xD7A4 and (first - 0xAC00) % 28 == 0 and 0x11A7 < c < 0x11C3:
                comp = first + (c - 0x11A7)
            else:
                comp = _U17_JOIN.get(first * 0x110000 + c)
        if comp is not None:
            first = comp
        elif d == 0:
            if first is not None:
                out.append(first)
            out.extend(marks)
            first = c
            marks = []
            last_d = 0
        else:
            marks.append(c)
            last_d = d
    if first is not None:
        out.append(first)
    out.extend(marks)
    return "".join(chr(x) for x in out) == s


def simple_casefold_u17(s: str) -> str:
    """Exact standalone Unicode 17.0.0 Simple Case-Folding (1-to-1 C+S map, matching Unicode17.lean)."""
    if s.isascii():
        return s.lower()
    return "".join(chr(_U17_FOLD.get(ord(ch), ord(ch))) for ch in s)


def validate_repo_path(path: str) -> list[str]:
    """Validate PS-CORE-04 RepoPath: Unicode 17.0.0 NFC, 1..4096 UTF-8 B, 1..255-B legal segments."""
    if not isinstance(path, str) or not is_nfc_u17(path):
        raise ValueError(f"RepoPath is not Unicode 17.0.0 NFC: {path!r}")
    pb = path.encode("utf-8")
    if not (1 <= len(pb) <= 4096) or "\x00" in path or path.startswith("/") or path.endswith("/"):
        raise ValueError(f"RepoPath length/slash/NUL violation: {path!r}")
    segs = path.split("/")
    for seg in segs:
        sb = seg.encode("utf-8")
        if not (1 <= len(sb) <= 255) or seg in (".", ".."):
            raise ValueError(f"RepoPath illegal segment {seg!r}")
    return segs

# RoleId permissions per action on repository `r` (0=GlobalAdmin, 1=RepoAdmin, 2=Lead, 3=HumanReviewer, 4=PolicyOwner, 5=ReleaseOwner)
ROLE_PERMS_SUBMIT = {0, 1, 2}
ROLE_PERMS_APPROVE_LOG = {0, 1, 2, 3, 4}
ROLE_PERMS_QUALIFY = {0, 1, 2, 4}
ROLE_PERMS_QUEUE = {0, 1, 2}
ROLE_PERMS_LAND = {0, 1, 2}
ROLE_PERMS_RELEASE_AND_SEQ = {0, 1, 2, 5}
ROLE_PERMS_MODULE = {0, 1, 2, 5}


def encode_nibble_segment(seg: str) -> tuple[str, str]:
    raw = seg.encode("ascii")
    return (
        "".join(chr(97 + (b >> 4)) for b in raw),
        "".join(chr(97 + (b & 15)) for b in raw),
    )


def decode_nibble_pair(hi: str, lo: str) -> str | None:
    if not hi or len(hi) != len(lo):
        return None
    out = bytearray()
    for ch_h, ch_l in zip(hi, lo):
        oh, ol = ord(ch_h) - 97, ord(ch_l) - 97
        if not (0 <= oh <= 15 and 0 <= ol <= 15):
            return None
        out.append((oh << 4) | ol)
    try:
        s = out.decode("ascii")
    except UnicodeDecodeError:
        return None
    return s if SEGMENT_ID_RE.match(s) else None


def encode_fixed_ulid(high63: int, low64: int) -> str:
    if not (0 <= high63 < (1 << 63)) or not (0 <= low64 < (1 << 64)):
        raise ValueError("FixedUlid components out of range")
    val = (high63 << 64) | low64
    chars = []
    for _ in range(26):
        chars.append(CROCKFORD32[val & 0x1F])
        val >>= 5
    out = "".join(reversed(chars))
    assert FIXED_ULID_RE.match(out)
    return out


def decode_fixed_ulid(ulid: str) -> tuple[int, int]:
    if not isinstance(ulid, str) or not FIXED_ULID_RE.match(ulid):
        raise ValueError(f"invalid FixedUlid: {ulid!r}")
    val = 0
    for ch in ulid:
        val = (val << 5) | CROCKFORD_REV[ch]
    if (val >> 127) != 0:
        raise ValueError("FixedUlid top bit must be 0")
    return (val >> 64) & ((1 << 63) - 1), val & ((1 << 64) - 1)


def encode_pack_ulid(writer_epoch: int, per_epoch_seq: int) -> str:
    if not (1 <= writer_epoch < M_SQL_MAX) or not (1 <= per_epoch_seq < (1 << 64)):
        raise ValueError("invalid pack incarnation_ulid epoch/seq")
    return encode_fixed_ulid(writer_epoch, per_epoch_seq)


# ============================================================================
# 2. RFC 8949 §4.2 Core Deterministic CBOR Codec
# ============================================================================

@dataclass(frozen=True)
class CborMap:
    items: tuple[tuple[Any, Any], ...]

    def __init__(self, pairs: list[tuple[Any, Any]] | tuple[tuple[Any, Any], ...]):
        object.__setattr__(self, "items", tuple(pairs))


def _cbor_head(major: int, n: int) -> bytes:
    if n < 0:
        raise ValueError("negative unsigned CBOR integer")
    tag = major << 5
    if n < 24:
        return bytes([tag | n])
    if n < 256:
        return bytes([tag | 24, n])
    if n < 65536:
        return struct.pack(">BH", tag | 25, n)
    if n < 4294967296:
        return struct.pack(">BI", tag | 26, n)
    if n < 18446744073709551616:
        return struct.pack(">BQ", tag | 27, n)
    raise ValueError("CBOR integer exceeds u64")


def cbor_encode(val: Any, depth: int = 0) -> bytes:
    if depth > 32:
        raise ValueError("CBOR nesting depth > 32")
    if val is None:
        return b"\xf6"
    if val is False:
        return b"\xf4"
    if val is True:
        return b"\xf5"
    if isinstance(val, int):
        if val < 0:
            raise ValueError("Ring 0 forbids negative CBOR integers")
        return _cbor_head(0, val)
    if isinstance(val, bytes):
        return _cbor_head(2, len(val)) + val
    if isinstance(val, str):
        raw = val.encode("utf-8")
        if len(raw) > 65536:
            raise ValueError("CBOR tstr > 65536 B")
        return _cbor_head(3, len(raw)) + raw
    if isinstance(val, (list, tuple)):
        if len(val) > 65536:
            raise ValueError("CBOR array > 65536 items")
        return _cbor_head(4, len(val)) + b"".join(cbor_encode(x, depth + 1) for x in val)
    if isinstance(val, (CborMap, dict)):
        pairs = list(val.items) if isinstance(val, CborMap) else list(val.items())
        if len(pairs) > 65536:
            raise ValueError("CBOR map > 65536 entries")
        encoded_pairs = [(cbor_encode(k, depth + 1), cbor_encode(v, depth + 1)) for k, v in pairs]
        encoded_pairs.sort(key=lambda kv: kv[0])
        for i in range(1, len(encoded_pairs)):
            if encoded_pairs[i][0] == encoded_pairs[i - 1][0]:
                raise ValueError("duplicate canonical CBOR map key")
        return _cbor_head(5, len(encoded_pairs)) + b"".join(k + v for k, v in encoded_pairs)
    raise TypeError(f"unsupported CBOR type: {type(val)!r}")


def _cbor_read_uint(buf: bytes, pos: int, ai: int) -> tuple[int, int]:
    if ai < 24:
        return ai, pos
    widths = {24: (1, ">B", 24), 25: (2, ">H", 256), 26: (4, ">I", 65536), 27: (8, ">Q", 4294967296)}
    if ai not in widths:
        raise ValueError(f"non-deterministic or indefinite CBOR additional info {ai}")
    w, fmt, lo = widths[ai]
    if pos + w > len(buf):
        raise ValueError("truncated CBOR integer")
    n = struct.unpack(fmt, buf[pos : pos + w])[0]
    if n < lo:
        raise ValueError("non-shortest CBOR integer encoding")
    return n, pos + w


def _cbor_decode_at(buf: bytes, pos: int, depth: int = 0) -> tuple[Any, int]:
    if depth > 32 or pos >= len(buf):
        raise ValueError("truncated or overly deep CBOR")
    b0 = buf[pos]
    major, ai = b0 >> 5, b0 & 0x1F
    pos += 1
    if major == 0:
        return _cbor_read_uint(buf, pos, ai)
    if major == 2:
        n, pos = _cbor_read_uint(buf, pos, ai)
        if pos + n > len(buf):
            raise ValueError("truncated CBOR bstr")
        return buf[pos : pos + n], pos + n
    if major == 3:
        n, pos = _cbor_read_uint(buf, pos, ai)
        if n > 65536 or pos + n > len(buf):
            raise ValueError("invalid CBOR tstr length")
        return buf[pos : pos + n].decode("utf-8"), pos + n
    if major == 4:
        n, pos = _cbor_read_uint(buf, pos, ai)
        if n > 65536:
            raise ValueError("CBOR array > 65536")
        items = []
        for _ in range(n):
            v, pos = _cbor_decode_at(buf, pos, depth + 1)
            items.append(v)
        return items, pos
    if major == 5:
        n, pos = _cbor_read_uint(buf, pos, ai)
        if n > 65536:
            raise ValueError("CBOR map > 65536")
        pairs = []
        prev_k_bytes: bytes | None = None
        for _ in range(n):
            k_start = pos
            k, pos = _cbor_decode_at(buf, pos, depth + 1)
            k_bytes = buf[k_start:pos]
            if prev_k_bytes is not None and k_bytes <= prev_k_bytes:
                raise ValueError("non-canonical CBOR map key order")
            prev_k_bytes = k_bytes
            v, pos = _cbor_decode_at(buf, pos, depth + 1)
            pairs.append((k, v))
        return CborMap(pairs), pos
    if major == 7:
        if ai == 20:
            return False, pos
        if ai == 21:
            return True, pos
        if ai == 22:
            return None, pos
    raise ValueError(f"forbidden CBOR major={major} ai={ai}")


def cbor_decode(buf: bytes) -> Any:
    val, pos = _cbor_decode_at(buf, 0, 0)
    if pos != len(buf):
        raise ValueError("trailing bytes after canonical CBOR value")
    if cbor_encode(val) != buf:
        raise ValueError("non-canonical CBOR encoding")
    return val


# ============================================================================
# 3. Pure-Python BLAKE3-256 + FIPS 180-4 SHA-384 / SHA-512 (`HashAlg` 1..3)
# ============================================================================

_IV = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
]
_MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
_CHUNK_START, _CHUNK_END, _PARENT, _ROOT = 1, 2, 4, 8
_M32 = 0xFFFFFFFF


def _rotr32(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & _M32)) & _M32


def _g(s: list[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    s[a] = (s[a] + s[b] + mx) & _M32
    s[d] = _rotr32(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & _M32
    s[b] = _rotr32(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & _M32
    s[d] = _rotr32(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & _M32
    s[b] = _rotr32(s[b] ^ s[c], 7)


def _round(s: list[int], m: list[int]) -> None:
    _g(s, 0, 4, 8, 12, m[0], m[1]); _g(s, 1, 5, 9, 13, m[2], m[3])
    _g(s, 2, 6, 10, 14, m[4], m[5]); _g(s, 3, 7, 11, 15, m[6], m[7])
    _g(s, 0, 5, 10, 15, m[8], m[9]); _g(s, 1, 6, 11, 12, m[10], m[11])
    _g(s, 2, 7, 8, 13, m[12], m[13]); _g(s, 3, 4, 9, 14, m[14], m[15])


def _compress(cv: list[int], words: list[int], counter: int, blen: int, flags: int) -> list[int]:
    s = list(cv) + list(_IV[:4]) + [counter & _M32, (counter >> 32) & _M32, blen, flags]
    m = list(words)
    for _ in range(7):
        _round(s, m)
        m = [m[i] for i in _MSG_PERM]
    for i in range(8):
        s[i] ^= s[i + 8]
        s[i + 8] ^= cv[i]
    return s


def _words(block: bytes) -> list[int]:
    p = block + b"\x00" * (64 - len(block))
    return [int.from_bytes(p[4 * i : 4 * (i + 1)], "little") for i in range(16)]


def _xof_bytes(cv: list[int], words: list[int], blen: int, flags: int, out_len: int) -> bytes:
    out = bytearray()
    ctr = 0
    while len(out) < out_len:
        st = _compress(cv, words, ctr, blen, flags | _ROOT)
        for w in st:
            out.extend(w.to_bytes(4, "little"))
        ctr += 1
    return bytes(out[:out_len])


try:
    import blake3 as _c_blake3
except ImportError:
    _c_blake3 = None


def blake3_xof(data: bytes, out_len: int = 32) -> bytes:
    if _c_blake3 is not None:
        return _c_blake3.blake3(data).digest(length=out_len)
    chunks = [data[i : i + 1024] for i in range(0, len(data), 1024)] or [b""]

    def chunk_out(chunk: bytes, idx: int, is_root: bool):
        cv = list(_IV)
        blocks = [chunk[i : i + 64] for i in range(0, len(chunk), 64)] or [b""]
        for bi, blk in enumerate(blocks):
            fl = (_CHUNK_START if bi == 0 else 0) | (_CHUNK_END if bi == len(blocks) - 1 else 0)
            w = _words(blk)
            if bi == len(blocks) - 1:
                if is_root:
                    return _xof_bytes(cv, w, len(blk), fl, out_len)
                return _compress(cv, w, idx, len(blk), fl)[:8]
            cv = _compress(cv, w, idx, len(blk), fl)[:8]
        raise AssertionError("unreachable")

    def parent_out(left: list[int], right: list[int], is_root: bool):
        w = list(left) + list(right)
        if is_root:
            return _xof_bytes(_IV, w, 64, _PARENT, out_len)
        return _compress(_IV, w, 0, 64, _PARENT)[:8]

    if len(chunks) == 1:
        return chunk_out(chunks[0], 0, True)

    def reduce_sub(cvs: list[list[int]], is_root: bool):
        if len(cvs) == 2:
            return parent_out(cvs[0], cvs[1], is_root)
        ln = 1 << ((len(cvs) - 1).bit_length() - 1)
        left = cvs[0] if ln == 1 else reduce_sub(cvs[:ln], False)
        right = cvs[ln] if len(cvs) - ln == 1 else reduce_sub(cvs[ln:], False)
        return parent_out(left, right, is_root)

    return reduce_sub([chunk_out(c, i, False) for i, c in enumerate(chunks)], True)


HASH_WIDTHS = {1: 32, 2: 48, 3: 64}


def digest_obj(data: bytes, alg: int = 1) -> list:
    if alg == 1:
        return [1, blake3_xof(data, 32)]
    if alg == 2:
        return [2, hashlib.sha384(data).digest()]
    if alg == 3:
        return [3, hashlib.sha512(data).digest()]
    raise ValueError(f"unknown HashAlg {alg}")


def domain_digest(domain: bytes, payload: bytes, alg: int = 1) -> list:
    return digest_obj(domain + payload, alg)


def dig_tuple(d: Any) -> tuple[int, bytes]:
    if not (isinstance(d, list) and len(d) == 2 and _is_int(d[0]) and d[0] in HASH_WIDTHS and isinstance(d[1], bytes) and len(d[1]) == HASH_WIDTHS[d[0]]):
        raise ValueError(f"malformed Digest: {d!r}")
    return (d[0], d[1])


def _cbor_eq(a: Any, b: Any) -> bool:
    """Strict CBOR-wire equality (distinguishes bool True/False from int 1/0 recursively)."""
    return cbor_encode(a) == cbor_encode(b)


def _req_sig(sig: Any, label: str = "Signature") -> list:
    if not (isinstance(sig, list) and len(sig) == 2 and _is_int(sig[0]) and sig[0] in SIG_SIZES and isinstance(sig[1], bytes) and len(sig[1]) == SIG_SIZES[sig[0]]):
        raise ValueError(f"malformed {label}")
    return sig


# ============================================================================
# 4. OpenSSL FIPS 204 ML-DSA-87 & FIPS 205 SLH-DSA-SHAKE-256s Operations
# ============================================================================

OPENSSL_BIN = shutil.which("openssl") or "/opt/homebrew/bin/openssl"
SPKI_HEADERS = {
    1: bytes.fromhex("30820a32300b060960864801650304031303820a2100"),  # ML-DSA-87
    2: bytes.fromhex("3050300b060960864801650304031e034100"),          # SLH-DSA-SHAKE-256s
}
PK_SIZES = {1: 2592, 2: 64}
SIG_SIZES = {1: 4627, 2: 29792}
ALG_NAMES = {1: "ML-DSA-87", 2: "SLH-DSA-SHAKE-256s"}
SEED_SIZES = {1: 32, 2: 96}


class PqcKeypair:
    def __init__(self, sig_alg: int, label: bytes, key_dir: Path, key_hash_alg: int = 1):
        self.sig_alg = sig_alg
        self.label = label.decode("ascii")
        self.sk_pem = key_dir / f"{self.label}_{sig_alg}.pem"
        pk_der = key_dir / f"{self.label}_{sig_alg}.pub.der"
        seed = blake3_xof(b"wvn-pqc-keygen-v1\x00" + label, SEED_SIZES[sig_alg])
        subprocess.run(
            [OPENSSL_BIN, "genpkey", "-algorithm", ALG_NAMES[sig_alg], "-pkeyopt", f"hexseed:{seed.hex()}", "-out", str(self.sk_pem)],
            check=True, capture_output=True,
        )
        subprocess.run(
            [OPENSSL_BIN, "pkey", "-in", str(self.sk_pem), "-pubout", "-outform", "DER", "-out", str(pk_der)],
            check=True, capture_output=True,
        )
        der = pk_der.read_bytes()
        hdr = SPKI_HEADERS[sig_alg]
        assert der.startswith(hdr) and len(der) == len(hdr) + PK_SIZES[sig_alg]
        self.raw_pk = der[len(hdr) :]
        self.vk = [sig_alg, self.raw_pk]
        self.key_id = domain_digest(b"wvn-pubkey-v1\x00", cbor_encode(self.vk), key_hash_alg)

    def sign(self, domain: bytes, payload_cbor: bytes, work_dir: Path) -> list:
        msg_p = work_dir / "_sign_msg.bin"
        sig_p = work_dir / "_sign_sig.bin"
        msg_p.write_bytes(domain + payload_cbor)
        subprocess.run(
            [OPENSSL_BIN, "pkeyutl", "-sign", "-inkey", str(self.sk_pem), "-rawin",
             "-in", str(msg_p), "-pkeyopt", "deterministic:1", "-out", str(sig_p)],
            check=True, capture_output=True,
        )
        raw = sig_p.read_bytes()
        assert len(raw) == SIG_SIZES[self.sig_alg]
        return [self.sig_alg, raw]


def pqc_verify(vk: list, domain: bytes, payload_cbor: bytes, sig: list, work_dir: Path) -> None:
    if not (isinstance(vk, list) and len(vk) == 2 and _is_int(vk[0]) and vk[0] in PK_SIZES and isinstance(vk[1], bytes) and len(vk[1]) == PK_SIZES[vk[0]]):
        raise ValueError("invalid VerifyingKey")
    if not (isinstance(sig, list) and len(sig) == 2 and _is_int(sig[0]) and sig[0] == vk[0] and isinstance(sig[1], bytes) and len(sig[1]) == SIG_SIZES[vk[0]]):
        raise ValueError("Signature algorithm/size mismatch")
    pub_p = work_dir / "_ver_pub.der"
    msg_p = work_dir / "_ver_msg.bin"
    sig_p = work_dir / "_ver_sig.bin"
    pub_p.write_bytes(SPKI_HEADERS[vk[0]] + vk[1])
    msg_p.write_bytes(domain + payload_cbor)
    sig_p.write_bytes(sig[1])
    res = subprocess.run(
        [OPENSSL_BIN, "pkeyutl", "-verify", "-pubin", "-keyform", "DER", "-inkey", str(pub_p),
         "-rawin", "-in", str(msg_p), "-sigfile", str(sig_p)],
        capture_output=True,
    )
    if res.returncode != 0:
        raise ValueError(f"OpenSSL PQC signature verification failed for domain {domain!r}")


# ============================================================================
# 5. 1 MiB Normalized FastCDC & WVNPACK1 (`0x00`, `0x01`, `0x03`, Kinds 1..16)
# ============================================================================

FASTCDC_MIN = 262_144
FASTCDC_NORMAL = 1_048_576
FASTCDC_MAX = 4_194_304
MASK_S = 0x003F_D90F_0353_0000  # 21 one-bits
MASK_L = 0x0007_D90F_0353_0000  # 18 one-bits
GEAR = [int.from_bytes(blake3_xof(b"wvn-fastcdc-gear-v1\x00" + bytes([b]), 32)[:8], "little") for b in range(256)]
U64_MASK = 0xFFFF_FFFF_FFFF_FFFF


def fastcdc_cut(buf: bytes) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    pos = 0
    n = len(buf)
    while pos < n:
        rem = n - pos
        if rem <= FASTCDC_MIN:
            out.append((pos, n))
            break
        lim = min(rem, FASTCDC_MAX)
        norm = min(rem, FASTCDC_NORMAL)
        fp = 0
        cut = lim
        for i in range(lim):
            fp = (((fp << 1) & U64_MASK) + GEAR[buf[pos + i]]) & U64_MASK
            clen = i + 1
            if clen < FASTCDC_MIN:
                continue
            mask = MASK_S if clen < norm else MASK_L
            if (fp & mask) == 0:
                cut = clen
                break
        out.append((pos, pos + cut))
        pos += cut
    return out


def _verify_rfc8878_header(zbytes: bytes, expected_ulen: int) -> None:
    if len(zbytes) < 6 or zbytes[:4] != b"\x28\xb5\x2f\xfd":
        raise ValueError("invalid RFC 8878 zstd magic")
    fhd = zbytes[4]
    fcs_flag = (fhd >> 6) & 0x03
    single_segment = (fhd >> 5) & 0x01
    reserved = (fhd >> 3) & 0x01
    dict_id_flag = fhd & 0x03
    if reserved != 0:
        raise ValueError("reserved bit set in zstd Frame_Header_Descriptor")
    pos = 5
    if not single_segment:
        win_byte = zbytes[pos]
        pos += 1
        exponent = win_byte >> 3
        mantissa = win_byte & 0x07
        win_base = 1 << (10 + exponent)
        win_size = win_base + (win_base >> 3) * mantissa
        if win_size > 8 * 1024 * 1024:
            raise ValueError(f"zstd Window_Size {win_size} exceeds 8 MiB cap")
    did_len = (0, 1, 2, 4)[dict_id_flag]
    pos += did_len
    if fcs_flag == 0:
        if not single_segment:
            raise ValueError("explicit Frame_Content_Size required in WVNPACK1 zstd frame")
        fcs_len, fcs_bias = 1, 0
    elif fcs_flag == 1:
        fcs_len, fcs_bias = 2, 256
    elif fcs_flag == 2:
        fcs_len, fcs_bias = 4, 0
    else:
        raise ValueError("64-bit FCS_Field_Size_Flag=3 exceeds WVNPACK1 frame caps")
    if pos + fcs_len + 3 > len(zbytes):
        raise ValueError("truncated zstd frame header or missing block header")
    fcs_val = int.from_bytes(zbytes[pos : pos + fcs_len], "little") + fcs_bias
    if fcs_val != expected_ulen:
        raise ValueError(f"zstd Frame_Content_Size {fcs_val} != uncompressed_len {expected_ulen}")
    if single_segment and fcs_val > 8 * 1024 * 1024:
        raise ValueError(f"zstd single-segment Window_Size {fcs_val} exceeds 8 MiB cap")


def _decompress_single_zstd(zbytes: bytes, expected_ulen: int, raw_dict: bytes | None) -> bytes:
    if _stdlib_zstd is None:
        raise ValueError("Python stdlib compression.zstd required to decode compressed WVNPACK1 frame")
    _verify_rfc8878_header(zbytes, expected_ulen)
    zd = _stdlib_zstd.ZstdDict(raw_dict, is_raw=True) if raw_dict is not None else None
    dec = _stdlib_zstd.ZstdDecompressor(zstd_dict=zd)
    out = dec.decompress(zbytes, max_length=expected_ulen + 1)
    if not dec.eof or dec.unused_data or len(out) != expected_ulen:
        raise ValueError("non-single-frame or trailing bytes in WVNPACK1 zstd payload")
    return out


def parse_raw_widx_directory(widx: bytes, pack_kind: int, hash_alg: int, expected_cnt: int | None = None) -> set[tuple[bytes, int]]:
    """Validate raw `.widx` binary directory (`PS-WIRE-PACK-02` & `RetiredWidx` `kind = 16`)."""
    if pack_kind not in (1, 2) or hash_alg not in HASH_WIDTHS or len(widx) < 1024:
        raise ValueError("invalid .widx header/alg")
    id_w = HASH_WIDTHS[hash_alg]
    fanout = struct.unpack("<256I", widx[:1024])
    if any(fanout[i] > fanout[i + 1] for i in range(255)):
        raise ValueError("non-monotonic .widx fanout")
    cnt = fanout[255]
    if not (1 <= cnt <= 262_144) or (expected_cnt is not None and cnt != expected_cnt):
        raise ValueError("invalid .widx entry_count")
    if len(widx) != 1024 + (id_w + 17) * cnt:
        raise ValueError("invalid .widx byte length")
    mids = [widx[1024 + i * id_w : 1024 + (i + 1) * id_w] for i in range(cnt)]
    for i in range(cnt):
        if i > 0 and mids[i] <= mids[i - 1]:
            raise ValueError("unsorted .widx member_ids")
        b0 = mids[i][0]
        lo = 0 if b0 == 0 else fanout[b0 - 1]
        if not (lo <= i < fanout[b0]):
            raise ValueError(".widx fanout bucket disagrees with member_id first byte")
    allowed = TREE_PACK_KINDS if pack_kind == 1 else DATA_PACK_KINDS
    rec_base = 1024 + cnt * id_w
    mset: set[tuple[bytes, int]] = set()
    cursor = 0
    for i in range(cnt):
        off, clen, ulen, kind = struct.unpack("<QIIB", widx[rec_base + 17 * i : rec_base + 17 * (i + 1)])
        if off != cursor or kind not in allowed or clen < 3 or (kind == 4 and ulen < 1) or ulen > KIND_MAX_UNCOMPRESSED[kind]:
            raise ValueError("invalid record in .widx directory")
        cursor += clen
        mset.add((mids[i], kind))
    if cursor > 134_217_728:
        raise ValueError(".widx total compressed payload > 128 MiB")
    return mset


def widx_payload_offset_and_len(widx: bytes, hash_alg: int) -> tuple[int, int]:
    cnt = struct.unpack("<I", widx[1020:1024])[0]
    id_w = HASH_WIDTHS[hash_alg]
    last_off, last_clen, _, _ = struct.unpack("<QIIB", widx[1024 + cnt * id_w + 17 * (cnt - 1) : 1024 + cnt * id_w + 17 * cnt])
    return last_off + last_clen, len(widx)


def build_pack(
    repo_id: str,
    pack_kind: int,
    ulid: str,
    members: list[tuple[list, int, bytes] | tuple[list, int, bytes, int, list | None]],
    hash_alg: int = 1,
    external_dicts: dict[bytes, bytes] | None = None,
) -> tuple[bytes, bytes, list]:
    ep, seq = decode_fixed_ulid(ulid)
    if not (1 <= ep < M_SQL_MAX) or seq < 1:
        raise ValueError(f"pack incarnation_ulid must encode (1 <= writer_epoch < M_SQL_MAX, seq >= 1), got {(ep, seq)}")
    allowed = TREE_PACK_KINDS if pack_kind == 1 else DATA_PACK_KINDS
    id_w = HASH_WIDTHS[hash_alg]
    norm_members: list[tuple[list, int, bytes, int, list | None]] = []
    for item in members:
        if len(item) == 3:
            d, kind, raw = item
            norm_members.append((d, kind, raw, 0x00, None))
        else:
            norm_members.append(item)
    sorted_m = sorted(norm_members, key=lambda x: x[0][1])
    local_dicts: dict[bytes, bytes] = dict(external_dicts or {})
    for d, kind, raw, flags, _ in sorted_m:
        if kind == 5:
            assert flags == 0x00 and len(raw) <= 65_536
            local_dicts[d[1]] = raw
    for i in range(len(sorted_m)):
        alg, mid = dig_tuple(sorted_m[i][0])
        assert alg == hash_alg and len(mid) == id_w and sorted_m[i][1] in allowed
        if i > 0:
            assert sorted_m[i][0][1] > sorted_m[i - 1][0][1], "duplicate member_id in pack"
    payload = bytearray()
    recs = []
    for d, kind, raw, req_flags, dict_dig in sorted_m:
        assert len(raw) <= KIND_MAX_UNCOMPRESSED[kind]
        off = len(payload)
        flags = req_flags
        if flags == 0x01 and len(raw) > 64 and _stdlib_zstd is not None:
            zbytes = _stdlib_zstd.compress(
                raw,
                options={
                    _stdlib_zstd.CompressionParameter.content_size_flag: 1,
                    _stdlib_zstd.CompressionParameter.checksum_flag: 0,
                },
            )
            if len(zbytes) < len(raw):
                frame = bytes([1, 0x01, kind]) + zbytes
            else:
                frame = bytes([1, 0x00, kind]) + raw
        elif flags == 0x03 and len(raw) > 64 and _stdlib_zstd is not None and dict_dig is not None:
            zd = _stdlib_zstd.ZstdDict(local_dicts[dict_dig[1]], is_raw=True)
            zbytes = _stdlib_zstd.compress(
                raw,
                zstd_dict=zd,
                options={
                    _stdlib_zstd.CompressionParameter.content_size_flag: 1,
                    _stdlib_zstd.CompressionParameter.checksum_flag: 0,
                },
            )
            if id_w + len(zbytes) < len(raw):
                frame = bytes([1, 0x03, kind]) + dict_dig[1] + zbytes
            else:
                frame = bytes([1, 0x00, kind]) + raw
        else:
            assert flags == 0x00
            frame = bytes([1, 0x00, kind]) + raw
        payload.extend(frame)
        recs.append((d[1], off, len(frame), len(raw), kind))
    idx_off = len(payload)
    fanout = []
    c = 0
    for b in range(256):
        while c < len(recs) and recs[c][0][0] <= b:
            c += 1
        fanout.append(c)
    widx_bytes = bytearray(struct.pack("<256I", *fanout))
    for mid, _, _, _, _ in recs:
        widx_bytes.extend(mid)
    for _, off, clen, ulen, kind in recs:
        widx_bytes.extend(struct.pack("<QIIB", off, clen, ulen, kind))
    raw_widx = bytes(widx_bytes)
    widx_dig = domain_digest(b"wvn-widx-v1\x00", raw_widx, hash_alg)
    pre = bytes(payload) + raw_widx
    p_b3 = blake3_xof(pre, 32)
    footer = b"WVNPACK1" + struct.pack("<BBBB", pack_kind, 1, hash_alg, 0) + struct.pack("<IQQ", len(recs), idx_off, len(raw_widx)) + p_b3
    assert len(footer) == 64
    full = pre + footer
    subdir = "trees" if pack_kind == 1 else "data"
    ext = ".wtpack" if pack_kind == 1 else ".wdpack"
    pkey = f"packs/{repo_id}/{subdir}/{p_b3.hex()}-{ulid}{ext}"
    # 10-field CatalogedPackMeta binding BOTH pack_digest AND widx_digest at upload!
    meta = [pkey, repo_id, [1, p_b3], widx_dig, pack_kind, hash_alg, len(full), len(recs), idx_off, len(raw_widx)]
    return full, footer, meta


def parse_pack_filename(pkey: str, repo_id: str, pack_kind: int, p_b3: bytes) -> tuple[str, int, int]:
    subdir = "trees" if pack_kind == 1 else "data"
    ext = ".wtpack" if pack_kind == 1 else ".wdpack"
    prefix = f"packs/{repo_id}/{subdir}/{p_b3.hex()}-"
    if not (pkey.startswith(prefix) and pkey.endswith(ext)):
        raise ValueError(f"canonical physical pack key mismatch: {pkey!r}")
    ulid = pkey[len(prefix) : -len(ext)]
    ep, seq = decode_fixed_ulid(ulid)
    if not (1 <= ep < M_SQL_MAX) or seq < 1:
        raise ValueError(f"pack incarnation_ulid must encode (1 <= writer_epoch < M_SQL_MAX, seq >= 1), got {(ep, seq)}")
    return ulid, ep, seq


def extract_retired_pack_ref(raw: bytes, meta: list) -> tuple[list, bytes]:
    """Return `(RetiredPackRef, raw_widx_bytes)` for indexing as `TreePack` `kind = 16` (`RetiredWidx`)."""
    pkey, repo_id, _, widx_dig, pkind, palg, _, _, idx_off, idx_len = meta
    parse_and_verify_pack(raw, meta, enforce_key_format=True)
    raw_widx = raw[idx_off : idx_off + idx_len]
    assert domain_digest(b"wvn-widx-v1\x00", raw_widx, palg) == widx_dig
    return [repo_id, pkey, pkind, palg, widx_dig], raw_widx


def validate_retired_pack_ref(ref: list) -> tuple[str, str, int, int, list]:
    if not (isinstance(ref, list) and len(ref) == 5):
        raise ValueError("malformed RetiredPackRef")
    repo_id, pkey, pkind, palg, widx_dig = ref
    validate_segment_id(repo_id, "RetiredPackRef.repo_id")
    if type(pkey) is not str or not (1 <= len(pkey.encode("utf-8")) <= 512):
        raise ValueError("malformed RetiredPackRef.physical_key")
    w_alg, _ = dig_tuple(widx_dig)
    if not (_is_int(pkind) and pkind in (1, 2) and _is_int(palg) and palg in HASH_WIDTHS and w_alg == palg):
        raise ValueError("RetiredPackRef kind/alg mismatch")
    return repo_id, pkey, pkind, palg, widx_dig


def parse_and_verify_pack(
    raw: bytes,
    meta: list,
    known_dicts: dict[bytes, bytes] | None = None,
    *,
    enforce_key_format: bool = True,
) -> dict[tuple[bytes, int], bytes]:
    if len(meta) != 10:
        raise ValueError("CatalogedPackMeta must have 10 fields (including widx_digest)")
    pkey, repo_id, pdig, widx_dig, pkind, palg, sz, cnt, idx_off, idx_len = meta
    if len(raw) < 64 or len(raw) != sz or not (1 <= cnt <= 262_144):
        raise ValueError(f"pack size/count mismatch for {pkey}")
    footer = raw[-64:]
    if footer[:8] != b"WVNPACK1":
        raise ValueError("bad WVNPACK1 magic")
    fk, fv, falg, fres, fcnt, foff, flen = struct.unpack("<BBBBIQQ", footer[8:32])
    if (fk, fv, falg, fres, fcnt, foff, flen) != (pkind, 1, palg, 0, cnt, idx_off, idx_len):
        raise ValueError("pack footer metadata mismatch")
    if foff > 134_217_728 or foff > len(raw) - 64 or (len(raw) - 64 - foff) != flen:
        raise ValueError("pack index bounds mismatch")
    p_b3 = blake3_xof(raw[:-64], 32)
    if p_b3 != footer[32:] or pdig != [1, p_b3]:
        raise ValueError("pack BLAKE3-256 footer / pack_digest mismatch")
    if enforce_key_format:
        parse_pack_filename(pkey, repo_id, pkind, p_b3)
    widx = raw[foff : foff + flen]
    if domain_digest(b"wvn-widx-v1\x00", widx, palg) != widx_dig:
        raise ValueError("CatalogedPackMeta.widx_digest disagrees with physical pack .widx directory")
    parse_raw_widx_directory(widx, pkind, palg, cnt)
    id_w = HASH_WIDTHS[palg]
    mids = [widx[1024 + i * id_w : 1024 + (i + 1) * id_w] for i in range(cnt)]
    rec_base = 1024 + cnt * id_w

    cursor = 0
    entries_meta: list[tuple[int, int, int, int]] = []
    dicts_avail: dict[bytes, bytes] = dict(known_dicts or {})
    for i in range(cnt):
        off, clen, ulen, kind = struct.unpack("<QIIB", widx[rec_base + 17 * i : rec_base + 17 * (i + 1)])
        cursor += clen
        entries_meta.append((off, clen, ulen, kind))
        if kind == 5:
            fhdr = raw[off : off + 3]
            if fhdr[0] != 1 or fhdr[1] != 0x00 or fhdr[2] != 5:
                raise ValueError("RawDict0 (kind = 5) MUST use raw flags = 0x00")
            dbody = raw[off + 3 : off + clen]
            if len(dbody) != ulen or digest_obj(dbody, palg)[1] != mids[i]:
                raise ValueError("RawDict0 length/digest mismatch")
            dicts_avail[mids[i]] = dbody
    if cursor != foff:
        raise ValueError("inter-frame gap before .widx")

    DOMAIN_BY_KIND = {
        1: b"wvn-tree-v1\x00",
        2: b"wvn-chunk-manifest-v1\x00",
        6: b"wvn-rev-v1\x00",
        7: b"wvn-intent-v1\x00",
        10: b"wvn-scope-v1\x00",
        11: b"wvn-check-spec-v1\x00",
        12: b"wvn-env-fp-v1\x00",
        13: b"wvn-policy-v1\x00",
        14: b"wvn-scope-page-v1\x00",
        15: b"wvn-fc-page-v1\x00",
    }
    out: dict[tuple[bytes, int], bytes] = {}
    for i, (off, clen, ulen, kind) in enumerate(entries_meta):
        fhdr = raw[off : off + 3]
        ver, flags, fkind = fhdr[0], fhdr[1], fhdr[2]
        if ver != 1 or fkind != kind or flags not in (0x00, 0x01, 0x03):
            raise ValueError("invalid WVNPACK1 frame header")
        if flags == 0x00:
            body = raw[off + 3 : off + clen]
            if len(body) != ulen:
                raise ValueError("raw frame uncompressed_len mismatch")
        elif flags == 0x01:
            if kind == 5 or ulen <= 64:
                raise ValueError("flags=0x01 forbidden on RawDict0 or <= 64-B payload")
            zpayload = raw[off + 3 : off + clen]
            if len(zpayload) >= ulen:
                raise ValueError("flags=0x01 failed strict payload shrinkage rule")
            body = _decompress_single_zstd(zpayload, ulen, None)
        else:
            if kind == 5 or ulen <= 64 or clen <= 3 + id_w:
                raise ValueError("flags=0x03 invalid header/size")
            if (clen - 3) >= ulen:
                raise ValueError("flags=0x03 failed strict payload shrinkage rule (id_width + zstd_len < ulen)")
            dict_id = raw[off + 3 : off + 3 + id_w]
            if dict_id not in dicts_avail:
                raise ValueError("flags=0x03 references missing RawDict0 dictionary")
            zpayload = raw[off + 3 + id_w : off + clen]
            body = _decompress_single_zstd(zpayload, ulen, dicts_avail[dict_id])

        if kind in (3, 4, 5):
            want = digest_obj(body, palg)[1]
        elif kind in DOMAIN_BY_KIND:
            dec_obj = cbor_decode(body)
            if kind == 6 and enforce_key_format and dec_obj[1] != repo_id:
                raise ValueError("TreePack RevisionHeader (kind=6) discloses foreign repo_id")
            want = domain_digest(DOMAIN_BY_KIND[kind], body, palg)[1]
        elif kind == 8:
            outer = cbor_decode(body)
            spay_chk = cbor_decode(outer[0])
            if enforce_key_format and (
                spay_chk[1][0] != repo_id
                or (spay_chk[2][7] is not None and spay_chk[2][7][0] != repo_id)
            ):
                raise ValueError("TreePack SignedJobSettlement (kind=8) discloses foreign repo_id")
            want = domain_digest(b"wvn-settlement-v1\x00", outer[0], palg)[1]
        elif kind == 9:
            outer = cbor_decode(body)
            rpay_chk = cbor_decode(outer[0])
            if enforce_key_format and rpay_chk[1] != repo_id:
                raise ValueError("TreePack SignedReceipt (kind=9) discloses foreign repo_id")
            want = domain_digest(b"wvn-receipt-v1\x00", outer[0], palg)[1]
        elif kind == 16:
            # RetiredWidx: raw binary .widx bytes validated structurally (either TreePack or DataPack kind)
            if len(body) < 1024:
                raise ValueError("RetiredWidx too short")
            # Validate under whichever pack_kind its member kinds belong to
            ok_16 = False
            for try_pk in (1, 2):
                try:
                    parse_raw_widx_directory(body, try_pk, palg)
                    ok_16 = True
                    break
                except ValueError:
                    pass
            if not ok_16:
                raise ValueError("RetiredWidx payload is not a valid .widx directory")
            want = domain_digest(b"wvn-widx-v1\x00", body, palg)[1]
        else:  # pragma: no cover
            raise ValueError(f"unknown kind {kind}")
        if want != mids[i]:
            raise ValueError(f".widx member digest mismatch for kind {kind}")
        out[(mids[i], kind)] = body
    return out


# ============================================================================
# 6. Exact Glob, 3-Way Line Merge, LoggedRequestPreimage & Merkle Frame Helpers
# ============================================================================

def seg_glob_match(rule: str, path: str) -> bool:
    """Exact PS-WIRE-CHK-02 ordered segment glob: '*' within 1 segment, '**' 0..N segments, else literal."""
    def match_one(pat: str, seg: str) -> bool:
        parts = pat.split("*")
        if len(parts) == 1:
            return pat == seg
        if not seg.startswith(parts[0]) or not seg.endswith(parts[-1]) or len(seg) < len(parts[0]) + len(parts[-1]):
            return False
        pos = len(parts[0])
        end = len(seg) - len(parts[-1])
        for mid in parts[1:-1]:
            j = seg.find(mid, pos, end)
            if j < 0:
                return False
            pos = j + len(mid)
        return True

    r_segs = rule.split("/")
    p_segs = path.split("/")

    def go(ri: int, pi: int) -> bool:
        if ri == len(r_segs):
            return pi == len(p_segs)
        if r_segs[ri] == "**":
            return any(go(ri + 1, k) for k in range(pi, len(p_segs) + 1))
        return pi < len(p_segs) and match_one(r_segs[ri], p_segs[pi]) and go(ri + 1, pi + 1)

    return go(0, 0)


def _split_lines_keep_nl(raw: bytes) -> list[bytes]:
    if not raw:
        return []
    parts = raw.split(b"\n")
    out = [p + b"\n" for p in parts[:-1]]
    if parts[-1]:
        out.append(parts[-1])
    return out


def _myers_matching_pairs_budgeted(
    a: list[bytes],
    b: list[bytes],
    budget: int | None = None,
) -> tuple[list[tuple[int, int]], int | None] | None:
    """Exact MatchingBlock.myers / MyersBudget.limited forward Myers search (`choose`: tied x takes k-1).
    When `budget` is an `int`, charges 1 unit per frontier point and 1 unit per matched snake line across
    every complete wave level `0..d`, returning `None` if `budget` is exhausted before completion."""
    n, m = len(a), len(b)
    if n == 0 or m == 0:
        return [], budget
    fuel = budget
    prev: list[tuple[int, int, Any]] = []
    for _d in range(n + m + 1):
        ds: list[tuple[int, int, Any]] = []
        if not prev:
            starts: list[tuple[int, int, Any]] = [(0, 0, None)]
        else:
            c0 = prev[0]
            starts = [(c0[0], c0[1] + 1, c0[2])]
            for idx_p in range(len(prev) - 1):
                cl, cr = prev[idx_p], prev[idx_p + 1]
                if cl[0] < cr[0]:
                    starts.append((cr[0], cr[1] + 1, cr[2]))
                else:
                    starts.append((cl[0] + 1, cl[1], cl[2]))
            clast = prev[-1]
            starts.append((clast[0] + 1, clast[1], clast[2]))
        for sx, sy, slink in starts:
            if fuel is not None:
                if fuel <= 0:
                    return None
                fuel -= 1
            cx, cy = sx, sy
            rem = n - cx if cx < n else 0
            while rem > 0 and cx < n and cy < m and a[cx] == b[cy]:
                cx += 1
                cy += 1
                rem -= 1
                if fuel is not None:
                    if fuel <= 0:
                        return None
                    fuel -= 1
            link_out = (sx, sy, cx - sx, slink) if cx > sx else slink
            ds.append((cx, cy, link_out))
        for fx, fy, flink in ds:
            if fx >= n and fy >= m:
                chunks_rev: list[list[tuple[int, int]]] = []
                cur = flink
                while cur is not None:
                    bx, by, blen, cur = cur
                    chunks_rev.append([(bx + t, by + t) for t in range(blen)])
                pairs: list[tuple[int, int]] = []
                for ch in reversed(chunks_rev):
                    pairs.extend(ch)
                return pairs, fuel
        prev = ds
    return None


def _unique_line_anchors(ma: list[bytes], mb: list[bytes]) -> list[tuple[int, int]]:
    ca = Counter(ma)
    cb = Counter(mb)
    pos_b = {line: j for j, line in enumerate(mb) if cb[line] == 1 and ca[line] == 1}
    anchors_ab = [(i, pos_b[line]) for i, line in enumerate(ma) if line in pos_b]
    if not anchors_ab:
        return []
    tails: list[int] = []
    # Index-linked nodes avoid deep object chains when unwinding large files.
    nodes: list[tuple[int, int, int]] = []
    tail_idx: list[int] = []
    for ia_u, jb in anchors_ab:
        pos = bisect.bisect_left(tails, jb)
        prior = -1 if pos == 0 else tail_idx[pos - 1]
        node_id = len(nodes)
        nodes.append((ia_u, jb, prior))
        if pos == len(tails):
            tails.append(jb)
            tail_idx.append(node_id)
        else:
            tails[pos] = jb
            tail_idx[pos] = node_id
    lcs: list[tuple[int, int]] = []
    cur = tail_idx[-1]
    while cur >= 0:
        ia_u, jb, cur = nodes[cur]
        lcs.append((ia_u, jb))
    lcs.reverse()
    return lcs


def _patience_myers_matching_both_budgets(
    a: list[bytes],
    b: list[bytes],
    budget: int | None = MAX_MYERS_WORK_UNITS,
    patience_budget: int | None = MAX_PATIENCE_WORK_UNITS,
    a0: int = 0,
    b0: int = 0,
) -> tuple[list[tuple[int, int]], int | None, int | None] | None:
    """Iterative PatienceAlignment.matching / MyersBudget.matching (`> 128` unique-line LIS + metered Myers).
    Uses an explicit heap stack so deeply nested partitions never hit Python's recursion limit, and
    charges `len(ma) + len(mb)` against `patience_budget` before each `> 128` anchor scan."""
    out: list[tuple[int, int]] = []
    # Stack frames: (0, a_lo, a_hi, b_lo, b_hi) for partition; (1, a_start, b_start, length) for matched run.
    work: list[tuple[int, int, int, int, int]] = [(0, 0, len(a), 0, len(b))]
    fuel_m = budget
    fuel_p = patience_budget
    while work:
        step = work.pop()
        if step[0] == 1:
            _, sa, sb, slen, _ = step
            for k in range(slen):
                out.append((a0 + sa + k, b0 + sb + k))
            continue
        _, a_lo, a_hi, b_lo, b_hi = step
        while a_lo < a_hi and b_lo < b_hi and a[a_lo] == b[b_lo]:
            out.append((a0 + a_lo, b0 + b_lo))
            a_lo += 1
            b_lo += 1
        suffix = 0
        while a_lo < a_hi and b_lo < b_hi and a[a_hi - 1] == b[b_hi - 1]:
            a_hi -= 1
            b_hi -= 1
            suffix += 1
        if suffix:
            work.append((1, a_hi, b_hi, suffix, 0))
        if a_lo == a_hi or b_lo == b_hi:
            continue
        ma = a[a_lo:a_hi]
        mb = b[b_lo:b_hi]
        span = len(ma) + len(mb)
        if span > 128:
            if fuel_p is not None:
                if fuel_p < span:
                    return None
                fuel_p -= span
            anchors = _unique_line_anchors(ma, mb)
        else:
            anchors = []
        if not anchors:
            res_m = _myers_matching_pairs_budgeted(ma, mb, fuel_m)
            if res_m is None:
                return None
            mp, fuel_m = res_m
            for x, y in mp:
                out.append((a0 + a_lo + x, b0 + b_lo + y))
            continue
        # Push right-to-left so the leftmost sub-partition pops (and consumes both budgets) first.
        cur_a_hi = a_hi
        cur_b_hi = b_hi
        for ia, jb in reversed(anchors):
            ax = a_lo + ia
            by = b_lo + jb
            work.append((0, ax + 1, cur_a_hi, by + 1, cur_b_hi))
            work.append((1, ax, by, 1, 0))
            cur_a_hi = ax
            cur_b_hi = by
        work.append((0, a_lo, cur_a_hi, b_lo, cur_b_hi))
    return out, fuel_m, fuel_p


def patience_myers_matching_budgeted(
    a: list[bytes],
    b: list[bytes],
    budget: int | None = MAX_MYERS_WORK_UNITS,
    a0: int = 0,
    b0: int = 0,
    *,
    patience_budget: int | None = MAX_PATIENCE_WORK_UNITS,
) -> tuple[list[tuple[int, int]], int | None] | None:
    """Exact PatienceAlignment.matching / MyersBudget.matching (`> 128` unique-line LIS + metered Myers)."""
    res = _patience_myers_matching_both_budgets(a, b, budget=budget, patience_budget=patience_budget, a0=a0, b0=b0)
    if res is None:
        return None
    return res[0], res[1]


def _patience_myers_matching_pairs(
    a: list[bytes],
    b: list[bytes],
    a0: int = 0,
    b0: int = 0,
    budget: int | None = None,
) -> list[tuple[int, int]] | None:
    res = patience_myers_matching_budgeted(a, b, budget=budget, a0=a0, b0=b0, patience_budget=None if budget is None else MAX_PATIENCE_WORK_UNITS)
    return None if res is None else res[0]


def _canonical_edits_both_budgets(
    base: list[bytes],
    side: list[bytes],
    budget: int | None = None,
    patience_budget: int | None = None,
) -> tuple[list[tuple[int, int, int, int]], int | None, int | None] | None:
    """Extract edit hunks (b1, b2, s1, s2) and shift ambiguous pure-insert/pure-delete/lockstep runs downward."""
    m_res = _patience_myers_matching_both_budgets(base, side, budget=budget, patience_budget=patience_budget)
    if m_res is None:
        return None
    matches, fuel_left, pfuel_left = m_res
    raw_hunks: list[list[int]] = []
    pb, ps = 0, 0
    for bi, si in matches:
        if bi > pb or si > ps:
            raw_hunks.append([pb, bi, ps, si])
        pb, ps = bi + 1, si + 1
    if len(base) > pb or len(side) > ps:
        raw_hunks.append([pb, len(base), ps, len(side)])
    nb, ns = len(base), len(side)
    out: list[list[int]] = []
    idx = 0
    while idx < len(raw_hunks):
        b1, b2, s1, s2 = raw_hunks[idx]
        idx += 1
        while True:
            if idx < len(raw_hunks) and b2 == raw_hunks[idx][0] and s2 == raw_hunks[idx][2]:
                b2 = raw_hunks[idx][1]
                s2 = raw_hunks[idx][3]
                idx += 1
                continue
            can_shift = (
                (b1 == b2 and s1 < s2 and b2 < nb and s2 < ns and side[s1] == side[s2])
                or (s1 == s2 and b1 < b2 and b2 < nb and s2 < ns and base[b1] == base[b2])
                or (b1 < b2 and s1 < s2 and b2 < nb and s2 < ns and base[b1] == base[b2] and side[s1] == side[s2])
            )
            if can_shift:
                b1 += 1
                b2 += 1
                s1 += 1
                s2 += 1
            else:
                break
        out.append([b1, b2, s1, s2])
    return [(h[0], h[1], h[2], h[3]) for h in out], fuel_left, pfuel_left


def _canonical_edits_budgeted(
    base: list[bytes],
    side: list[bytes],
    budget: int | None = None,
) -> tuple[list[tuple[int, int, int, int]], int | None] | None:
    res = _canonical_edits_both_budgets(base, side, budget=budget, patience_budget=None if budget is None else MAX_PATIENCE_WORK_UNITS)
    return None if res is None else (res[0], res[1])


def _canonical_edits(base: list[bytes], side: list[bytes], budget: int | None = None) -> list[tuple[int, int, int, int]] | None:
    res = _canonical_edits_budgeted(base, side, budget=budget)
    return None if res is None else res[0]


def diff3_merge_budgeted(
    base_raw: bytes,
    left_raw: bytes,
    right_raw: bytes,
    budget: int | None = MAX_MYERS_WORK_UNITS,
    *,
    patience_budget: int | None = MAX_PATIENCE_WORK_UNITS,
) -> tuple[bytes, int | None] | None:
    """Metered MyersBudget.merge (`CleanAutoRestack3Way`, PS-MUT-LAND-01): shares both Myers and Patience budgets across both sides."""
    if left_raw == right_raw:
        return left_raw, budget
    if left_raw == base_raw:
        return right_raw, budget
    if right_raw == base_raw:
        return left_raw, budget
    if len(base_raw) > 262_144 or len(left_raw) > 262_144 or len(right_raw) > 262_144:
        return None
    if b"\x00" in base_raw or b"\x00" in left_raw or b"\x00" in right_raw:
        return None
    b = _split_lines_keep_nl(base_raw)
    l = _split_lines_keep_nl(left_raw)
    r = _split_lines_keep_nl(right_raw)
    res_l = _canonical_edits_both_budgets(b, l, budget=budget, patience_budget=patience_budget)
    if res_l is None:
        return None
    ce_l, fuel_mid, pfuel_mid = res_l
    res_r = _canonical_edits_both_budgets(b, r, budget=fuel_mid, patience_budget=pfuel_mid)
    if res_r is None:
        return None
    ce_r, fuel_end, _pfuel_end = res_r
    el = [(b1, b2, l[s1:s2]) for b1, b2, s1, s2 in ce_l]
    er = [(b1, b2, r[s1:s2]) for b1, b2, s1, s2 in ce_r]
    il, ir = 0, 0
    out: list[bytes] = []
    cur_b = 0
    while il < len(el) or ir < len(er):
        if ir == len(er) or (il < len(el) and el[il][0] < er[ir][0] and el[il][1] < er[ir][0]):
            b1, b2, repl = el[il]
            out.extend(b[cur_b:b1])
            out.extend(repl)
            cur_b = b2
            il += 1
            continue
        if il == len(el) or (ir < len(er) and er[ir][0] < el[il][0] and er[ir][1] < el[il][0]):
            b1, b2, repl = er[ir]
            out.extend(b[cur_b:b1])
            out.extend(repl)
            cur_b = b2
            ir += 1
            continue
        c_start = min(el[il][0], er[ir][0])
        c_end = max(el[il][1], er[ir][1])
        il0, ir0 = il, ir
        changed = True
        while changed:
            changed = False
            while il < len(el) and el[il][0] <= c_end:
                if el[il][1] > c_end:
                    c_end = el[il][1]
                    changed = True
                il += 1
            while ir < len(er) and er[ir][0] <= c_end:
                if er[ir][1] > c_end:
                    c_end = er[ir][1]
                    changed = True
                ir += 1
        l_slice: list[bytes] = []
        p_b = c_start
        for k in range(il0, il):
            b1, b2, repl = el[k]
            l_slice.extend(b[p_b:b1])
            l_slice.extend(repl)
            p_b = b2
        l_slice.extend(b[p_b:c_end])
        r_slice: list[bytes] = []
        p_b = c_start
        for k in range(ir0, ir):
            b1, b2, repl = er[k]
            r_slice.extend(b[p_b:b1])
            r_slice.extend(repl)
            p_b = b2
        r_slice.extend(b[p_b:c_end])
        if l_slice != r_slice:
            return None
        out.extend(b[cur_b:c_start])
        out.extend(l_slice)
        cur_b = c_end
    out.extend(b[cur_b:])
    return b"".join(out), fuel_end


def diff3_merge_nonoverlapping(
    base_raw: bytes,
    left_raw: bytes,
    right_raw: bytes,
    budget: int | None = MAX_MYERS_WORK_UNITS,
) -> bytes | None:
    """Normative Patience+MyersBudget+POSIX-diff3 3-way line merge (`CleanAutoRestack3Way`, PS-MUT-LAND-01)."""
    res = diff3_merge_budgeted(base_raw, left_raw, right_raw, budget=budget)
    return None if res is None else res[0]


def extract_markdown_code_fences(md_bytes: bytes) -> list[bytes]:
    """Extract all fenced code blocks (exact >= 3 backtick/tilde opening length) and include_str!/include_bytes! lines."""
    text = md_bytes.decode("utf-8", errors="surrogateescape")
    blocks: list[bytes] = []
    fence_ch: str | None = None
    fence_len = 0
    cur: list[str] = []
    for line in text.splitlines(keepends=True):
        stripped = line.lstrip(" \t")
        if fence_ch is None:
            if stripped.startswith("```") or stripped.startswith("~~~"):
                ch = stripped[0]
                k = 0
                while k < len(stripped) and stripped[k] == ch:
                    k += 1
                fence_ch = ch
                fence_len = k
                cur = [line]
            elif "include_str!" in line or "include_bytes!" in line:
                blocks.append(line.encode("utf-8", errors="surrogateescape"))
        else:
            cur.append(line)
            body_s = stripped.rstrip("\r\n \t")
            if len(body_s) >= fence_len and all(c == fence_ch for c in body_s):
                blocks.append("".join(cur).encode("utf-8", errors="surrogateescape"))
                fence_ch = None
                fence_len = 0
                cur = []
    if cur:
        blocks.append("".join(cur).encode("utf-8", errors="surrogateescape"))
    return blocks


def logged_request_preimage(scope_repo: str | None, tag: int, body: list) -> list:
    """Canonical cold-recomputable request tuple (`PS-WIRE-TOK-01`)."""
    if tag == 10:
        chg, rev_id, tree_id, intent_id, exp_heads, new_heads, new_st, _, _, _, idem_k, _, _ = body
        return [1, scope_repo, chg, rev_id, tree_id, intent_id, exp_heads, new_heads, new_st, idem_k]
    if tag == 11:
        chg, act, _, _, idem_k, _, _ = body
        return [1, scope_repo, chg, act, idem_k]
    if tag == 12:
        sapp, idem_k, _ = body
        return [1, scope_repo, sapp, idem_k]
    if tag == 15:
        chk, cspec, plat, assur, trev, ttree, sr, wr, ns, neg_tree, sub_str, _, _, _, idem_k, _, _ = body
        return [1, scope_repo, chk, cspec, plat, assur, trev, ttree, sr, wr, ns, neg_tree, sub_str, idem_k]
    if tag == 16:
        op, _, _, idem_k, _, _ = body
        if op[0] == 0:
            # Enqueue client request omits server-assigned qadm_id (op[1][0])
            req_op = [0, list(op[1][1:])]
        else:
            req_op = op
        return [1, scope_repo, req_op, idem_k]
    if tag == 17:
        lg_id, win, _, _, idem_k, _, _ = body
        (
            w_repo, branch, exp_tip, b_pol, c_pol, items,
            ev_rids, cons_rids, co_cons, _, pol_ovr, retract_rec,
        ) = win
        return [1, w_repo, lg_id, branch, exp_tip, b_pol, c_pol, items, ev_rids, cons_rids, co_cons, pol_ovr, retract_rec, idem_k]
    if tag == 18 and body[0] == 0:
        bundle, _, _, _, idem_k, _, _ = body[1]
        return [1, scope_repo, bundle, idem_k]
    if tag == 19 and body[0] == 0:
        sname, _, _, _, idem_k, _, _ = body[1]
        return [1, scope_repo, 0, sname, idem_k]
    if tag == 19 and body[0] == 1:
        ikey, edig, rel_id, ext_op, _, _, idem_k, _, _ = body[1]
        return [1, scope_repo, 1, ikey, edig, rel_id, ext_op, idem_k]
    raise ValueError(f"no LoggedRequestPreimage for tag {tag}")


def pack_scope_manifest_pages(
    sorted_entries: list[tuple[str, list]],
    sorted_dirs: list[tuple[str | None, list[str]]],
    alg: int = 1,
) -> tuple[bytes, list, list[tuple[list, bytes]]]:
    """Greedy canonical byte-and-count slicing (<= 65,536 items AND <= 24 MiB CBOR per page)."""
    pages: list[tuple[list, bytes]] = []
    ei, di = 0, 0
    ne, nd = len(sorted_entries), len(sorted_dirs)
    while ei < ne or di < nd or not pages:
        p_idx = len(pages)
        if p_idx >= 64:
            raise ValueError("ERR_SCOPE_PAGE_OVERFLOW: ScopeManifest exceeds 64 pages")
        cur_e: list[tuple[str, list]] = []
        cur_d: list[list] = []
        while ei < ne and len(cur_e) < 65_536:
            cand_e = cur_e + [sorted_entries[ei]]
            if len(cbor_encode([1, p_idx, CborMap(cand_e), cur_d])) > MAX_SCOPE_PAGE_CBOR_BYTES:
                break
            cur_e = cand_e
            ei += 1
        while di < nd and len(cur_d) < 65_536:
            dp, dm = sorted_dirs[di]
            cand_d = cur_d + [[dp, dm]]
            if len(cbor_encode([1, p_idx, CborMap(cur_e), cand_d])) > MAX_SCOPE_PAGE_CBOR_BYTES:
                break
            cur_d = cand_d
            di += 1
        if not cur_e and not cur_d and (ei < ne or di < nd):
            raise ValueError("ERR_SCOPE_PAGE_OVERFLOW: single ScopeManifest item exceeds 24 MiB page budget")
        pcbor = cbor_encode([1, p_idx, CborMap(cur_e), cur_d])
        pdig = domain_digest(b"wvn-scope-page-v1\x00", pcbor, alg)
        pages.append((pdig, pcbor))
    sman_cbor = cbor_encode([1, False, [p[0] for p in pages], ne, nd])
    sdig = domain_digest(b"wvn-scope-v1\x00", sman_cbor, alg)
    return sman_cbor, sdig, pages


def pack_file_change_set(sorted_changes: list[tuple[str, list]], alg: int = 1) -> tuple[list, list[tuple[list, bytes]]]:
    """Inline `[0, Map]` when <= 65,536 changes & <= 24 MiB, else `[1, [page_digests]]` (`kind = 15`, <= 256 MiB total)."""
    if len(sorted_changes) > 1_048_576:
        raise ValueError("ERR_TREE_EXPANSION_LIMIT: file_changes > 1,048_576")
    total_pair_bytes = sum(len(cbor_encode(k)) + len(cbor_encode(v)) for k, v in sorted_changes)
    if total_pair_bytes > MAX_FILE_CHANGE_TOTAL_CBOR_BYTES:
        raise ValueError("ERR_FILE_CHANGES_BYTE_LIMIT: FileChangeSet exceeds 256 MiB admission cap")
    if len(sorted_changes) <= 65_536:
        inline_map = CborMap(sorted_changes)
        if len(cbor_encode(inline_map)) <= MAX_SCOPE_PAGE_CBOR_BYTES:
            return [0, inline_map], []
    pages: list[tuple[list, bytes]] = []
    idx = 0
    n = len(sorted_changes)
    while idx < n:
        p_idx = len(pages)
        if p_idx >= 64:
            raise ValueError("ERR_FILE_CHANGES_BYTE_LIMIT: FileChangeSet exceeds 64 pages")
        hi = min(n, idx + 65_536)
        if len(cbor_encode([1, p_idx, CborMap(sorted_changes[idx:hi])])) > MAX_SCOPE_PAGE_CBOR_BYTES:
            lo_b, hi_b = idx + 1, hi
            best = idx
            while lo_b <= hi_b:
                mid = (lo_b + hi_b) // 2
                if len(cbor_encode([1, p_idx, CborMap(sorted_changes[idx:mid])])) <= MAX_SCOPE_PAGE_CBOR_BYTES:
                    best = mid
                    lo_b = mid + 1
                else:
                    hi_b = mid - 1
            hi = best
        if hi == idx:
            raise ValueError("ERR_FILE_CHANGES_BYTE_LIMIT: single FileChange exceeds 24 MiB page budget")
        pcbor = cbor_encode([1, p_idx, CborMap(sorted_changes[idx:hi])])
        pdig = domain_digest(b"wvn-fc-page-v1\x00", pcbor, alg)
        pages.append((pdig, pcbor))
        idx = hi
    return [1, [p[0] for p in pages]], pages


def compute_upstream_bind_commit(
    up_repo: str,
    up_branch: str,
    up_rev_id: list,
    up_tree_id: list,
    bind_nonce: bytes,
    alg: int = 1,
) -> list:
    """Runner-verifiable salted consumer upstream binding (`PS-WIRE-LOG-04`, `PS-WIRE-CHK-04`, leaking 0 upstream bytes in downstream bundles!)."""
    if not (isinstance(bind_nonce, bytes) and len(bind_nonce) == 32):
        raise ValueError("UpstreamBindCommit bind_nonce must be 32 bytes")
    return domain_digest(
        b"wvn-upstream-bind-v1\x00",
        bind_nonce + cbor_encode([up_repo, up_branch, up_rev_id, up_tree_id]),
        alg,
    )


def _lock_field(s: str, tail: str) -> str:
    return f"{len(s.encode('utf-8'))}:{s}:{tail}"


def lock_node_id_local(name: str, ver: str, manifest_path: str) -> str:
    return "local:" + _lock_field(name, _lock_field(ver, manifest_path))


def lock_node_id_ext(name: str, ver: str, uri: str, pin: str) -> str:
    return "ext:" + _lock_field(name, _lock_field(ver, _lock_field(uri, pin)))


def _is_tier3_irreversible_path(path: str, repo_irrev_keys: set[str]) -> bool:
    segs = path.split("/")
    if ".wvn" in segs or "migrations" in segs:
        return True
    if ".sqlx" not in segs and simple_casefold_u17(segs[-1]).endswith(".sql"):
        return True
    return path in repo_irrev_keys or any(_seg_prefix(rk, path) for rk in repo_irrev_keys)


def compute_coland_member_tag(
    member_nonce: bytes,
    repo_id: str,
    branch: str,
    change_id: str,
    alg: int = 1,
) -> list:
    """Salted per-member Digest tag for CoLandGroupSpec (`PS-WIRE-LOG-05`, hash-agile & zero-leak)."""
    _req_bytes(member_nonce, 32, 32, "CoLandGroupSpec.member_nonce")
    validate_segment_id(repo_id, "co_land_group.repo_id")
    validate_slash_id(branch, "co_land_group.branch")
    validate_segment_id(change_id, "co_land_group.change_id")
    return domain_digest(b"wvn-coland-v1\x00", b"M" + member_nonce + cbor_encode([repo_id, branch, change_id]), alg)


def compute_coland_group_commit(
    group_id: str,
    member_tags: list[list],
    alg: int = 1,
) -> list:
    """Exact cryptographic partner commitment over canonical-CBOR-sorted MemberTag Digests (`PS-WIRE-LOG-05`)."""
    decode_fixed_ulid(group_id)
    if not (2 <= len(member_tags) <= 16):
        raise ValueError("CoLandGroupSpec member_tags invalid")
    for mt in member_tags:
        dig_tuple(mt)
    return domain_digest(b"wvn-coland-v1\x00", b"G" + cbor_encode([group_id, sorted(member_tags, key=cbor_encode)]), alg)


def _decode_cbor_lockfile_graph(
    raw: bytes, want_fmt: int,
) -> tuple[set[str], set[str], set[tuple[str, str, int]], set[str], list | None, bool]:
    obj = cbor_decode(raw)
    if not (isinstance(obj, list) and len(obj) == 6 and _is_int(obj[0]) and obj[0] == 1 and _is_int(obj[1]) and obj[1] == want_fmt):
        return set(), set(), set(), set(), None, False
    _, _, lock_blob_id, raw_nodes, raw_edges, raw_roots = obj
    if lock_blob_id is not None:
        try:
            dig_tuple(lock_blob_id)
        except Exception:
            return set(), set(), set(), set(), None, False
    if not (isinstance(raw_nodes, list) and isinstance(raw_edges, list) and isinstance(raw_roots, list)):
        return set(), set(), set(), set(), None, False
    if lock_blob_id is None and (raw_nodes or raw_edges or raw_roots):
        return set(), set(), set(), set(), None, False
    if len(raw_nodes) > 65_536 or len(raw_edges) > 65_536 or len(raw_roots) > 65_536:
        return set(), set(), set(), set(), None, False
    ids: set[str] = set()
    local_ids: set[str] = set()
    for nd in raw_nodes:
        if not (isinstance(nd, list) and len(nd) == 2 and _is_int(nd[0]) and nd[0] in (0, 1) and isinstance(nd[1], list)):
            return set(), set(), set(), set(), None, False
        if nd[0] == 0:
            if len(nd[1]) != 3 or not all(isinstance(x, str) and x for x in nd[1]):
                return set(), set(), set(), set(), None, False
            nm, vr, mp = nd[1]
            validate_repo_path(mp)
            if len(nm.encode("utf-8")) > 256 or len(vr.encode("utf-8")) > 256:
                return set(), set(), set(), set(), None, False
            nid = lock_node_id_local(nm, vr, mp)
            if len(nid.encode("utf-8")) > 512 or nid in ids:
                return set(), set(), set(), set(), None, False
            ids.add(nid)
            local_ids.add(nid)
        else:
            if len(nd[1]) != 4 or not all(isinstance(x, str) and x for x in nd[1]):
                return set(), set(), set(), set(), None, False
            nm, vr, uri, pin = nd[1]
            if (
                len(nm.encode("utf-8")) > 256 or len(vr.encode("utf-8")) > 256
                or len(uri.encode("utf-8")) > 2048 or len(pin.encode("utf-8")) > 256
            ):
                return set(), set(), set(), set(), None, False
            if uri.startswith("git+"):
                if not (len(pin) in (40, 64) and all(c in "0123456789abcdefABCDEF" for c in pin) and uri.count("#") == 1 and uri.endswith("#" + pin)):
                    return set(), set(), set(), set(), None, False
            elif not (uri.startswith("registry+") or uri.startswith("sparse+")):
                return set(), set(), set(), set(), None, False
            nid = lock_node_id_ext(nm, vr, uri, pin)
            if len(nid.encode("utf-8")) > 512 or nid in ids:
                return set(), set(), set(), set(), None, False
            ids.add(nid)
    edges: set[tuple[str, str, int]] = set()
    for ed in raw_edges:
        if not (isinstance(ed, list) and len(ed) == 3 and isinstance(ed[0], str) and isinstance(ed[1], str) and _is_int(ed[2]) and 0 <= ed[2] <= 2):
            return set(), set(), set(), set(), None, False
        if ed[0] not in ids or ed[1] not in ids or len(ed[0].encode("utf-8")) > 512 or len(ed[1].encode("utf-8")) > 512:
            return set(), set(), set(), set(), None, False
        et = (ed[0], ed[1], ed[2])
        if et in edges:
            return set(), set(), set(), set(), None, False
        edges.add(et)
    roots: set[str] = set()
    for rt in raw_roots:
        if not (isinstance(rt, str) and rt in ids and len(rt.encode("utf-8")) <= 512) or rt in roots:
            return set(), set(), set(), set(), None, False
        roots.add(rt)
    # LockReach.closed: root_reachable MUST be the exact sorted transitive closure reachable from LocalWorkspace nodes!
    want_roots = sorted(_reachable_lock_nodes(ids, edges, local_ids))
    if not local_ids.issubset(roots) or raw_roots != want_roots:
        return set(), set(), set(), set(), None, False
    return ids, local_ids, edges, roots, lock_blob_id, True


def _parse_lockfile_graph(
    lock_fmt: int,
    raw: bytes | None,
    tree_bytes: dict[str, bytes | None] | None = None,
    lock_path: str = "",
) -> tuple[set[str], set[str], set[tuple[str, str, int]], set[str], bool]:
    """Extract canonical LockEndpoint/LockWitness `(ids, local_ids, edges, roots, ok)` from Cargo.lock (`0`) or bun.lock (`1`)."""
    if raw is None:
        return set(), set(), set(), set(), True
    tbytes = tree_bytes or {}
    dir_p = lock_path.rsplit("/", 1)[0] if "/" in lock_path else ""
    text = raw.decode("utf-8")
    ids: set[str] = set()
    local_ids: set[str] = set()
    edges: set[tuple[str, str, int]] = set()
    roots: set[str] = set()
    if lock_fmt == 0:
        manifest_by_pkg: dict[tuple[str, str], str] = {}
        ws_ver = ""
        root_ct = f"{dir_p}/Cargo.toml" if dir_p else "Cargo.toml"
        if tbytes.get(root_ct):
            try:
                rdoc = tomllib.loads(tbytes[root_ct].decode("utf-8"))
                ws_ver = str(((rdoc.get("workspace") or {}).get("package") or {}).get("version") or "")
            except Exception:
                pass
        for mp, mb in sorted(tbytes.items()):
            if mb is None or not (mp == "Cargo.toml" or mp.endswith("/Cargo.toml")):
                continue
            if dir_p and not (mp == root_ct or mp.startswith(dir_p + "/")):
                continue
            try:
                mdoc = tomllib.loads(mb.decode("utf-8"))
                psec = mdoc.get("package")
                if isinstance(psec, dict) and psec.get("name"):
                    pv = psec.get("version")
                    pv_s = ws_ver if isinstance(pv, dict) and pv.get("workspace") else str(pv or "")
                    if pv_s:
                        manifest_by_pkg[(str(psec["name"]), pv_s)] = mp
            except Exception:
                return set(), set(), set(), set(), False
        doc = tomllib.loads(text)
        pkgs = doc.get("package", [])
        if not isinstance(pkgs, list):
            return set(), set(), set(), set(), False
        pkg_nodes: list[tuple[str, str, str, str, list]] = []
        by_name: dict[str, list[str]] = {}
        by_nv: dict[tuple[str, str], list[str]] = {}
        by_nvs: dict[tuple[str, str, str], str] = {}
        for pkg in pkgs:
            if not isinstance(pkg, dict):
                return set(), set(), set(), set(), False
            name = str(pkg.get("name", ""))
            ver = str(pkg.get("version", ""))
            if not name or not ver or len(name.encode("utf-8")) > 256 or len(ver.encode("utf-8")) > 256:
                return set(), set(), set(), set(), False
            src = pkg.get("source")
            ck = str(pkg.get("checksum", "") or "")
            if src is None:
                mpath = manifest_by_pkg.get((name, ver), root_ct)
                nid = lock_node_id_local(name, ver, mpath)
                if len(nid.encode("utf-8")) > 512:
                    return set(), set(), set(), set(), False
                ids.add(nid)
                local_ids.add(nid)
                roots.add(nid)
                src_s = ""
            else:
                src_s = str(src)
                if len(src_s.encode("utf-8")) > 2048:
                    return set(), set(), set(), set(), False
                if src_s.startswith("git+"):
                    _, sep, frag = src_s.partition("#")
                    if not (sep and src_s.count("#") == 1 and len(frag) in (40, 64) and all(c in "0123456789abcdefABCDEF" for c in frag)):
                        return set(), set(), set(), set(), False
                    pin = frag
                elif src_s.startswith("registry+") or src_s.startswith("sparse+"):
                    if not ck or len(ck.encode("utf-8")) > 256:
                        return set(), set(), set(), set(), False
                    pin = ck
                else:
                    return set(), set(), set(), set(), False
                nid = lock_node_id_ext(name, ver, src_s, pin)
                if len(nid.encode("utf-8")) > 512:
                    return set(), set(), set(), set(), False
                ids.add(nid)
            by_name.setdefault(name, []).append(nid)
            by_nv.setdefault((name, ver), []).append(nid)
            by_nvs[(name, ver, src_s)] = nid
            pkg_nodes.append((nid, name, ver, src_s, pkg.get("dependencies", []) if isinstance(pkg.get("dependencies"), list) else []))
        for nid, _, _, _, deps in pkg_nodes:
            for d in deps:
                parts = str(d).split()
                if len(parts) == 1:
                    cands = by_name.get(parts[0], [])
                elif len(parts) == 2:
                    cands = by_nv.get((parts[0], parts[1]), [])
                elif len(parts) >= 3 and parts[2].startswith("(") and parts[-1].endswith(")"):
                    s_tok = " ".join(parts[2:])[1:-1]
                    hit = by_nvs.get((parts[0], parts[1], s_tok))
                    cands = [hit] if hit is not None else []
                else:
                    return set(), set(), set(), set(), False
                if len(cands) != 1:
                    return set(), set(), set(), set(), False
                edges.add((nid, cands[0], 0))
        return ids, local_ids, edges, roots, True
    if lock_fmt == 1:
        # Strip JSONC // and /* */ comments and trailing commas outside string literals
        buf_jc: list[str] = []
        in_str = False
        i_jc = 0
        n_jc = len(text)
        while i_jc < n_jc:
            ch_jc = text[i_jc]
            if in_str:
                buf_jc.append(ch_jc)
                if ch_jc == "\\" and i_jc + 1 < n_jc:
                    i_jc += 1
                    buf_jc.append(text[i_jc])
                elif ch_jc == '"':
                    in_str = False
                i_jc += 1
            elif ch_jc == '"':
                in_str = True
                buf_jc.append(ch_jc)
                i_jc += 1
            elif ch_jc == "/" and i_jc + 1 < n_jc and text[i_jc + 1] == "/":
                i_jc += 2
                while i_jc < n_jc and text[i_jc] != "\n":
                    i_jc += 1
            elif ch_jc == "/" and i_jc + 1 < n_jc and text[i_jc + 1] == "*":
                end_c = text.find("*/", i_jc + 2)
                if end_c < 0:
                    return set(), set(), set(), set(), False
                i_jc = end_c + 2
            else:
                buf_jc.append(ch_jc)
                i_jc += 1
        no_comments = "".join(buf_jc)
        out_jc: list[str] = []
        in_str = False
        i_jc = 0
        n_nc = len(no_comments)
        while i_jc < n_nc:
            ch_jc = no_comments[i_jc]
            if in_str:
                out_jc.append(ch_jc)
                if ch_jc == "\\" and i_jc + 1 < n_nc:
                    i_jc += 1
                    out_jc.append(no_comments[i_jc])
                elif ch_jc == '"':
                    in_str = False
                i_jc += 1
            elif ch_jc == '"':
                in_str = True
                out_jc.append(ch_jc)
                i_jc += 1
            elif ch_jc == ",":
                j_jc = i_jc + 1
                while j_jc < n_nc and no_comments[j_jc] in " \t\r\n":
                    j_jc += 1
                if j_jc < n_nc and no_comments[j_jc] in "}]":
                    i_jc += 1
                else:
                    out_jc.append(ch_jc)
                    i_jc += 1
            else:
                out_jc.append(ch_jc)
                i_jc += 1
        doc = json.loads("".join(out_jc))
        ws_map = doc.get("workspaces", {})
        pkgs_map = doc.get("packages", {})
        if not isinstance(pkgs_map, dict) or not isinstance(ws_map, dict):
            return set(), set(), set(), set(), False
        key_to_nid: dict[str, str] = {}
        raw_dep_edges: list[tuple[str, str, str, int, bool]] = []
        for ws_rel, ws_obj in ws_map.items():
            if not isinstance(ws_obj, dict):
                return set(), set(), set(), set(), False
            rel_s = str(ws_rel).strip("/")
            base_m = f"{rel_s}/package.json" if rel_s else "package.json"
            mpath = f"{dir_p}/{base_m}" if dir_p else base_m
            nm = str(ws_obj.get("name") or rel_s or "root")
            vr = str(ws_obj.get("version") or "0.0.0")
            nid = lock_node_id_local(nm, vr, mpath)
            if len(nid.encode("utf-8")) > 512:
                return set(), set(), set(), set(), False
            ids.add(nid)
            local_ids.add(nid)
            roots.add(nid)
            key_to_nid[nm] = nid
            ws_opt_peers = set(ws_obj.get("optionalPeers", [])) if isinstance(ws_obj.get("optionalPeers"), list) else set()
            for dkey, dkind in (("dependencies", 0), ("devDependencies", 1), ("optionalDependencies", 0), ("peerDependencies", 0)):
                dmap = ws_obj.get(dkey, {})
                if isinstance(dmap, dict):
                    for dep_k in dmap:
                        is_opt = (dkey == "optionalDependencies") or (dkey == "peerDependencies" and str(dep_k) in ws_opt_peers)
                        raw_dep_edges.append((rel_s, nid, str(dep_k), dkind, is_opt))
        for k, entry in pkgs_map.items():
            if not isinstance(entry, list) or not entry:
                return set(), set(), set(), set(), False
            ident = str(entry[0])
            integrity = str(entry[-1]) if len(entry) >= 2 and isinstance(entry[-1], str) else ""
            if "@workspace:" in ident or ident.startswith("workspace:"):
                ws_rel = ident.split("workspace:", 1)[1].strip("/")
                base_m = f"{ws_rel}/package.json" if ws_rel else "package.json"
                mpath = f"{dir_p}/{base_m}" if dir_p else base_m
                nid = lock_node_id_local(str(k), "0.0.0", mpath)
                if len(nid.encode("utf-8")) > 512:
                    return set(), set(), set(), set(), False
                ids.add(nid)
                local_ids.add(nid)
                roots.add(nid)
            else:
                nm_part, _, tail_part = ident.rpartition("@")
                nm = nm_part if nm_part else str(k)
                if "git+" in ident or "#" in tail_part:
                    uri = tail_part if tail_part.startswith("git+") else f"git+{tail_part}"
                    _, sep, frag = uri.partition("#")
                    if not (sep and uri.count("#") == 1 and len(frag) in (40, 64) and all(c in "0123456789abcdefABCDEF" for c in frag)):
                        return set(), set(), set(), set(), False
                    pin = frag
                    vr = tail_part.split("#", 1)[0]
                else:
                    if not integrity:
                        return set(), set(), set(), set(), False
                    uri = f"registry+npm://{ident}"
                    pin = integrity
                    vr = tail_part or ident
                nid = lock_node_id_ext(nm, vr, uri, pin)
                if len(nid.encode("utf-8")) > 512:
                    return set(), set(), set(), set(), False
                ids.add(nid)
            key_to_nid[str(k)] = nid
            for sub in entry[1:]:
                if isinstance(sub, dict):
                    opt_peers = set(sub.get("optionalPeers", [])) if isinstance(sub.get("optionalPeers"), list) else set()
                    for dkey, dkind in (("dependencies", 0), ("devDependencies", 1), ("optionalDependencies", 0), ("peerDependencies", 0)):
                        dmap = sub.get(dkey, {})
                        if isinstance(dmap, dict):
                            for dep_k in dmap:
                                is_opt = (dkey == "optionalDependencies") or (dkey == "peerDependencies" and str(dep_k) in opt_peers)
                                raw_dep_edges.append((str(k), nid, str(dep_k), dkind, is_opt))

        def _split_bun_pkg_tokens(key_s: str) -> list[str]:
            segs = [s for s in key_s.split("/") if s]
            toks: list[str] = []
            idx_s = 0
            while idx_s < len(segs):
                if segs[idx_s].startswith("@") and idx_s + 1 < len(segs):
                    toks.append(f"{segs[idx_s]}/{segs[idx_s + 1]}")
                    idx_s += 2
                else:
                    toks.append(segs[idx_s])
                    idx_s += 1
            return toks

        for k_str, k_nid in key_to_nid.items():
            ktoks = _split_bun_pkg_tokens(k_str)
            if len(ktoks) >= 2:
                parent_k = "/".join(ktoks[:-1])
                if parent_k in key_to_nid:
                    edges.add((key_to_nid[parent_k], k_nid, 0))
        for src_k, src_nid, dst_k, dkind, is_opt in raw_dep_edges:
            pre = _split_bun_pkg_tokens(src_k)
            dst_nid = None
            while True:
                cand_k = "/".join(pre + [dst_k]) if pre else dst_k
                if cand_k in key_to_nid:
                    dst_nid = key_to_nid[cand_k]
                    break
                if not pre:
                    break
                pre.pop()
            if dst_nid is None:
                if is_opt:
                    continue
                return set(), set(), set(), set(), False
            edges.add((src_nid, dst_nid, dkind))
        return ids, local_ids, edges, roots, True
    return set(), set(), set(), set(), False


def _reachable_lock_nodes(ids: set[str], edges: set[tuple[str, str, int]], roots: set[str]) -> set[str]:
    adj: dict[str, set[str]] = {}
    for u, v, _ in edges:
        adj.setdefault(u, set()).add(v)
    vis: set[str] = set()
    stack = [r for r in roots if r in ids]
    while stack:
        cur = stack.pop()
        if cur not in vis:
            vis.add(cur)
            stack.extend(adj.get(cur, set()) - vis)
    return vis


def extract_lockfile_graph_cbor(
    lock_fmt: int,
    raw: bytes | None,
    tree_bytes: dict[str, bytes | None] | None = None,
    lock_path: str = "",
    alg: int = 1,
) -> bytes | None:
    """Runner/online canonical 6-field LockfileGraph CBOR extractor (`LockReach.closed`, bound to `lockfile_blob_id`)."""
    if lock_fmt not in (0, 1):
        return None
    if raw is None:
        return cbor_encode([1, lock_fmt, None, [], [], []])
    try:
        ids, loc_ids, edges, _roots, ok = _parse_lockfile_graph(lock_fmt, raw, tree_bytes, lock_path)
    except Exception:
        return None
    if not ok:
        return None
    lock_blob_id = digest_obj(raw, alg)
    root_reachable = sorted(_reachable_lock_nodes(ids, edges, loc_ids))
    nodes: list[list] = []
    for nid in sorted(ids):
        if nid in loc_ids:
            rest = nid[len("local:"):]
            nl_s, _, rest = rest.partition(":")
            nm_b = rest.encode("utf-8")[: int(nl_s)]
            rest = rest.encode("utf-8")[int(nl_s) + 1 :].decode("utf-8")
            vl_s, _, rest = rest.partition(":")
            vr_b = rest.encode("utf-8")[: int(vl_s)]
            mp = rest.encode("utf-8")[int(vl_s) + 1 :].decode("utf-8")
            nodes.append([0, [nm_b.decode("utf-8"), vr_b.decode("utf-8"), mp]])
        else:
            rest = nid[len("ext:"):]
            nl_s, _, rest = rest.partition(":")
            nm_b = rest.encode("utf-8")[: int(nl_s)]
            rest = rest.encode("utf-8")[int(nl_s) + 1 :].decode("utf-8")
            vl_s, _, rest = rest.partition(":")
            vr_b = rest.encode("utf-8")[: int(vl_s)]
            rest = rest.encode("utf-8")[int(vl_s) + 1 :].decode("utf-8")
            ul_s, _, rest = rest.partition(":")
            uri_b = rest.encode("utf-8")[: int(ul_s)]
            pin = rest.encode("utf-8")[int(ul_s) + 1 :].decode("utf-8")
            nodes.append([1, [nm_b.decode("utf-8"), vr_b.decode("utf-8"), uri_b.decode("utf-8"), pin]])
    return cbor_encode([1, lock_fmt, lock_blob_id, nodes, [list(e) for e in sorted(edges)], root_reachable])


def verify_tier2_lockfile_union(
    lock_fmt: int | None,
    base_app_raw: bytes | None,
    app_raw: bytes | None,
    target_raw: bytes | None,
    cand_raw: bytes | None,
    *,
    lock_path: str = "",
    ab_tree_bytes: dict[str, bytes | None] | None = None,
    app_tree_bytes: dict[str, bytes | None] | None = None,
    target_tree_bytes: dict[str, bytes | None] | None = None,
    cand_tree_bytes: dict[str, bytes | None] | None = None,
    stable_manifest_paths: set[str] | None = None,
    cbor_witnesses: list[bytes] | None = None,
    expected_lockfile_blob_ids: list[list | None] | None = None,
) -> bool:
    """Enforce LockGraphs.four / LockWitness / LockReach.closed / LockTier 4-condition Tier-2 LockfileGraph union obligations.
    Requires all 4 signed CBOR witnesses `[prior, approved, base, cand]` (`cbor_witnesses` of length 4),
    binds every witness to its exact `Tree` `lockfile_blob_id`, and checks LocalWorkspace and PinnedExternal
    node provenance uniformly without reparsing source bytes."""
    _ = (base_app_raw, app_raw, target_raw, cand_raw, lock_path, ab_tree_bytes, app_tree_bytes, target_tree_bytes, cand_tree_bytes)
    if lock_fmt not in (0, 1) or cbor_witnesses is None or len(cbor_witnesses) != 4:
        return False
    try:
        n_b0, loc_b0, e_b0, r_b0, b0_bid, ok_b0 = _decode_cbor_lockfile_graph(cbor_witnesses[0], lock_fmt)
        n_ap, loc_ap, e_ap, r_ap, ap_bid, ok_ap = _decode_cbor_lockfile_graph(cbor_witnesses[1], lock_fmt)
        n_tg, loc_tg, e_tg, r_tg, tg_bid, ok_tg = _decode_cbor_lockfile_graph(cbor_witnesses[2], lock_fmt)
        n_cd, loc_cd, e_cd, r_cd, cd_bid, ok_cd = _decode_cbor_lockfile_graph(cbor_witnesses[3], lock_fmt)
    except Exception:
        return False
    _ = (loc_b0, loc_ap, loc_tg, r_b0, r_ap)
    if not (ok_b0 and ok_ap and ok_tg and ok_cd):
        return False
    if expected_lockfile_blob_ids is not None:
        if len(expected_lockfile_blob_ids) != 4 or [b0_bid, ap_bid, tg_bid, cd_bid] != expected_lockfile_blob_ids:
            return False
    if stable_manifest_paths is not None:
        for lnid in loc_cd:
            rest = lnid[len("local:"):]
            nlen_s, _, rest = rest.partition(":")
            rest = rest.encode("utf-8")[int(nlen_s) + 1:].decode("utf-8")
            vlen_s, _, rest = rest.partition(":")
            mpath = rest.encode("utf-8")[int(vlen_s) + 1:].decode("utf-8")
            if mpath not in stable_manifest_paths:
                return False
    if not n_cd.issubset(n_ap | n_tg) or not e_cd.issubset(e_ap | e_tg):
        return False
    if not (n_ap - n_b0).issubset(n_cd) or not (e_ap - e_b0).issubset(e_cd):
        return False
    # LockReach.closed guarantees r_tg == reachable(loc_tg) and r_cd == reachable(loc_cd);
    # require no unreachable orphan packages in target base or candidate lockfiles!
    if r_tg != n_tg or r_cd != n_cd:
        return False
    for rem_n in (n_b0 - n_ap) & n_cd:
        if rem_n not in r_tg:
            return False
    for rem_e in (e_b0 - e_ap) & e_cd:
        if rem_e not in e_tg or rem_e[0] not in r_tg:
            return False
    return True


def compute_tok_repo_grant_commit(
    repo_id: str,
    root_token_id: bytes,
    allow_paths: list[str | None],
    deny_paths: list[str | None],
    repo_seeds: dict[str, bytes],
    alg: int = 1,
) -> list:
    """Keyed-PRF per-repo token grant commitment binding `(repo_id, allow_write_paths, deny_write_paths)` with zero cross-repo path disclosure!"""
    if repo_id not in repo_seeds or len(root_token_id) != 16:
        raise ValueError(f"cannot compute token repo grant commitment for {repo_id!r}")
    return domain_digest(
        b"wvn-tok-repo-v1\x00",
        repo_seeds[repo_id] + root_token_id + cbor_encode([repo_id, allow_paths, deny_paths]),
        alg,
    )


def compute_scope_tag(ordinal: int, idx: int, scope_repo: str | None, repo_seeds: dict[str, bytes], alg: int = 1) -> list:
    loc = struct.pack(">QH", ordinal, idx)
    if scope_repo is None:
        return domain_digest(b"wvn-jscope-global-v1\x00", loc, alg)
    if scope_repo not in repo_seeds:
        raise ValueError(f"missing repo_scope_seed for {scope_repo!r}")
    seed = repo_seeds[scope_repo]
    if not (isinstance(seed, bytes) and len(seed) == 32):
        raise ValueError("repo_scope_seed must be 32 bytes")
    return domain_digest(b"wvn-jscope-repo-v1\x00", seed + loc + cbor_encode(scope_repo), alg)


def entry_body_digest(ordinal: int, idx: int, entry: list, repo_seeds: dict[str, bytes], alg: int = 1) -> list:
    loc = struct.pack(">QH", ordinal, idx)
    raw = cbor_encode(entry)
    scope_repo = entry[0]
    if scope_repo is None:
        return domain_digest(b"wvn-jbody-v1\x00", loc + raw, alg)
    if scope_repo not in repo_seeds:
        raise ValueError(f"missing repo_scope_seed for {scope_repo!r}")
    return domain_digest(b"wvn-jbody-v1\x00", repo_seeds[scope_repo] + loc + raw, alg)


def entry_leaf_from_parts(idx: int, scope_tag: list, body_dig: list, alg: int = 1) -> list:
    return domain_digest(b"wvn-jentry-v1\x00", struct.pack(">H", idx) + cbor_encode([scope_tag, body_dig]), alg)


def entry_leaf_digest(ordinal: int, idx: int, entry: list, repo_seeds: dict[str, bytes], alg: int = 1) -> list:
    stag = compute_scope_tag(ordinal, idx, entry[0], repo_seeds, alg)
    bdig = entry_body_digest(ordinal, idx, entry, repo_seeds, alg)
    return entry_leaf_from_parts(idx, stag, bdig, alg)


def merkle_entries_root(leaves: list[list], alg: int = 1) -> list:
    if not leaves:
        raise ValueError("empty JournalFrame entries")
    lvl = list(leaves)
    while len(lvl) > 1:
        nxt = []
        for i in range(0, len(lvl), 2):
            if i + 1 < len(lvl):
                nxt.append(domain_digest(b"wvn-jmerkle-v1\x00", cbor_encode([lvl[i], lvl[i + 1]]), alg))
            else:
                nxt.append(lvl[i])
        lvl = nxt
    return lvl[0]


def _role_reads_for(scope_repo: str | None, principal: str, role_set: set[int]) -> set[tuple]:
    out = {("Role", None, principal, 0)}
    if scope_repo is not None:
        for r in role_set:
            if r != 0:
                out.add(("Role", scope_repo, principal, r))
    return out


def _token_chain_read_keys(tchain: list, issuer_owner_by_key: dict[tuple[int, bytes], str] | None = None) -> set[tuple]:
    out: set[tuple] = set()
    cur_issuer_owner: str | None = None
    for idx, st in enumerate(tchain):
        claims = cbor_decode(st[0])
        out.add(("Principal", claims[5]))
        out.add(("GlobalId", claims[5]))
        out.add(("Principal", claims[7]))
        out.add(("KeyOwner", 0, claims[7]))
        ik = dig_tuple(claims[3])
        out.add(("GlobalKey", ik))
        if issuer_owner_by_key is not None and ik in issuer_owner_by_key:
            cur_issuer_owner = issuer_owner_by_key[ik]
        if cur_issuer_owner is not None:
            out.add(("KeyOwner", 1, cur_issuer_owner))
        if claims[4] is not None:
            out.add(("GlobalKey", dig_tuple(claims[4][0])))
        out.add(("TokenChain", claims[1]))
        for anc in claims[2]:
            out.add(("TokenChain", anc))
    return out


def _caller_auth_read_keys(
    cauth: list,
    actor: str,
    sponsor: str,
    scope_repo: str | None,
    req_roles: set[int],
    issuer_owner_by_key: dict[tuple[int, bytes], str] | None = None,
) -> set[tuple]:
    if not (isinstance(cauth, list) and len(cauth) == 2 and cauth[0] in (0, 1, 2)):
        raise ValueError(f"malformed CallerAuth: {cauth!r}")
    if cauth[0] == 0:
        return (
            {("Principal", actor), ("KeyOwner", 0, actor), ("GlobalKey", dig_tuple(cauth[1][0]))}
            | _role_reads_for(scope_repo, actor, req_roles)
        )
    if cauth[0] == 1:
        return (
            {("Principal", sponsor), ("KeyOwner", 0, sponsor)}
            | _role_reads_for(scope_repo, sponsor, req_roles)
            | _token_chain_read_keys(cauth[1][0], issuer_owner_by_key)
        )
    return set()


def entry_footprints(
    entry: list,
    issuer_owner_by_key: dict[tuple[int, bytes], str] | None = None,
    evidence_signers: dict[tuple[str, bytes], list[tuple[str, tuple[int, bytes]]]] | None = None,
    frame_node_id: str = "",
    external_op_by_attempt: dict[tuple[str, int, str, int], tuple[int, bytes]] | None = None,
    queue_caller_reads: dict[tuple[str, str, str], set[tuple]] | None = None,
) -> tuple[set[tuple], set[tuple]]:
    """Compute (read_keys, write_keys) per PS-MUT-00."""
    def _ev_runner_reads(ev_repo: str | None, ev_key: bytes) -> set[tuple]:
        if ev_repo is None or evidence_signers is None:
            return set()
        out: set[tuple] = set()
        for rn, sk in evidence_signers.get((ev_repo, ev_key), ()):
            out |= {("Runner", rn), ("KeyOwner", 2, rn), ("RunnerRepo", ev_repo, rn), ("GlobalKey", sk)}
        return out

    scope_repo, tag, body = entry
    if tag in (0, 1, 20):
        return ({("EpochFenceAll",)}, {("EpochFenceAll",)})
    reads: set[tuple] = {("GlobalAdminSet",)}
    writes: set[tuple] = set()
    if tag in (2, 3, 4, 5, 6, 7, 8):
        cmd_cbor, signer_kid, _ = body[0]
        cmd = cbor_decode(cmd_cbor)
        _, _, admin_sponsor, idem, _, _, (ctag, cbody) = cmd
        reads |= {("Principal", admin_sponsor), ("GlobalKey", dig_tuple(signer_kid))}
        writes.add(("Idem", scope_repo, admin_sponsor, idem))
        if ctag == 2:
            writes |= {("GlobalId", cbody[0]), ("RepoRoster", cbody[0])}
        elif ctag == 3:
            writes |= {("GlobalId", cbody[0]), ("Principal", cbody[0])}
            if cbody[3] is not None:
                writes.add(("GlobalKey", dig_tuple(cbody[3][0])))
        elif ctag == 4:
            sub_kind, sub_id = cbody[0]
            writes.add(("KeyOwner", sub_kind, sub_id))
            if cbody[1] is not None:
                writes.add(("GlobalKey", dig_tuple(cbody[1][0])))
            if cbody[2] is not None:
                writes.add(("GlobalKey", dig_tuple(cbody[2])))
        elif ctag == 5:
            sk, sb = cbody
            writes |= {("GlobalId", sb[0]), ("KeyOwner", 1 if sk == 0 else 3, sb[0]), ("GlobalKey", dig_tuple(sb[1]))}
        elif ctag == 6:
            writes |= {("GlobalId", cbody[0]), ("KeyOwner", 2, cbody[0]), ("Runner", cbody[0]), ("GlobalKey", dig_tuple(cbody[1]))}
        elif ctag == 7:
            gk, gb = cbody
            if not _is_int(gk):
                raise ValueError("SetAccessGrant variant tag must be int")
            if gk == 0:
                writes.add(("Role", gb[1], gb[2], gb[3]))
                if gb[3] == 0:
                    writes.add(("GlobalAdminSet",))
                else:
                    reads.add(("RepoRoster", gb[1]))
            elif gk == 1:
                reads |= {("RepoRoster", gb[1]), ("Runner", gb[2])}
                writes.add(("RunnerRepo", gb[1], gb[2]))
            elif gk == 2:
                reads |= {("RepoRoster", gb[0]), ("RepoBranchTip", gb[0], gb[1])}
                writes.add(("RepoBranchTip", gb[0], None))
            else:
                raise ValueError("unknown SetAccessGrant variant")
        elif ctag == 8:
            sk, sv = cbody[0]
            if sk == 0:
                writes.add(("GlobalKey", dig_tuple(sv)))
            elif sk == 1:
                writes |= {("Principal", sv), ("GlobalAdminSet",)}
            elif sk == 2:
                writes |= {("Runner", sv[0]), ("KeyOwner", 2, sv[0])}
            elif sk == 3:
                writes.add(("TokenChain", sv))
            elif sk == 4:
                writes.add(("KeyOwner", 1, sv))
            elif sk == 5:
                writes.add(("KeyOwner", 3, sv))
        return reads, writes
    if tag == 9:
        if len(body) >= 6 and body[5]:
            return ({("EpochFenceAll",)}, {("EpochFenceAll",)})
        return reads, {("Checkpoint", body[0])}
    if tag == 10:
        chg, _, _, _, _, _, _, added, actor, sponsor, idem, _, cauth = body
        reads |= {("RepoRoster", scope_repo), ("Principal", sponsor), ("RepoQueueSeq", scope_repo)} | _caller_auth_read_keys(cauth, actor, sponsor, scope_repo, ROLE_PERMS_SUBMIT, issuer_owner_by_key)
        writes |= {("RepoChange", scope_repo, chg), ("Idem", scope_repo, actor, idem)}
        for pm in added:
            writes.add(("RepoPack", scope_repo, pm[0]))
        return reads, writes
    if tag == 11:
        chg, act_l, actor, sponsor, idem, _, cauth = body
        req_r_11 = ROLE_PERMS_APPROVE_LOG if act_l == 2 else ROLE_PERMS_SUBMIT
        reads |= {("RepoRoster", scope_repo), ("Principal", sponsor)} | _caller_auth_read_keys(cauth, actor, sponsor, scope_repo, req_r_11, issuer_owner_by_key)
        if act_l in (1, 2):
            reads.add(("RepoQueueSeq", scope_repo))
        writes |= {("RepoChange", scope_repo, chg), ("Idem", scope_repo, actor, idem)}
        if act_l == 2:
            writes.add(("RepoApproval", scope_repo, chg))
        return reads, writes
    if tag == 12:
        (app_cbor, auth, _), idem, _ = body
        app = cbor_decode(app_cbor)
        _, repo_id, chg, _, _, _, _, actor, sponsor, _, _, _ = app
        reads |= {("RepoRoster", repo_id), ("RepoChange", repo_id, chg), ("Principal", sponsor), ("KeyOwner", 0, sponsor)} | _role_reads_for(repo_id, sponsor, ROLE_PERMS_APPROVE_LOG)
        if auth[0] == 0:
            reads.add(("GlobalKey", dig_tuple(auth[1])))
        elif auth[0] == 1:
            reads |= _token_chain_read_keys(auth[1][0], issuer_owner_by_key)
        writes |= {("RepoApproval", repo_id, chg), ("Idem", repo_id, actor, idem)}
        return reads, writes
    if tag == 13:
        origin = body[0]
        lease_in = body[1] if len(body) > 1 and isinstance(body[1], list) else []
        reads |= {("RepoRoster", scope_repo), ("Runner", origin[4]), ("KeyOwner", 2, origin[4]), ("RunnerRepo", scope_repo, origin[4]), ("GlobalKey", dig_tuple(origin[5]))}
        writes.add(("RepoJob", scope_repo, origin[1], origin[2], origin[3]))
        if origin[1] == 3 or (len(lease_in) >= 9 and lease_in[8] is not None):
            ext_op_t = dig_tuple(lease_in[8]) if len(lease_in) >= 9 and lease_in[8] is not None else None
            writes.add(("RepoExternalOp", scope_repo, ext_op_t))
        return reads, writes
    if tag == 14:
        sid, origin, tkind, rid, _, added = body
        reads |= {("RepoRoster", scope_repo), ("Runner", origin[4]), ("KeyOwner", 2, origin[4]), ("RunnerRepo", scope_repo, origin[4]), ("GlobalKey", dig_tuple(origin[5]))}
        writes |= {("RepoJob", scope_repo, origin[1], origin[2], origin[3]), ("RepoSettlement", scope_repo, dig_tuple(sid))}
        if origin[1] == 3:
            ext_op_t14 = (external_op_by_attempt or {}).get((scope_repo, 3, origin[2], origin[3]))
            writes.add(("RepoExternalOp", scope_repo, ext_op_t14))
        if tkind == 0 or rid is not None:
            writes.add(("RepoReceipt", scope_repo, dig_tuple(rid) if rid is not None else None))
        for pm in added:
            writes.add(("RepoPack", scope_repo, pm[0]))
        return reads, writes
    if tag == 15:
        chk, cspec, plat, assur, _, _, sr, wr, ns, _, _, pinned, actor, sponsor, idem, _, cauth = body
        reads |= (
            {
                ("RepoRoster", scope_repo), ("Principal", sponsor), ("RepoTaint", scope_repo, None),
                ("RepoReceipt", scope_repo, dig_tuple(sr)), ("RepoReceipt", scope_repo, dig_tuple(wr)),
                ("RepoSettlement", scope_repo, dig_tuple(ns)),
            }
            | _caller_auth_read_keys(cauth, actor, sponsor, scope_repo, ROLE_PERMS_QUALIFY, issuer_owner_by_key)
            | _ev_runner_reads(scope_repo, dig_tuple(sr)[1])
            | _ev_runner_reads(scope_repo, dig_tuple(wr)[1])
            | _ev_runner_reads(scope_repo, dig_tuple(ns)[1])
        )
        for pm in pinned:
            reads.add(("RepoPack", scope_repo, pm[0]))
        writes |= {("RepoScopeQual", scope_repo, chk, dig_tuple(cspec), plat, assur), ("Idem", scope_repo, actor, idem)}
        return reads, writes
    if tag == 16:
        op, actor, sponsor, idem, _, cauth = body
        if not (isinstance(op, list) and len(op) == 2 and _is_int(op[0]) and op[0] in (0, 1, 2) and isinstance(op[1], list)):
            raise ValueError("malformed QueueOp")
        branch = op[1][1] if op[0] == 0 else op[1][0]
        reads |= {("RepoRoster", scope_repo), ("Principal", sponsor)} | _caller_auth_read_keys(cauth, actor, sponsor, scope_repo, ROLE_PERMS_QUEUE, issuer_owner_by_key)
        if op[0] == 0:
            reads.add(("RepoApproval", scope_repo, op[1][2]))
            if op[1][4] is not None:
                reads.add(("RepoChange", scope_repo, op[1][4]))
            writes |= {("RepoChange", scope_repo, op[1][2]), ("RepoQueueSeq", scope_repo)}
        elif op[0] == 1:
            writes.add(("RepoChange", scope_repo, op[1][1]))
        elif op[0] == 2:
            if len(op[1]) != 4:
                raise ValueError("QueueOp::EvictToNeedsRepair v0.29 must have 4 fields [branch, change_id, qadm_id, reason]")
            reads |= {("RepoBranchTip", scope_repo, branch), ("RepoTaint", scope_repo, None)}
            writes.add(("RepoChange", scope_repo, op[1][1]))
            if op[1][3][0] == 1:
                reads |= {("RepoReceipt", scope_repo, None)} | _ev_runner_reads(scope_repo, b"__ALL_RECEIPTS__")
                for sid_ev in op[1][3][1][4]:
                    reads |= {("RepoSettlement", scope_repo, dig_tuple(sid_ev))} | _ev_runner_reads(scope_repo, dig_tuple(sid_ev)[1])
        if op[0] == 1:
            reads |= {("RepoQueue", scope_repo, branch), ("RepoQueueSeq", scope_repo)}
            writes.add(("Idem", scope_repo, actor, idem))
        elif op[0] == 2:
            reads.add(("RepoQueueSeq", scope_repo))
            writes |= {("RepoQueue", scope_repo, branch), ("Idem", scope_repo, actor, idem)}
        else:
            writes |= {("RepoQueue", scope_repo, branch), ("Idem", scope_repo, actor, idem)}
        return reads, writes
    if tag == 17:
        _, win, actor, sponsor, idem, _, cauth = body
        repo_id, branch, _, _, _, items, ev_rids, cons_rids, co_cons, pinned, pol_ovr, retract_rec = win
        co_cons_set = {(cc[0], cc[1]) for cc in co_cons}
        reads |= (
            {("RepoRoster", repo_id), ("Principal", sponsor), ("RepoTaint", repo_id, None), ("RepoQueueSeq", repo_id)}
            | _caller_auth_read_keys(cauth, actor, sponsor, repo_id, ROLE_PERMS_LAND, issuer_owner_by_key)
            | _ev_runner_reads(repo_id, b"__ALL_QUALS__")
        )
        for er in ev_rids:
            reads |= {("RepoReceipt", repo_id, dig_tuple(er))} | _ev_runner_reads(repo_id, dig_tuple(er)[1])
        for cr_item in cons_rids:
            if not (isinstance(cr_item, list) and len(cr_item) == 4):
                raise ValueError("consumer_receipt_ids entry must be 4-tuple [downstream_repo, downstream_branch, receipt_id, bind_nonce]")
            cr_repo, cr_br, cr_rid, _cr_nonce = cr_item
            if (cr_repo, cr_br) not in co_cons_set:
                reads.add(("RepoBranchTip", cr_repo, cr_br))
            reads |= {("RepoTaint", cr_repo, None), ("RepoReceipt", cr_repo, dig_tuple(cr_rid))} | _ev_runner_reads(cr_repo, dig_tuple(cr_rid)[1])
        if win[2] is None:
            reads.add(("RepoBranchTip", repo_id, None))
        for pm in pinned:
            reads.add(("RepoPack", repo_id, pm[0]))
        writes |= {("RepoBranchTip", repo_id, branch), ("RepoQueue", repo_id, branch), ("Idem", repo_id, actor, idem)}
        if retract_rec is not None:
            if not (isinstance(retract_rec, list) and len(retract_rec) == 4 and isinstance(retract_rec[2], list)):
                raise ValueError("malformed RetractRecord in CommitLanding")
            writes.add(("RepoTaint", repo_id, None))
            for aff_d in retract_rec[2]:
                writes.add(("RepoTaint", repo_id, dig_tuple(aff_d)))
        if pol_ovr is not None:
            ovr_votes = pol_ovr[2] if len(pol_ovr) == 4 else pol_ovr[1]
            for vcmd in ovr_votes:
                v_obj = cbor_decode(vcmd[0])
                reads |= {("Principal", v_obj[2]), ("KeyOwner", 0, v_obj[2]), ("GlobalKey", dig_tuple(vcmd[1]))} | _role_reads_for(repo_id, v_obj[2], {0, 1, 2, 3, 4, 5})
                writes.add(("Idem", repo_id, v_obj[2], v_obj[3]))
        for it in items:
            reads.add(("RepoApproval", repo_id, it[0]))
            if cauth[0] == 2 and queue_caller_reads is not None:
                reads |= queue_caller_reads.get((repo_id, branch, it[0]), set())
            if it[3] is not None:
                reads.add(("RepoTier3Wildcard", repo_id))
            it_app = cbor_decode(it[1][0])
            it_sp = it_app[8] if len(it_app) == 12 else it_app[7]
            reads |= {("Principal", it_sp), ("KeyOwner", 0, it_sp)} | _role_reads_for(repo_id, it_sp, {0, 1, 2, 3, 4, 5})
            if it[1][1][0] == 0:
                reads.add(("GlobalKey", dig_tuple(it[1][1][1])))
            elif it[1][1][0] == 1:
                reads |= _token_chain_read_keys(it[1][1][1][0], issuer_owner_by_key)
            writes.add(("RepoChange", repo_id, it[0]))
        return reads, writes
    if tag == 18:
        sub, sb = body
        if sub == 0:
            bundle, pinned, actor, sponsor, idem, _, cauth = sb
            reads |= (
                {("RepoRoster", scope_repo), ("Principal", sponsor), ("RepoTaint", scope_repo, None), ("RepoReceipt", scope_repo, dig_tuple(bundle[7]))}
                | _caller_auth_read_keys(cauth, actor, sponsor, scope_repo, ROLE_PERMS_RELEASE_AND_SEQ, issuer_owner_by_key)
                | _ev_runner_reads(scope_repo, dig_tuple(bundle[7])[1])
                | _ev_runner_reads(scope_repo, b"__ALL_QUALS__")
            )
            for pm in pinned:
                reads.add(("RepoPack", scope_repo, pm[0]))
            writes |= {("RepoRelease", scope_repo, bundle[2]), ("Idem", scope_repo, actor, idem)}
        else:
            rel_id, _, evs = sb
            reads |= {("RepoRoster", scope_repo), ("RepoTaint", scope_repo, None)} | _ev_runner_reads(scope_repo, b"__ALL_QUALS__")
            for ev in evs:
                reads |= {("RepoReceipt", scope_repo, dig_tuple(ev))} | _ev_runner_reads(scope_repo, dig_tuple(ev)[1])
            writes.add(("RepoRelease", scope_repo, rel_id))
        return reads, writes
    if tag == 19:
        sub, sb = body
        if sub == 0:
            _, _, actor, sponsor, idem, _, cauth = sb
            reads |= _caller_auth_read_keys(cauth, actor, sponsor, scope_repo, ROLE_PERMS_RELEASE_AND_SEQ, issuer_owner_by_key)
            writes |= {("RepoSeq", scope_repo, sb[0]), ("Idem", scope_repo, actor, idem)}
        else:
            _, _, rel_ref19, _, actor, sponsor, idem_k, _, cauth = sb
            reads |= _caller_auth_read_keys(cauth, actor, sponsor, scope_repo, ROLE_PERMS_RELEASE_AND_SEQ, issuer_owner_by_key)
            if rel_ref19 is not None:
                reads.add(("RepoRelease", scope_repo, rel_ref19))
            writes |= {("RepoIrreversible", tuple(sb[0])), ("Idem", scope_repo, actor, idem_k)}
        return reads, writes
    if tag == 21:
        ns, _, ek, _, added, retired_refs, idem_k, auth = body
        actor_idem = frame_node_id
        if auth is not None:
            tchain = auth[0]
            lclaims = cbor_decode(tchain[-1][0])
            actor_idem = lclaims[5]
            sp = lclaims[7]
            reads |= _role_reads_for(scope_repo, sp, ROLE_PERMS_MODULE) | _token_chain_read_keys(tchain, issuer_owner_by_key)
        writes |= {("RepoModule", scope_repo, ns, ek), ("Idem", scope_repo, actor_idem, idem_k)}
        for pm in added:
            writes.add(("RepoPack", scope_repo, pm[0]))
        for rref in retired_refs:
            writes.add(("RepoPack", scope_repo, rref[1]))
        return reads, writes
    raise ValueError(f"unknown LogEntry tag {tag}")


def _key_conflicts(w: set[tuple], rw: set[tuple]) -> bool:
    if ("EpochFenceAll",) in w or ("EpochFenceAll",) in rw:
        return True
    if bool(w & rw):
        return True
    # Wildcard predicate reads/writes (`FrameSelectors.insertFenced`, `EffectBatch.separate`, `TierThree.decidePath`):
    for k in w:
        if len(k) == 3 and k[0] == "RepoBranchTip" and k[2] is not None and ("RepoBranchTip", k[1], None) in rw:
            return True
        if len(k) == 3 and k[0] == "RepoReceipt" and k[2] is not None and ("RepoReceipt", k[1], None) in rw:
            return True
        if len(k) == 3 and k[0] == "RepoExternalOp":
            if k[2] is None and any(len(x) == 3 and x[0] == "RepoExternalOp" and x[1] == k[1] for x in rw):
                return True
            if k[2] is not None and ("RepoExternalOp", k[1], None) in rw:
                return True
            if ("RepoTier3Wildcard", k[1]) in rw:
                return True
        if len(k) == 2 and k[0] == "RepoIrreversible" and isinstance(k[1], tuple) and len(k[1]) >= 1:
            if ("RepoTier3Wildcard", k[1][0]) in rw:
                return True
    for k in rw:
        if len(k) == 3 and k[0] == "RepoBranchTip" and k[2] is not None and ("RepoBranchTip", k[1], None) in w:
            return True
        if len(k) == 3 and k[0] == "RepoReceipt" and k[2] is not None and ("RepoReceipt", k[1], None) in w:
            return True
        if len(k) == 2 and k[0] == "RepoTier3Wildcard":
            if any(
                (len(x) == 3 and x[0] == "RepoExternalOp" and x[1] == k[1])
                or (len(x) == 2 and x[0] == "RepoIrreversible" and isinstance(x[1], tuple) and len(x[1]) >= 1 and x[1][0] == k[1])
                for x in w
            ):
                return True
    return False


def assert_frame_disjoint(
    entries: list[list],
    issuer_owner_by_key: dict[tuple[int, bytes], str] | None = None,
    evidence_signers: dict[tuple[str, bytes], list[tuple[str, tuple[int, bytes]]]] | None = None,
    frame_node_id: str = "",
    external_op_by_attempt: dict[tuple[str, int, str, int], tuple[int, bytes]] | None = None,
    queue_caller_reads: dict[tuple[str, str, str], set[tuple]] | None = None,
    consumed_coland_groups: set[str] | None = None,
) -> None:
    if not (1 <= len(entries) <= 64):
        raise ValueError("JournalFrame entry count out of 1..64")
    if consumed_coland_groups:
        for e_cg in entries:
            if (
                isinstance(e_cg, list) and len(e_cg) == 3 and e_cg[1] == 16
                and isinstance(e_cg[2], list) and e_cg[2]
                and isinstance(e_cg[2][0], list) and len(e_cg[2][0]) == 2 and e_cg[2][0][0] == 0
                and isinstance(e_cg[2][0][1], list) and len(e_cg[2][0][1]) >= 6
                and isinstance(e_cg[2][0][1][5], list) and e_cg[2][0][1][5]
                and e_cg[2][0][1][5][0] in consumed_coland_groups
            ):
                raise ValueError("PS-MUT-00 intra-frame footprint conflict: Enqueue cannot reference a co_land_group consumed by a CommitLanding in the same frame")
    fps = [
        entry_footprints(e, issuer_owner_by_key, evidence_signers, frame_node_id, external_op_by_attempt, queue_caller_reads)
        for e in entries
    ]
    for i in range(len(entries)):
        if entries[i][1] in (0, 1, 20) and len(entries) != 1:
            raise ValueError(f"singleton tag {entries[i][1]} co-framed with other entries")
        if entries[i][1] == 9 and len(entries[i][2]) >= 6 and entries[i][2][5] and len(entries) != 1:
            raise ValueError("AdvanceClock PublishCheckpoint must be singleton")
        for j in range(len(entries)):
            if i != j and _key_conflicts(fps[i][1], fps[j][0] | fps[j][1]):
                raise ValueError(f"PS-MUT-00 intra-frame footprint conflict between entry {i} and {j}")


def sign_frame(
    ordinal: int,
    prev_fdig: list | None,
    epoch: int,
    node_id: str,
    clock_ms: int,
    entries: list[list],
    node_kp: PqcKeypair,
    work_dir: Path,
    repo_seeds: dict[str, bytes],
    *,
    check_disjoint: bool = True,
    frame_hash_alg: int = 1,
    issuer_owner_by_key: dict[tuple[int, bytes], str] | None = None,
) -> dict[str, Any]:
    if check_disjoint:
        assert_frame_disjoint(entries, issuer_owner_by_key, frame_node_id=node_id)
    local_seeds = dict(repo_seeds)
    for ent in entries:
        if isinstance(ent, list) and len(ent) == 3 and ent[1] == 2:
            cmd = cbor_decode(ent[2][0][0])
            cbody = cmd[6][1]
            local_seeds[cbody[0]] = cbody[2]
    stags = [compute_scope_tag(ordinal, i, e[0], local_seeds, frame_hash_alg) for i, e in enumerate(entries)]
    bdigs = [entry_body_digest(ordinal, i, e, local_seeds, frame_hash_alg) for i, e in enumerate(entries)]
    leaves = [entry_leaf_from_parts(i, stags[i], bdigs[i], frame_hash_alg) for i, e in enumerate(entries)]
    eroot = merkle_entries_root(leaves, frame_hash_alg)
    hdr = [1, ordinal, prev_fdig, epoch, node_id, clock_ms, len(entries), eroot]
    hdr_cbor = cbor_encode(hdr)
    wsig = node_kp.sign(b"wvn-jframe-sig-v1\x00", hdr_cbor, work_dir)
    frame_obj = [hdr_cbor, node_kp.key_id, wsig, entries]
    frame_cbor = cbor_encode(frame_obj)
    if len(frame_cbor) > MAX_JOURNAL_FRAME_BYTES:
        raise ValueError("ERR_JOURNAL_FRAME_TOO_LARGE: SignedJournalFrame exceeds 16 MiB cap")
    fdig = domain_digest(b"wvn-jframe-v1\x00", hdr_cbor, frame_hash_alg)
    return {
        "hdr": hdr,
        "hdr_cbor": hdr_cbor,
        "writer_key_id": node_kp.key_id,
        "writer_sig": wsig,
        "entries": entries,
        "scope_tags": stags,
        "body_digests": bdigs,
        "leaves": leaves,
        "cbor": frame_cbor,
        "fdig": fdig,
    }


def resolve_put_outcome(my_frame_cbor: bytes, stored_frame_cbor: bytes, is_claiming_standby: bool) -> str:
    my_hdr_cbor = cbor_decode(my_frame_cbor)[0]
    st_hdr_cbor = cbor_decode(stored_frame_cbor)[0]
    my_alg = cbor_decode(my_hdr_cbor)[7][0]
    st_alg = cbor_decode(st_hdr_cbor)[7][0]
    my_dig = domain_digest(b"wvn-jframe-v1\x00", my_hdr_cbor, my_alg)
    st_dig = domain_digest(b"wvn-jframe-v1\x00", st_hdr_cbor, st_alg)
    if my_dig == st_dig:
        return "WON_IDEMPOTENT_RETRY"
    return "LOST_CLAIM_STAY_STANDBY" if is_claiming_standby else "ERR_WRITER_FENCED"


# ============================================================================
# 7. Complete Standalone Two-Pass 2050 Verifier (`verify_history_2050`)
# ============================================================================

def _seg_prefix(anc: str | None, desc: str | None) -> bool:
    if anc is None:
        return True
    if desc is None:
        return False
    a_segs = anc.split("/")
    d_segs = desc.split("/")
    return len(a_segs) <= len(d_segs) and d_segs[: len(a_segs)] == a_segs


def _allow_attenuates(parent_allow: list[str | None], child_allow: list[str | None]) -> bool:
    if not parent_allow:
        return not child_allow
    return all(any(_seg_prefix(pa, ca) for pa in parent_allow) for ca in child_allow)


def _deny_attenuates(parent_deny: list[str | None], child_deny: list[str | None]) -> bool:
    return all(any(_seg_prefix(cd, pd) for cd in child_deny) for pd in parent_deny)


def _is_prose_guard_path(path: str, driver_paths: set[str] | None = None) -> bool:
    segs = path.split("/")
    folded_segs = [simple_casefold_u17(seg) for seg in segs]
    base_f = folded_segs[-1]
    if not base_f.endswith(".md") or base_f == ".md" or base_f.endswith(".test.md"):
        return False
    if driver_paths and path in driver_paths:
        return False
    if any(PROSE_EXCLUDED_BASENAME_RE.match(fs) or fs in PROSE_EXCLUDED_SEGMENTS for fs in folded_segs):
        return False
    return True


BOOTSTRAP_POLICY_OBJ = [
    1, [0], 1, [], [], CborMap([]), CborMap([]),
    CborMap([("main", [False, False, 8, 4, 0, [0, 1, 2], False, False, [], [], []])]),
    CborMap([]), [], [],
]
BOOTSTRAP_POLICY_CBOR = cbor_encode(BOOTSTRAP_POLICY_OBJ)


def bootstrap_policy_digest(alg: int = 1) -> list:
    return domain_digest(b"wvn-policy-v1\x00", BOOTSTRAP_POLICY_CBOR, alg)


BOOTSTRAP_POLICY_ID = bootstrap_policy_digest(1)


_ROLE_NAME_TO_ID = {
    "GlobalAdmin": 0, "RepoAdmin": 1, "Lead": 2,
    "HumanReviewer": 3, "PolicyOwner": 4, "ReleaseOwner": 5,
}
_ASSURANCE_NAME_TO_ID = {"guided": 0, "protected": 1}
_BRANCH_TOML_KEYS = {
    "auto_enqueue", "auto_land", "max_batch_size", "max_parallel_lanes", "assurance",
    "approver_roles", "require_human_sponsor", "independent_sponsor_approval",
    "ready_checks", "landing_checks", "carry_forward", "approval_carry_forward",
}
_CHECK_TOML_KEYS = {
    "command", "command_argv", "platform", "assurance", "variants", "max_age_ms",
    "min_discovered_tests", "strict_inputs", "is_diff_relative", "git_bundle_base",
    "idempotent_hermetic_dup_safe", "scope_rules", "flake_retries", "drivers",
    "driver_paths", "check_spec_digest", "approved_env_fingerprints",
}
_REGEN_TOML_KEYS = {"tier", "check_id", "allowed_paths", "lock_format"}
_RELEASE_TOML_KEYS = {"source_branches", "build_check_id", "release_checks", "on_release_check_failure"}
_CONSUMER_TOML_KEYS = {"downstream_repo", "downstream_branch", "check_ids", "mode"}
_EXPORT_TOML_KEYS = {"glob", "mode"}
_TOP_POLICY_TOML_KEYS = {
    "policy_owners", "min_break_glass_owners", "slot_preserve_caches",
    "slot_local_projections", "checks", "regenerators", "branches",
    "releases", "release_tracks", "consumers", "export_rules",
} | _BRANCH_TOML_KEYS


def validate_check_spec_obj(cs_obj: Any) -> None:
    """Enforce every PS-WIRE-CHK-02 type & UTF-8 bound on 11-field CheckSpec."""
    if not (isinstance(cs_obj, list) and len(cs_obj) == 11 and _is_int(cs_obj[0]) and cs_obj[0] == 1):
        raise ValueError("CheckSpec must be 11-field array starting with int version 1")
    _, cid, argv, strict_in, is_diff, git_base, idem_safe, drvs, srules, min_t, retries = cs_obj
    validate_scoped_id(cid, "CheckSpec.check_id")
    if not (isinstance(argv, list) and 1 <= len(argv) <= 256):
        raise ValueError("CheckSpec.command_argv must have 1..256 entries")
    for a in argv:
        _req_utf8(a, 1, 4096, "CheckSpec.command_argv[i]")
    _req_bool(strict_in, "CheckSpec.strict_inputs")
    _req_bool(is_diff, "CheckSpec.is_diff_relative")
    _req_bool(git_base, "CheckSpec.git_bundle_base")
    _req_bool(idem_safe, "CheckSpec.idempotent_hermetic_dup_safe")
    if not isinstance(drvs, CborMap) or len(drvs.items) > 256:
        raise ValueError("CheckSpec.driver_blobs must be CborMap(<=256)")
    for dp, dv in drvs.items:
        validate_repo_path(dp)
        if not (isinstance(dv, list) and len(dv) == 2):
            raise ValueError("CheckSpec.driver_blobs value must be [Digest, bool]")
        dig_tuple(dv[0])
        _req_bool(dv[1], "CheckSpec.driver_blobs executable")
    if not (isinstance(srules, list) and len(srules) <= 1024):
        raise ValueError("CheckSpec.scope_rules must have <= 1024 entries")
    for sr in srules:
        _req_utf8(sr, 1, 1024, "CheckSpec.scope_rules[i]")
    if min_t is not None:
        _req_int(min_t, 0, (1 << 32) - 1, "CheckSpec.min_discovered_tests")
    _req_int(retries, 0, 8, "CheckSpec.flake_retries")


def validate_env_fp_obj(env_obj: Any) -> None:
    """Enforce every PS-WIRE-CHK-02 type & UTF-8 bound on 6-field EnvFingerprint."""
    if not (isinstance(env_obj, list) and len(env_obj) == 6 and _is_int(env_obj[0]) and env_obj[0] == 1):
        raise ValueError("EnvFingerprint must be 6-field array starting with int version 1")
    _, eargv, eblob, tool_d, box_d, fixs = env_obj
    if not (isinstance(eargv, list) and 1 <= len(eargv) <= 256):
        raise ValueError("EnvFingerprint.expanded_argv must have 1..256 entries")
    for a in eargv:
        _req_utf8(a, 1, 4096, "EnvFingerprint.expanded_argv[i]")
    if eblob is not None:
        dig_tuple(eblob)
    dig_tuple(tool_d)
    dig_tuple(box_d)
    if not (isinstance(fixs, list) and len(fixs) <= 64):
        raise ValueError("EnvFingerprint.fixture_digests must have <= 64 entries")
    for fx in fixs:
        if not (isinstance(fx, list) and len(fx) == 2):
            raise ValueError("EnvFingerprint.fixture_digests entry malformed")
        validate_segment_id(fx[0], "EnvFingerprint.fixture_digests.name")
        dig_tuple(fx[1])


def validate_salted_env_map(eb_obj: Any) -> dict[str, str]:
    """Enforce PS-WIRE-TREE-02 SaltedEnvMap schema and UTF-8 byte lengths."""
    if not (isinstance(eb_obj, list) and len(eb_obj) == 3 and _is_int(eb_obj[0]) and eb_obj[0] == 1 and isinstance(eb_obj[2], CborMap)):
        raise ValueError("malformed SaltedEnvMap")
    _req_bytes(eb_obj[1], 32, 32, "SaltedEnvMap.erase_salt")
    out: dict[str, str] = {}
    for ek, ev in eb_obj[2].items:
        _req_utf8(ek, 1, 256, "SaltedEnvMap key")
        _req_utf8(ev, 0, 4096, "SaltedEnvMap value")
        out[ek] = ev
    return out


def validate_artifact_descriptor(adesc: Any) -> None:
    """Enforce PS-WIRE-CHK-01 ArtifactDescriptor types, URI, meta keys & UTF-8 bounds."""
    if not (isinstance(adesc, list) and len(adesc) == 2 and _is_int(adesc[0]) and adesc[0] in (0, 1) and isinstance(adesc[1], list)):
        raise ValueError("malformed ArtifactDescriptor")
    if adesc[0] == 0:
        if len(adesc[1]) != 6:
            raise ValueError("InternalBlob ArtifactDescriptor must have 6 fields")
        abid, arid, achk, asz, ak_seg, ameta = adesc[1]
        dig_tuple(abid)
        dig_tuple(arid)
        _req_bool(achk, "ArtifactDescriptor.is_chunked")
        _req_int(asz, 0, M_SQL_MAX - 1, "ArtifactDescriptor.size_bytes")
        validate_segment_id(ak_seg, "ArtifactDescriptor.artifact_kind")
    else:
        if len(adesc[1]) != 4:
            raise ValueError("ExternalDigestUri ArtifactDescriptor must have 4 fields")
        uri, edig, ak_seg, ameta = adesc[1]
        _req_utf8(uri, 1, 4096, "ArtifactDescriptor.uri")
        dig_tuple(edig)
        validate_segment_id(ak_seg, "ArtifactDescriptor.artifact_kind")
    if not isinstance(ameta, CborMap) or len(ameta.items) > 256:
        raise ValueError("ArtifactDescriptor.meta must be CborMap")
    for mk, mv in ameta.items:
        validate_segment_id(mk, "ArtifactDescriptor.meta key")
        _req_utf8(mv, 0, 4096, "ArtifactDescriptor.meta value")


def validate_intent_prose(p_obj: Any) -> None:
    """Enforce PS-WIRE-TREE-02 IntentProse schema, array caps & UTF-8 byte lengths."""
    if not (isinstance(p_obj, list) and len(p_obj) == 6 and _is_int(p_obj[0]) and p_obj[0] == 1):
        raise ValueError("malformed salted IntentProse blob")
    _req_bytes(p_obj[1], 32, 32, "IntentProse.erase_salt")
    _req_utf8(p_obj[2], 1, 16_384, "IntentProse.goal")
    criteria, decisions, constraints = p_obj[3], p_obj[4], p_obj[5]
    if not (isinstance(criteria, list) and len(criteria) <= 128):
        raise ValueError("IntentProse.acceptance_criteria must be list(<=128)")
    for c_item in criteria:
        _req_utf8(c_item, 1, 4096, "IntentProse.acceptance_criteria[i]")
    if not (isinstance(decisions, list) and len(decisions) <= 64):
        raise ValueError("IntentProse.decisions must be list(<=64)")
    for d_item in decisions:
        if not (isinstance(d_item, list) and len(d_item) == 3):
            raise ValueError("IntentProse.decisions[i] must be 3-tuple [topic, chosen, rationale]")
        _req_utf8(d_item[0], 1, 512, "IntentProse.decision.topic")
        _req_utf8(d_item[1], 1, 4096, "IntentProse.decision.chosen")
        _req_utf8(d_item[2], 1, 8192, "IntentProse.decision.rationale")
    if not (isinstance(constraints, list) and len(constraints) <= 64):
        raise ValueError("IntentProse.constraints must be list(<=64)")
    for cn_item in constraints:
        _req_utf8(cn_item, 1, 4096, "IntentProse.constraints[i]")


def validate_job_origin_key(origin: Any) -> None:
    """Enforce PS-WIRE-LOG-04 JobOriginKey strict types & ranges."""
    if not (isinstance(origin, list) and len(origin) == 8):
        raise ValueError("JobOriginKey must have 8 fields")
    validate_segment_id(origin[0], "JobOriginKey.repo_id")
    _req_int(origin[1], 0, 3, "JobOriginKey.job_kind")
    validate_scoped_id(origin[2], "JobOriginKey.job_key")
    _req_int(origin[3], 1, M_SQL_MAX - 1, "JobOriginKey.attempt_id")
    validate_segment_id(origin[4], "JobOriginKey.runner_id")
    dig_tuple(origin[5])
    dig_tuple(origin[6])
    _req_int(origin[7], 1, M_SQL_MAX - 1, "JobOriginKey.writer_epoch")


def validate_queue_target(qt: Any) -> None:
    """Enforce PS-WIRE-CHK-03 11-field QueueTarget strict types."""
    if not (isinstance(qt, list) and len(qt) == 11):
        raise ValueError("QueueTarget must have 11 fields")
    validate_segment_id(qt[0], "QueueTarget.repo_id")
    validate_slash_id(qt[1], "QueueTarget.branch")
    validate_segment_id(qt[2], "QueueTarget.change_id")
    _req_int(qt[3], 1, M_SQL_MAX - 1, "QueueTarget.qadm_id")
    dig_tuple(qt[4])
    dig_tuple(qt[5])
    validate_scoped_id(qt[6], "QueueTarget.check_id")
    dig_tuple(qt[7])
    dig_tuple(qt[8])
    if qt[9] is not None:
        dig_tuple(qt[9])
    _req_int(qt[10], 1, M_SQL_MAX - 1, "QueueTarget.attempt_id")


def validate_job_lease_inputs(li: Any) -> None:
    """Enforce PS-WIRE-LOG-04 10-field JobLeaseInputs strict types."""
    if not (isinstance(li, list) and len(li) == 10):
        raise ValueError("JobLeaseInputs must have 10 fields")
    dig_tuple(li[0])
    if li[1] is not None:
        dig_tuple(li[1])
    dig_tuple(li[2])
    dig_tuple(li[3])
    dig_tuple(li[4])
    _req_bool(li[5], "JobLeaseInputs.effective_strict_inputs")
    _req_int(li[6], 0, M_SQL_MAX - 1, "JobLeaseInputs.taint_gen")
    if li[7] is not None:
        validate_queue_target(li[7])
    if li[8] is not None:
        dig_tuple(li[8])
    if li[9] is not None:
        dig_tuple(li[9])


def validate_policy_config_bounds(pol_obj: Any) -> None:
    """Enforce every PS-WIRE-POL-02 array length, type, and scalar range on 11-field PolicyConfig."""
    if not (isinstance(pol_obj, list) and len(pol_obj) == 11 and _is_int(pol_obj[0]) and pol_obj[0] == 1):
        raise ValueError("PolicyConfig must be an 11-element array starting with version 1")
    _, owners, mbg, sp_caches, sl_projs, chks_m, regs_m, brs_m, rels_m, cons_l, exp_l = pol_obj
    if not (isinstance(owners, list) and 1 <= len(owners) <= 6 and all(_is_int(r) and 0 <= r <= 5 for r in owners)):
        raise ValueError("PolicyConfig.policy_owners must contain 1..6 RoleIds in 0..5")
    if not (_is_int(mbg) and 1 <= mbg <= 64):
        raise ValueError("PolicyConfig.min_break_glass_owners must be in 1..64")
    for plist in (sp_caches, sl_projs):
        if not (isinstance(plist, list) and len(plist) <= 64):
            raise ValueError("PolicyConfig slot_preserve_caches/slot_local_projections > 64")
        for rp in plist:
            validate_repo_path(rp)
    if not (isinstance(chks_m, CborMap) and isinstance(regs_m, CborMap) and isinstance(brs_m, CborMap) and isinstance(rels_m, CborMap)):
        raise ValueError("PolicyConfig maps must be canonical CborMaps")
    chk_keys: set[str] = set()
    for cid, pce in chks_m.items:
        validate_scoped_id(cid, "checks key")
        if not (isinstance(pce, list) and len(pce) == 7):
            raise ValueError("PolicyCheckEntry must have 7 fields")
        cs_d, plat, assur, vars_l, envs_l, max_age, min_t = pce
        dig_tuple(cs_d)
        validate_segment_id(plat, "PolicyCheckEntry.platform")
        if not (_is_int(assur) and assur in (0, 1)):
            raise ValueError("PolicyCheckEntry.assurance must be 0 or 1")
        if not (isinstance(vars_l, list) and 1 <= len(vars_l) <= 64 and all(bool(validate_segment_id(v)) for v in vars_l)):
            raise ValueError("PolicyCheckEntry.variants must have 1..64 SegmentIds")
        if not (isinstance(envs_l, list) and 1 <= len(envs_l) <= 64):
            raise ValueError("PolicyCheckEntry.approved_env_fingerprints must have 1..64 Digests")
        for ed in envs_l:
            dig_tuple(ed)
        if max_age is not None and not (_is_int(max_age) and 1 <= max_age < M_SQL_MAX):
            raise ValueError("PolicyCheckEntry.max_age_ms invalid")
        if min_t is not None and not (_is_int(min_t) and 0 <= min_t < (1 << 32)):
            raise ValueError("PolicyCheckEntry.min_discovered_tests invalid")
        chk_keys.add(cid)
    reg_keys: set[str] = set()
    for rid, rge in regs_m.items:
        validate_scoped_id(rid, "regenerators key")
        if not (isinstance(rge, list) and len(rge) == 4):
            raise ValueError("RegeneratorEntry must have 4 fields")
        tier, rcid, apaths, lfmt = rge
        validate_scoped_id(rcid, "RegeneratorEntry.check_id")
        if not (_is_int(tier) and tier in (1, 2)) or rcid not in chk_keys:
            raise ValueError("RegeneratorEntry tier/check_id invalid")
        if not (isinstance(apaths, list) and 1 <= len(apaths) <= 64 and all(isinstance(g, str) and 1 <= len(g.encode("utf-8")) <= 512 for g in apaths)):
            raise ValueError("RegeneratorEntry.allowed_paths invalid")
        if lfmt is not None and not (_is_int(lfmt) and lfmt in (0, 1)):
            raise ValueError("RegeneratorEntry.lock_format invalid")
        reg_keys.add(rid)
    for bname, bpe in brs_m.items:
        validate_slash_id(bname, "branches key")
        if not (isinstance(bpe, list) and len(bpe) == 11):
            raise ValueError("BranchPolicyEntry must have 11 fields")
        aeq, aln, mbs, mpl, bass, aroles, req_hum, indep_sp, rchks, lchks, cfw = bpe
        if not (isinstance(aeq, bool) and isinstance(aln, bool) and isinstance(req_hum, bool) and isinstance(indep_sp, bool)):
            raise ValueError("BranchPolicyEntry bool field type mismatch")
        if not (_is_int(mbs) and 1 <= mbs <= 64 and _is_int(mpl) and 1 <= mpl <= 16 and _is_int(bass) and bass in (0, 1)):
            raise ValueError("BranchPolicyEntry numeric bounds invalid")
        if not (isinstance(aroles, list) and 1 <= len(aroles) <= 6 and all(_is_int(r) and 0 <= r <= 5 for r in aroles)):
            raise ValueError("BranchPolicyEntry.approver_roles must have 1..6 RoleIds in 0..5")
        if not (isinstance(rchks, list) and len(rchks) <= 128 and isinstance(lchks, list) and len(lchks) <= 128 and isinstance(cfw, list) and len(cfw) <= 32):
            raise ValueError("BranchPolicyEntry check/carry_forward list bounds invalid")
        for c_ref in list(rchks) + list(lchks):
            validate_scoped_id(c_ref, "branch check")
            if c_ref not in chk_keys:
                raise ValueError(f"branch {bname!r} references undefined check {c_ref!r}")
        for cf_ref in cfw:
            validate_scoped_id(cf_ref, "carry_forward")
            if cf_ref != "ast:markdown_docs_only" and cf_ref not in reg_keys:
                raise ValueError(f"branch {bname!r} carry_forward references unknown token {cf_ref!r}")
    for trk, rte in rels_m.items:
        validate_segment_id(trk, "releases key")
        if not (isinstance(rte, list) and len(rte) == 4):
            raise ValueError("ReleaseTrackEntry must have 4 fields")
        sbrs, bcid, rel_chks, on_fail = rte
        validate_scoped_id(bcid, "ReleaseTrackEntry.build_check_id")
        if not (isinstance(sbrs, list) and 1 <= len(sbrs) <= 32 and all(bool(validate_slash_id(sb)) for sb in sbrs)):
            raise ValueError("ReleaseTrackEntry.source_branches invalid")
        if bcid not in chk_keys or not (isinstance(rel_chks, list) and len(rel_chks) <= 128) or any(rc not in chk_keys for rc in rel_chks):
            raise ValueError("ReleaseTrackEntry check references invalid")
        if not (_is_int(on_fail) and on_fail in (0, 1)):
            raise ValueError("ReleaseTrackEntry.on_release_check_failure invalid")
    if not (isinstance(cons_l, list) and len(cons_l) <= 64):
        raise ValueError("PolicyConfig.consumers > 64")
    for ce in cons_l:
        if not (isinstance(ce, list) and len(ce) == 4):
            raise ValueError("consumers entry must have 4 fields")
        validate_segment_id(ce[0], "consumer downstream_repo")
        validate_slash_id(ce[1], "consumer downstream_branch")
        if not (isinstance(ce[2], list) and 1 <= len(ce[2]) <= 128 and all(bool(validate_scoped_id(x)) for x in ce[2])):
            raise ValueError("consumer check_ids invalid")
        if not (_is_int(ce[3]) and ce[3] in (0, 1)):
            raise ValueError("consumer mode invalid")
    if not (isinstance(exp_l, list) and len(exp_l) <= 256):
        raise ValueError("PolicyConfig.export_rules > 256")
    for ex in exp_l:
        if not (isinstance(ex, list) and len(ex) == 2 and isinstance(ex[0], str) and 1 <= len(ex[0].encode("utf-8")) <= 512 and _is_int(ex[1]) and ex[1] in (0, 1)):
            raise ValueError("export_rules entry invalid")


def validate_provenance_record(
    prov: Any,
    want_actor: str | None = None,
    want_sponsor: str | None = None,
    want_sponsor_kind: int | None = None,
    want_thread: str | None = None,
) -> None:
    if not (isinstance(prov, list) and len(prov) == 8):
        raise ValueError("ProvenanceRecord must have 8 fields")
    p_act, p_spk, p_sp, p_agt, p_mod, p_thr, p_lthr, p_tkey = prov
    validate_segment_id(p_act, "provenance.actor_id")
    if not (_is_int(p_spk) and p_spk in (0, 1)):
        raise ValueError("provenance.sponsor_kind invalid")
    validate_segment_id(p_sp, "provenance.sponsor_id")
    if p_agt is not None:
        validate_segment_id(p_agt, "provenance.agent_runtime")
    if p_mod is not None:
        validate_segment_id(p_mod, "provenance.model_id")
    validate_segment_id(p_thr, "provenance.thread_id")
    if p_lthr is not None:
        validate_segment_id(p_lthr, "provenance.lead_thread_id")
    if p_tkey is not None:
        validate_slash_id(p_tkey, "provenance.task_key")
    if want_actor is not None and p_act != want_actor:
        raise ValueError("provenance.actor_id disagrees with caller actor_id")
    if want_sponsor is not None and p_sp != want_sponsor:
        raise ValueError("provenance.sponsor_id disagrees with caller sponsor_id")
    if want_sponsor_kind is not None and p_spk != want_sponsor_kind:
        raise ValueError("provenance.sponsor_kind disagrees with enrolled sponsor")
    if want_thread is not None and p_thr != want_thread:
        raise ValueError("provenance.thread_id disagrees with capability token thread_id")


def is_monotone_single_policy_tightening(b_pol: list, c_pol: list) -> bool:
    """PS-MUT-LAND-01(e): True iff c_pol differs from b_pol solely by (i) adding one check to one branch
    (optionally defining that one new check in `checks` with all existing `checks` unchanged), or
    (ii) tightening one existing check's `max_age_ms` (`None -> Some(t)` or `Some(t_old) -> Some(t_new < t_old)`)."""
    if [b_pol[0], b_pol[1], b_pol[2], b_pol[3], b_pol[4], b_pol[6], b_pol[8], b_pol[9], b_pol[10]] != [
        c_pol[0], c_pol[1], c_pol[2], c_pol[3], c_pol[4], c_pol[6], c_pol[8], c_pol[9], c_pol[10]
    ]:
        return False
    b_chks = dict(b_pol[5].items)
    c_chks = dict(c_pol[5].items)
    b_brs = dict(b_pol[7].items)
    c_brs = dict(c_pol[7].items)
    if set(b_brs.keys()) != set(c_brs.keys()) or not set(b_chks.keys()).issubset(set(c_chks.keys())):
        return False
    added_chk_defs = set(c_chks.keys()) - set(b_chks.keys())
    if len(added_chk_defs) > 1:
        return False

    # Case (ii): branches identical, zero added check defs, exactly one existing check tightened max_age_ms
    if b_brs == c_brs and not added_chk_defs:
        changed_chks = [k for k in b_chks if b_chks[k] != c_chks[k]]
        if len(changed_chks) != 1:
            return False
        k = changed_chks[0]
        bo, co = b_chks[k], c_chks[k]
        if bo[:5] != co[:5] or bo[6] != co[6] or co[5] is None:
            return False
        return bo[5] is None or (isinstance(co[5], int) and co[5] < bo[5])

    # Case (i): all existing check definitions unchanged, exactly one branch adds one check_id to ready/landing
    if any(b_chks[k] != c_chks[k] for k in b_chks):
        return False
    changed_brs = [b for b in b_brs if b_brs[b] != c_brs[b]]
    if len(changed_brs) != 1:
        return False
    bb, cb = b_brs[changed_brs[0]], c_brs[changed_brs[0]]
    if bb[:8] != cb[:8] or bb[10] != cb[10]:
        return False
    b_r, c_r = list(bb[8]), list(cb[8])
    b_l, c_l = list(bb[9]), list(cb[9])
    # Existing lists must be preserved as subsequences/subsets with only 1 new check_id added
    if not set(b_r).issubset(set(c_r)) or not set(b_l).issubset(set(c_l)):
        return False
    if len(c_r) < len(b_r) or len(c_l) < len(b_l):
        return False
    added_ids = (set(c_r) - set(b_r)) | (set(c_l) - set(b_l))
    if len(added_ids) != 1 or len(c_r) - len(b_r) > 1 or len(c_l) - len(b_l) > 1:
        return False
    new_cid = next(iter(added_ids))
    if new_cid not in c_chks:
        return False
    if added_chk_defs and added_chk_defs != {new_cid}:
        return False
    return True


def verify_token_chain_2050(
    chain: list[list],
    opened_path_rules: list[list],
    scope_repo: str,
    repo_seeds: dict[str, bytes],
    repo_alg: int,
    issuer_keys: dict[tuple[int, bytes], tuple[str, list]],
    revoked_keys: set[tuple[int, bytes]],
    revoked_issuers: set[str],
    revoked_principals: set[str],
    revoked_tokens: set[bytes],
    now_ms: int,
    work_dir: Path,
    *,
    required_verb_bit: int | None = None,
    seen_presented_tokens: dict[bytes, bytes] | None = None,
    principal_kind: dict[str, int] | None = None,
    principal_sponsor: dict[str, str] | None = None,
    reserved_entity_ids: set[str] | None = None,
) -> dict[str, Any]:
    if not (isinstance(chain, list) and 1 <= len(chain) <= 9):
        raise ValueError("SignedTokenChain must have 1..9 tokens")
    if not (isinstance(opened_path_rules, list) and len(opened_path_rules) == len(chain)):
        raise ValueError("opened_path_rules must align 1-to-1 with SignedTokenChain")
    seen_ids: list[bytes] = []
    chain_actors: list[str] = []
    chain_holder_keys: list[tuple[int, bytes]] = []
    root_issuer_key: tuple[int, bytes] | None = None
    root_issuer_id: str | None = None
    parent: dict[str, Any] | None = None
    prev_allow: list[str | None] | None = None
    prev_deny: list[str | None] | None = None

    for idx, (signed_tok, rule_pair) in enumerate(zip(chain, opened_path_rules)):
        if not (isinstance(rule_pair, list) and len(rule_pair) == 2):
            raise ValueError("opened_path_rules item must be [allow_write_paths, deny_write_paths]")
        allow_p, deny_p = rule_pair
        if not (isinstance(allow_p, list) and len(allow_p) <= 256 and isinstance(deny_p, list) and len(deny_p) <= 256):
            raise ValueError("opened_path_rules PathRuleSet bounds violation")
        for rp_list in (allow_p, deny_p):
            if None in rp_list and rp_list != [None]:
                raise ValueError("PathRuleSet root None must be singleton [None]")
            for rp_item in rp_list:
                if rp_item is not None:
                    validate_repo_path(rp_item)
        if not (isinstance(signed_tok, list) and len(signed_tok) == 2 and type(signed_tok[0]) is bytes):
            raise ValueError("malformed SignedCapabilityToken")
        claims_cbor, sig = signed_tok
        claims = cbor_decode(claims_cbor)
        if not (isinstance(claims, list) and len(claims) == 14):
            raise ValueError("TokenClaims v0.25 must have 14 fields (per-repo repo_grant_commitments)")
        (
            v, tid, ancestors, iss_kid, holder_key, actor_id, sp_kind, sp_id,
            agt_rt, thr_id, repo_commits, verbs, iat, exp,
        ) = claims
        _req_int(v, 1, 1, "TokenClaims.version")
        _req_int(sp_kind, 0, 1, "TokenClaims.sponsor_kind")
        _req_int(iat, 0, M_SQL_MAX - 1, "TokenClaims.issued_at_ms")
        _req_int(exp, 0, M_SQL_MAX - 1, "TokenClaims.expires_at_ms")
        validate_segment_id(actor_id, "TokenClaims.actor_id")
        validate_segment_id(sp_id, "TokenClaims.sponsor_id")
        validate_segment_id(thr_id, "TokenClaims.thread_id")
        if agt_rt is not None:
            validate_segment_id(agt_rt, "TokenClaims.agent_runtime")
        if actor_id != sp_id:
            if principal_kind is not None and actor_id in principal_kind:
                if principal_kind[actor_id] in (0, 1) or (principal_sponsor is not None and principal_sponsor.get(actor_id) != sp_id):
                    raise ValueError(f"ERR_PRINCIPAL_IMPERSONATION: delegated token names enrolled principal {actor_id!r}")
            elif reserved_entity_ids is not None and actor_id in reserved_entity_ids:
                raise ValueError(f"ERR_PRINCIPAL_IMPERSONATION: delegated token names reserved entity ID {actor_id!r}")
        if parent is not None and actor_id == sp_id and parent["actor_id"] != sp_id:
            raise ValueError(f"ERR_PRINCIPAL_IMPERSONATION: agent child token cannot revert actor_id to sponsor {sp_id!r}")
        if not (isinstance(tid, bytes) and len(tid) == 16) or not isinstance(ancestors, list) or len(ancestors) > 8:
            raise ValueError("invalid capability token header/id")
        if not _is_int(verbs) or verbs < 0 or (verbs >> 11) != 0 or not (iat <= now_ms < exp) or not (isinstance(repo_commits, list) and 1 <= len(repo_commits) <= 64):
            raise ValueError("invalid capability token verbs/window/repo_grant_commitments")
        enc_rc = [cbor_encode(rc) for rc in repo_commits]
        if any(enc_rc[j] >= enc_rc[j + 1] for j in range(len(enc_rc) - 1)):
            raise ValueError("TokenClaims.repo_grant_commitments must be strictly ascending canonical Digests")
        rc_set = {dig_tuple(rc) for rc in repo_commits}

        holder_pair: tuple[tuple[int, bytes], list] | None = None
        if holder_key is not None:
            hk_id, hk_vk = holder_key
            hkt = dig_tuple(hk_id)
            if domain_digest(b"wvn-pubkey-v1\x00", cbor_encode(hk_vk), hkt[0]) != hk_id:
                raise ValueError("TokenClaims.holder_key KeyId mismatch")
            if hkt in revoked_keys:
                raise ValueError("TokenClaims.holder_key is revoked")
            holder_pair = (hkt, hk_vk)
            chain_holder_keys.append(hkt)

        ik = dig_tuple(iss_kid)
        if ik in revoked_keys or sp_id in revoked_principals or actor_id in revoked_principals:
            raise ValueError("revoked token signer key, sponsor, or actor")
        chain_actors.append(actor_id)
        if idx == 0:
            if ik not in issuer_keys:
                raise ValueError("root token must be signed by enrolled TokenIssuer key")
            iss_id, ivk = issuer_keys[ik]
            if iss_id in revoked_issuers:
                raise ValueError("revoked TokenIssuer")
            root_issuer_key = ik
            root_issuer_id = iss_id
        else:
            assert parent is not None
            if ik in issuer_keys:
                iss_id, ivk = issuer_keys[ik]
                if iss_id in revoked_issuers:
                    raise ValueError("revoked TokenIssuer")
            elif parent["holder_pair"] is not None and parent["holder_pair"][0] == ik:
                ivk = parent["holder_pair"][1]
            else:
                raise ValueError("delegated child token signer neither enrolled TokenIssuer nor parent holder_key")

        for aid in [tid] + list(ancestors):
            if not isinstance(aid, bytes) or len(aid) != 16 or aid in revoked_tokens:
                raise ValueError("token or ancestor token revoked (PS-WIRE-TOK-01 ancestor_token_ids cascade)")
        pqc_verify(ivk, b"wvn-cap-token-v1\x00", claims_cbor, sig, work_dir)
        if seen_presented_tokens is not None:
            prev_claims_cbor = seen_presented_tokens.get(tid)
            if prev_claims_cbor is not None and prev_claims_cbor != claims_cbor:
                raise ValueError("conflicting TokenClaims presented under identical token_id")
            seen_presented_tokens[tid] = claims_cbor

        if list(ancestors) != seen_ids:
            raise ValueError("SignedTokenChain ancestor_token_ids mismatch")
        root_tid = seen_ids[0] if seen_ids else tid
        want_commit = compute_tok_repo_grant_commit(scope_repo, root_tid, allow_p, deny_p, repo_seeds, repo_alg)
        if dig_tuple(want_commit) not in rc_set:
            raise ValueError("token lacks matching keyed-PRF repo_grant_commitment for (scope_repo, allow_paths, deny_paths)")

        if parent is not None:
            p_claims = parent["claims"]
            if sp_id != parent["sponsor_id"] or sp_kind != p_claims[6]:
                raise ValueError("delegated token changed sponsor")
            if (verbs & ~p_claims[11]) != 0:
                raise ValueError("delegated token widened verbs_mask")
            assert prev_allow is not None and prev_deny is not None
            if not _allow_attenuates(prev_allow, allow_p):
                raise ValueError("delegated token widened allow_write_paths on scope_repo")
            if not _deny_attenuates(prev_deny, deny_p):
                raise ValueError("delegated token narrowed deny_write_paths on scope_repo")
            if iat < p_claims[12] or exp > p_claims[13]:
                raise ValueError("delegated token widened validity window")

        seen_ids.append(tid)
        prev_allow = allow_p
        prev_deny = deny_p
        parent = {
            "root_token_id": seen_ids[0],
            "token_id": tid,
            "chain_token_ids": list(seen_ids),
            "chain_actors": list(chain_actors),
            "chain_holder_keys": list(chain_holder_keys),
            "root_issuer_key": root_issuer_key,
            "root_issuer_id": root_issuer_id,
            "actor_id": actor_id,
            "sponsor_id": sp_id,
            "sponsor_kind": sp_kind,
            "thread_id": thr_id,
            "repo_commits": rc_set,
            "verbs": verbs,
            "allow_paths": allow_p,
            "deny_paths": deny_p,
            "holder_pair": holder_pair,
            "claims": claims,
        }
    assert parent is not None
    if required_verb_bit is not None and ((parent["verbs"] >> required_verb_bit) & 1) == 0:
        raise ValueError(f"token lacks required verb bit {required_verb_bit}")
    return parent


def _reject_toml_1_1_only(text: str) -> None:
    """Reject TOML 1.1-only syntax so Python 3.11-3.15+ agree 100% on strict TOML 1.0.0."""
    i = 0
    n = len(text)
    stack: list[str] = []  # tracks nested '{' (inline table) and '[' (array)
    while i < n:
        ch = text[i]
        if ch == "#":
            if stack and stack[-1] == "{":
                raise ValueError("ERR_POLICY_TOML_INVALID: TOML 1.0.0 forbids comments/newlines directly inside inline tables")
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if text.startswith('"""', i):
            i += 3
            while i < n:
                if text[i] == "\\":
                    if i + 1 < n and text[i + 1] in ("e", "x"):
                        raise ValueError("ERR_POLICY_TOML_INVALID: TOML 1.0.0 forbids \\e and \\x escapes")
                    i += 2
                    continue
                if text.startswith('"""', i):
                    i += 3
                    while i < n and text[i] == '"':
                        i += 1
                    break
                i += 1
            continue
        if text.startswith("'''", i):
            i += 3
            j = text.find("'''", i)
            if j < 0:
                return
            i = j + 3
            while i < n and text[i] == "'":
                i += 1
            continue
        if ch == '"':
            i += 1
            while i < n:
                if text[i] == "\\":
                    if i + 1 < n and text[i + 1] in ("e", "x"):
                        raise ValueError("ERR_POLICY_TOML_INVALID: TOML 1.0.0 forbids \\e and \\x escapes")
                    i += 2
                    continue
                if text[i] == '"':
                    i += 1
                    break
                if text[i] in ("\n", "\r"):
                    raise ValueError("ERR_POLICY_TOML_INVALID: newline inside basic string")
                i += 1
            continue
        if ch == "'":
            i += 1
            while i < n:
                if text[i] == "'":
                    i += 1
                    break
                if text[i] in ("\n", "\r"):
                    raise ValueError("ERR_POLICY_TOML_INVALID: newline inside literal string")
                i += 1
            continue
        if ch == "{":
            stack.append("{")
            i += 1
            continue
        if ch == "}":
            if stack and stack[-1] == "{":
                stack.pop()
            i += 1
            continue
        if ch == "[":
            stack.append("[")
            i += 1
            continue
        if ch == "]":
            if stack and stack[-1] == "[":
                stack.pop()
            i += 1
            continue
        if ch == ":" and i >= 2 and text[i - 2 : i].isdigit() and i + 2 < n and text[i + 1 : i + 3].isdigit():
            # Unquoted HH:MM outside strings/comments: in TOML 1.0.0 only valid as timezone offset (+HH:MM/-HH:MM) or followed by :SS!
            prev_c = text[i - 3] if i >= 3 else ""
            if prev_c not in ("+", "-", ":"):
                if not (i + 5 < n and text[i + 3] == ":" and text[i + 4 : i + 6].isdigit()):
                    raise ValueError("ERR_POLICY_TOML_INVALID: TOML 1.0.0 requires seconds (:SS) in time literals")
        if stack and stack[-1] == "{":
            if ch in ("\n", "\r"):
                raise ValueError("ERR_POLICY_TOML_INVALID: TOML 1.0.0 forbids newlines inside inline tables")
            if ch == ",":
                k = i + 1
                while k < n and text[k] in (" ", "\t"):
                    k += 1
                if k < n and text[k] == "}":
                    raise ValueError("ERR_POLICY_TOML_INVALID: TOML 1.0.0 forbids trailing comma inside inline tables")
        i += 1


def verify_history_2050(
    genesis_anchor: list,
    filtered_frames: list[list],
    pack_bytes_by_key: dict[str, bytes],
    filter_repo: str | None,
    work_dir: Path,
    *,
    expected_tip_digest: list | None = None,
    enforce_pack_ulid_epoch: bool = True,
    exact_pack_set: bool = True,
) -> dict[str, Any]:
    """Two-pass parser-free 2050 fold & complete cryptographic audit of raw store or filtered bundle."""
    if not filtered_frames:
        raise ValueError("empty frame sequence")

    # ------------------------------------------------------------------------
    # Pass 1: Pre-scan CreateRepository seeds/algs & chronological retirement
    # ------------------------------------------------------------------------
    repo_seeds: dict[str, bytes] = {}
    repo_hash_algs: dict[str, int] = {}
    retired_at_ordinal: dict[str, tuple[int, bool]] = {}  # pkey -> (ord_i, is_redaction)
    retired_refs_raw: dict[str, tuple[int, str, int, int, list]] = {}
    retired_refs_log: list[list] = []
    redacted_at_ordinal: dict[tuple[str, bytes], int] = {}
    all_redacted_ever_by_repo: dict[str, set[bytes]] = {}
    cataloged_metas_by_key: dict[str, list] = {}

    for ord_i, item in enumerate(filtered_frames):
        if len(cbor_encode(item)) > MAX_JOURNAL_FRAME_BYTES:
            raise ValueError("ERR_JOURNAL_FRAME_TOO_LARGE: frame exceeds 16 MiB cap")
        for sl in item[3]:
            if sl[0] == 0 and isinstance(sl[1], list) and len(sl[1]) == 3:
                srepo, tag, body = sl[1]
                if tag == 2:
                    cmd_cbor = body[0][0]
                    if len(cmd_cbor) > MAX_CMD_CBOR_BYTES:
                        raise ValueError("ERR_CMD_ENVELOPE_TOO_LARGE")
                    cmd = cbor_decode(cmd_cbor)
                    rid, halg, rseed = cmd[6][1]
                    validate_segment_id(rid, "CreateRepository.repo_id")
                    if not (_is_int(halg) and halg in HASH_WIDTHS) or not (isinstance(rseed, bytes) and len(rseed) == 32) or rid in repo_seeds:
                        raise ValueError("invalid or duplicate CreateRepository")
                    repo_seeds[rid] = rseed
                    repo_hash_algs[rid] = halg
                elif tag == 10 and (filter_repo is None or srepo == filter_repo):
                    for pm in body[7]:
                        cataloged_metas_by_key.setdefault(pm[0], pm)
                elif tag == 14 and (filter_repo is None or srepo == filter_repo):
                    for pm in body[5]:
                        cataloged_metas_by_key.setdefault(pm[0], pm)
                elif tag == 20 and (filter_repo is None or srepo == filter_repo):
                    tmids, reps, rrefs, _, _ = body
                    for pm in reps:
                        cataloged_metas_by_key.setdefault(pm[0], pm)
                    for rr in rrefs:
                        rr_repo, rr_pkey, rr_pkind, rr_palg, rr_wdig = validate_retired_pack_ref(rr)
                        if rr_repo != srepo or rr_pkey in retired_refs_raw:
                            raise ValueError("duplicate or cross-repo RetiredPackRef in RedactContent")
                        retired_at_ordinal[rr_pkey] = (ord_i, True)
                        retired_refs_raw[rr_pkey] = (ord_i, rr_repo, rr_pkind, rr_palg, rr_wdig)
                        retired_refs_log.append(rr)
                    for tm in tmids:
                        redacted_at_ordinal.setdefault((srepo, tm[1]), ord_i)
                        all_redacted_ever_by_repo.setdefault(srepo, set()).add(tm[1])
                elif tag == 21 and srepo is not None and (filter_repo is None or srepo == filter_repo):
                    for pm in body[4]:
                        cataloged_metas_by_key.setdefault(pm[0], pm)
                    if body[0] == "sys.packs":
                        for rr in body[5]:
                            rr_repo, rr_pkey, rr_pkind, rr_palg, rr_wdig = validate_retired_pack_ref(rr)
                            if rr_repo != srepo or rr_pkey in retired_refs_raw:
                                raise ValueError("duplicate or cross-repo RetiredPackRef in ConsolidatePacks")
                            retired_at_ordinal[rr_pkey] = (ord_i, False)
                            retired_refs_raw[rr_pkey] = (ord_i, rr_repo, rr_pkind, rr_palg, rr_wdig)
                            retired_refs_log.append(rr)
    if filter_repo is not None and filter_repo not in repo_seeds:
        raise ValueError(f"filtered bundle for {filter_repo!r} omitted its CreateRepository entry")

    # Parse all surviving physical packs (and inspect any unreferenced/draining on-disk store packs)
    surviving_dicts: dict[str, dict[bytes, bytes]] = {}
    for pkey, praw in pack_bytes_by_key.items():
        if pkey in retired_at_ordinal:
            _, is_red = retired_at_ordinal[pkey]
            if exact_pack_set or is_red:
                raise ValueError(f"retired pack {pkey} still physically present in store/bundle")
        if pkey.endswith(".wdpack") and len(praw) >= 64 and praw[-64:-56] == b"WVNPACK1":
            parts = pkey.split("/")
            if len(parts) >= 4:
                rname = parts[1]
                fk, fv, falg, _, fcnt, foff, flen = struct.unpack("<BBBBIQQ", praw[-56:-32])
                id_w = HASH_WIDTHS.get(falg, 32)
                widx = praw[foff : foff + flen]
                rec_base = 1024 + fcnt * id_w
                for i in range(fcnt):
                    off, clen, ulen, kind = struct.unpack("<QIIB", widx[rec_base + 17 * i : rec_base + 17 * (i + 1)])
                    if kind == 5 and praw[off : off + 3] == bytes([1, 0, 5]):
                        mid = widx[1024 + i * id_w : 1024 + (i + 1) * id_w]
                        surviving_dicts.setdefault(rname, {})[mid] = praw[off + 3 : off + clen]

    parsed_surviving_packs: dict[str, dict[tuple[bytes, int], bytes]] = {}
    surviving_members_by_repo: dict[str, dict[tuple[bytes, int], tuple[bytes, str]]] = {}
    for pkey, praw in pack_bytes_by_key.items():
        if pkey in cataloged_metas_by_key and pkey not in retired_at_ordinal:
            pm = cataloged_metas_by_key[pkey]
            parsed_p = parse_and_verify_pack(praw, pm, surviving_dicts.get(pm[1], {}), enforce_key_format=True)
            parsed_surviving_packs[pkey] = parsed_p
            rmap = surviving_members_by_repo.setdefault(pm[1], {})
            for mk, mv in parsed_p.items():
                rmap[mk] = (mv, pkey)
        elif not exact_pack_set:
            # Unreferenced < 24h staging upload or ConsolidatePacks draining pack on disk:
            # verify structural footer/.widx and ensure it holds ZERO redacted digests!
            if len(praw) < 64 or praw[-64:-56] != b"WVNPACK1" or blake3_xof(praw[:-64], 32) != praw[-32:]:
                raise ValueError(f"corrupt unreferenced/draining pack on disk: {pkey}")
            fk, fv, falg, fres, fcnt, foff, flen = struct.unpack("<BBBBIQQ", praw[-56:-32])
            mset_extra = parse_raw_widx_directory(praw[foff : foff + flen], fk, falg, fcnt)
            parts = pkey.split("/")
            rname = parts[1] if len(parts) >= 4 else ""
            red_set = all_redacted_ever_by_repo.get(rname, set())
            if any(m in red_set for (m, _) in mset_extra):
                raise ValueError(f"ERR_UNPURGED_REDACTED_PACK: pack {pkey} on disk contains redacted digest")

    # Resolve RetiredWidx (kind = 16) frames for every RetiredPackRef!
    retired_stamps_by_key: dict[str, tuple[int, str, int, int, list, set[tuple[bytes, int]]]] = {}
    for pkey, (r_ord, rr_repo, rr_pkind, rr_palg, rr_wdig) in retired_refs_raw.items():
        apm_cat = cataloged_metas_by_key.get(pkey)
        if apm_cat is not None and (rr_repo, rr_pkind, rr_palg, rr_wdig) != (apm_cat[1], apm_cat[4], apm_cat[5], apm_cat[3]):
            raise ValueError(f"RetiredPackRef widx_digest disagrees with cataloged pack metadata for {pkey}")
        rmap = surviving_members_by_repo.get(rr_repo, {})
        if (rr_wdig[1], 16) not in rmap:
            raise ValueError(f"missing RetiredWidx (kind=16) frame for retired pack {pkey}")
        raw_widx = rmap[(rr_wdig[1], 16)][0]
        if domain_digest(b"wvn-widx-v1\x00", raw_widx, rr_palg) != rr_wdig:
            raise ValueError(f"RetiredWidx digest mismatch for {pkey}")
        mset = parse_raw_widx_directory(raw_widx, rr_pkind, rr_palg)
        w_off, w_len = widx_payload_offset_and_len(raw_widx, rr_palg)
        if apm_cat is not None and (len(mset), apm_cat[6], apm_cat[8], apm_cat[9]) != (apm_cat[7], w_off + w_len + 64, w_off, w_len):
            raise ValueError(f"RetiredWidx size/offset/entry_count mismatch for {pkey}")
        retired_stamps_by_key[pkey] = (r_ord, rr_repo, rr_pkind, rr_palg, rr_wdig, mset, w_off, w_len)

    # ------------------------------------------------------------------------
    # Pass 2: Full Cryptographic Fold & Content/Evidence/Policy Verification
    # ------------------------------------------------------------------------
    keys: dict[tuple[int, bytes], list] = {}
    principal_keys: dict[str, set[tuple[int, bytes]]] = {}
    principal_kind: dict[str, int] = {}
    principal_sponsor: dict[str, str] = {}
    issuer_keys: dict[str, set[tuple[int, bytes]]] = {}
    runner_keys: dict[str, set[tuple[int, bytes]]] = {}
    runner_info: dict[str, tuple[str, int]] = {}
    node_keys: dict[str, set[tuple[int, bytes]]] = {}
    roles: dict[tuple[str | None, str], set[int]] = {}
    runner_repos: dict[str, set[str]] = {}
    revoked_keys: set[tuple[int, bytes]] = set()
    revoked_principals: set[str] = set()
    revoked_runners: set[str] = set()
    revoked_tokens: set[bytes] = set()
    revoked_issuers: set[str] = set()
    revoked_nodes: set[str] = set()

    repos: set[str] = set()
    seen_global_ids: set[str] = set()
    seen_presented_tokens: dict[bytes, bytes] = {}
    seen_landing_group_ord: dict[str, int] = {}
    seen_landing_group_repos: dict[str, set[str]] = {}
    seen_release_ids: set[str] = set()
    seen_pack_ulids: set[str] = set()
    active_packs: dict[str, dict[str, list]] = {}
    live_redacted_by_repo: dict[str, set[bytes]] = {}
    redacted_log: list[list] = []
    frame_digests: list[list] = []
    idem_table: dict[tuple[str | None, str, str], tuple[int, bytes]] = {}

    changes: dict[tuple[str, str], dict[str, Any]] = {}
    revisions: dict[tuple[str, bytes], dict[str, Any]] = {}
    approvals: dict[tuple[str, str, str], dict[str, Any]] = {}
    logged_approvals: dict[tuple[str, str, str, bytes], tuple[int, int]] = {}
    dispatched_jobs: dict[tuple[str, int, str, int], dict[str, Any]] = {}
    external_op_attempts: dict[tuple[str, bytes], list[tuple[int, str, int]]] = {}
    settled_attempts: set[tuple[str, int, str, int]] = set()
    settlements: dict[tuple[str, bytes], dict[str, Any]] = {}
    receipts: dict[tuple[str, bytes], dict[str, Any]] = {}
    scope_quals: dict[tuple[str, str, bytes, str, int], dict[str, Any]] = {}
    repo_taint_epoch: dict[str, int] = {}
    scope_taint_gen: dict[tuple[str, bytes], int] = {}
    queue_entries: dict[tuple[str, str, str], dict[str, Any]] = {}  # (repo, branch, change_id) -> queue rec
    auto_enq_blocked: set[tuple[str, str, str]] = set()  # (repo, branch, change_id) withdrawn/evicted; blocks WriterAutonomous Enqueue until caller Enqueue/PublishRevision
    constrained_auto_enq_blocked: set[tuple[str, str, str]] = set()  # (repo, branch, change_id) last queued with depends_on_change or CoLandGroupSpec; blocks solo auto_enqueue across PublishRevision fixes until caller unconstrained solo Enqueue or CommitLanding
    landed_co_land_groups: set[str] = set()
    next_qadm_id_by_repo: dict[str, int] = {}
    branch_tips: dict[tuple[str, str], list | None] = {}
    branch_policies: dict[tuple[str, str], list] = {}
    repo_primary_branch: dict[str, str] = {}
    verified_chunk_manifests: set[tuple[str, bytes, tuple[tuple[bytes, int], ...]]] = set()
    cur_ord_idx = 0
    landed_on_branch: dict[tuple[str, str], set[bytes]] = {}
    dep_landed_on_branch: dict[tuple[str, str], set[bytes]] = {}
    landed_chgs_on_branch: dict[tuple[str, str], set[str]] = {}
    landed_seq_on_branch: dict[tuple[str, str], list[bytes]] = {}
    all_landed_in_repo: dict[tuple[str, set[bytes]]] = {}  # type: ignore[misc]
    all_landed_in_repo = {}
    releases: dict[tuple[str, str], dict[str, Any]] = {}
    sequences: dict[tuple[str, str], int] = {}
    irreversible_states: dict[tuple, list] = {}
    linked_external_ops_by_repo: dict[str, set[bytes]] = {}
    cached_bundle_plan_counts: dict[tuple[str, str] | tuple[str], tuple[int, int, int]] = {}

    prev_fdig: list | None = None
    cur_epoch = 1
    epoch_owner: dict[int, str] = {}
    prev_clock = 0
    prev_big_jump = False
    prev_withheld_count = 0

    def _reserved_entity_ids_now() -> set[str]:
        return {eid for eid in seen_global_ids if principal_kind.get(eid) != 2}

    def reg_key(kid: list, vk: list) -> tuple[int, bytes]:
        kt = dig_tuple(kid)
        if domain_digest(b"wvn-pubkey-v1\x00", cbor_encode(vk), kt[0]) != kid or kt in keys:
            raise ValueError("KeyId mismatch or duplicate KeyId incarnation")
        keys[kt] = vk
        return kt

    def effective_roles(repo_id: str | None, pid: str) -> set[int]:
        ga = roles.get((None, pid), set()) & {0}
        if repo_id is None:
            return set(ga)
        return set(ga) | set(roles.get((repo_id, pid), set()))

    def live_global_admins() -> set[str]:
        out = set()
        for (sr, pid), rset in roles.items():
            if sr is None and 0 in rset and pid not in revoked_principals:
                if any(k not in revoked_keys for k in principal_keys.get(pid, set())):
                    out.add(pid)
        return out

    def check_idem_and_req_hash(srepo: str | None, tag: int, body: list, actor: str, idem_k: str, rhash: list) -> None:
        rt = dig_tuple(rhash)
        want_alg = repo_hash_algs.get(srepo, 1) if srepo is not None else rt[0]
        if rt[0] != want_alg:
            raise ValueError("req_hash HashAlg disagrees with repository default_hash_alg")
        pre_obj = logged_request_preimage(srepo, tag, body)
        want_rh = domain_digest(b"wvn-req-v1\x00", cbor_encode(pre_obj), want_alg)
        if rhash != want_rh:
            raise ValueError(f"LoggedRequestPreimage req_hash mismatch on tag {tag}")
        ik = (srepo, actor, idem_k)
        if ik in idem_table:
            raise ValueError(f"duplicate idempotency key in committed log: {ik}")
        idem_table[ik] = rt

    def check_admin_cmd(
        signed_cmd: list,
        expected_tag: int,
        frame_epoch: int,
        frame_clock: int,
        srepo_for_idem: str | None,
        allow_repo_admin: str | None = None,
        self_owner: tuple[int, str] | None = None,
        *,
        record_idem: bool = True,
    ) -> tuple[str, list]:
        cmd_cbor, sk_id, sig = signed_cmd
        if len(cmd_cbor) > MAX_CMD_CBOR_BYTES:
            raise ValueError("ERR_CMD_ENVELOPE_TOO_LARGE")
        sk = dig_tuple(sk_id)
        if sk in revoked_keys or sk not in keys:
            raise ValueError("SignedRootOperatorCommand signed by unknown or revoked key")
        pqc_verify(keys[sk], b"wvn-op-sign-v1\x00", cmd_cbor, sig, work_dir)
        cmd = cbor_decode(cmd_cbor)
        if not (isinstance(cmd, list) and len(cmd) == 7 and isinstance(cmd[6], list) and len(cmd[6]) == 2):
            raise ValueError("malformed RootOperatorCommand")
        v, wep, sponsor_id, idem_k, iat, exp, (ctag, cbody) = cmd
        validate_segment_id(sponsor_id, "RootOperatorCommand.admin_sponsor_id")
        _req_utf8(idem_k, 1, 256, "RootOperatorCommand.idem_key")
        _req_int(v, 1, 1, "RootOperatorCommand.version")
        _req_int(wep, 1, M_SQL_MAX - 1, "RootOperatorCommand.writer_epoch")
        _req_int(iat, 0, M_SQL_MAX - 1, "RootOperatorCommand.issued_at_ms")
        _req_int(exp, 0, M_SQL_MAX - 1, "RootOperatorCommand.expires_at_ms")
        _req_int(ctag, 2, 20, "RootOperatorCommand.cmd_tag")
        if ctag != expected_tag or wep != frame_epoch or not (iat <= frame_clock < exp):
            raise ValueError("RootOperatorCommand version/tag/epoch/window mismatch")
        if record_idem:
            ik = (srepo_for_idem, sponsor_id, idem_k)
            if ik in idem_table:
                raise ValueError(f"duplicate admin idempotency key: {ik}")
            idem_table[ik] = dig_tuple(domain_digest(b"wvn-req-v1\x00", cmd_cbor, 1))
        if self_owner is not None:
            okind, oid = self_owner
            if okind == 0 and oid == sponsor_id and oid not in revoked_principals and sk in principal_keys.get(oid, set()):
                return sponsor_id, cbody
            if okind == 2 and oid not in revoked_runners and sk in runner_keys.get(oid, set()):
                return sponsor_id, cbody
            if okind == 3 and oid not in revoked_nodes and sk in node_keys.get(oid, set()):
                return sponsor_id, cbody
        if sponsor_id in revoked_principals or sk not in principal_keys.get(sponsor_id, set()):
            raise ValueError("RootOperatorCommand signer key does not belong to live admin_sponsor_id")
        is_ga = 0 in roles.get((None, sponsor_id), set())
        is_ra = allow_repo_admin is not None and 1 in roles.get((allow_repo_admin, sponsor_id), set())
        if not (is_ga or is_ra):
            raise ValueError("RootOperatorCommand signer lacks GlobalAdmin/RepoAdmin role")
        return sponsor_id, cbody

    def verify_caller_auth(
        srepo: str,
        tag: int,
        actor: str,
        sponsor: str,
        idem_k: str,
        rhash: list,
        cauth: list,
        frame_clock: int,
        *,
        req_verb_bit: int,
        req_roles: set[int],
        allow_writer_auto: bool = False,
        frame_node: str = "",
    ) -> dict[str, Any] | None:
        if not (isinstance(cauth, list) and len(cauth) == 2 and _is_int(cauth[0]) and cauth[0] in (0, 1, 2)):
            raise ValueError("malformed CallerAuth")
        dig_tuple(rhash)
        validate_segment_id(srepo, "CallerAuth.scope_repo")
        validate_segment_id(actor, "CallerAuth.actor_id")
        validate_segment_id(sponsor, "CallerAuth.sponsor_id")
        _req_utf8(idem_k, 1, 256, "CallerAuth.idem_key")
        ca_preimage = cbor_encode([1, srepo, tag, actor, sponsor, idem_k, rhash])
        if cauth[0] == 0:
            sk_id, sig = cauth[1]
            sk = dig_tuple(sk_id)
            if (
                actor != sponsor or sponsor in revoked_principals
                or principal_kind.get(sponsor) not in (0, 1)
                or sk in revoked_keys or sk not in principal_keys.get(sponsor, set())
            ):
                raise ValueError("CallerAuth::DirectPrincipal invalid/revoked principal or key")
            if not (effective_roles(srepo, sponsor) & req_roles):
                raise ValueError(f"CallerAuth::DirectPrincipal {sponsor!r} lacks required role {sorted(req_roles)} on {srepo!r}")
            pqc_verify(keys[sk], b"wvn-caller-auth-v1\x00", ca_preimage, sig, work_dir)
            return None
        if cauth[0] == 1:
            if not (isinstance(cauth[1], list) and len(cauth[1]) == 3):
                raise ValueError("CallerAuth::DelegatedToken must be [1, [token_chain, opened_path_rules, sig]]")
            tchain, opened_rules, sig = cauth[1]
            if not (effective_roles(srepo, sponsor) & req_roles):
                raise ValueError(f"CallerAuth::DelegatedToken sponsor {sponsor!r} lacks required role {sorted(req_roles)} on {srepo!r}")
            iss_map = {k: (iid, keys[k]) for iid, ks in issuer_keys.items() for k in ks}
            ralg = repo_hash_algs[srepo]
            tinfo = verify_token_chain_2050(
                tchain, opened_rules, srepo, repo_seeds, ralg,
                iss_map, revoked_keys, revoked_issuers, revoked_principals, revoked_tokens,
                frame_clock, work_dir, required_verb_bit=req_verb_bit,
                seen_presented_tokens=seen_presented_tokens,
                principal_kind=principal_kind, principal_sponsor=principal_sponsor,
                reserved_entity_ids=_reserved_entity_ids_now(),
            )
            if tinfo["holder_pair"] is None:
                raise ValueError("CallerAuth::DelegatedToken leaf token missing holder_key")
            if tinfo["actor_id"] != actor or tinfo["sponsor_id"] != sponsor:
                raise ValueError("CallerAuth::DelegatedToken actor/sponsor mismatch")
            pqc_verify(tinfo["holder_pair"][1], b"wvn-caller-auth-v1\x00", ca_preimage, sig, work_dir)
            return tinfo
        if not (allow_writer_auto and cauth[1] == [] and actor == frame_node and sponsor == frame_node):
            raise ValueError("CallerAuth::WriterAutonomous not permitted for this entry/actor")
        return None

    def register_added_pack(repo_id: str, pmeta: list, frame_epoch: int, ord_i: int) -> dict[tuple[bytes, int], bytes]:
        if not (isinstance(pmeta, list) and len(pmeta) == 10):
            raise ValueError("CatalogedPackMeta must have 10 fields")
        pkey, pm_repo, pdig, widx_dig, pkind, palg, sz, cnt, idx_off, idx_len = pmeta
        if type(pkey) is not str:
            raise ValueError("CatalogedPackMeta.physical_key must be tstr")
        _req_int(pkind, 1, 2, "CatalogedPackMeta.pack_kind")
        _req_int(palg, 1, 3, "CatalogedPackMeta.pack_hash_alg")
        _req_int(sz, 64, M_SQL_MAX - 1, "CatalogedPackMeta.size_bytes")
        _req_int(cnt, 1, 262_144, "CatalogedPackMeta.entry_count")
        _req_int(idx_off, 0, M_SQL_MAX - 1, "CatalogedPackMeta.index_offset")
        _req_int(idx_len, 1024, M_SQL_MAX - 1, "CatalogedPackMeta.index_len")
        if pm_repo != repo_id or palg != repo_hash_algs[repo_id]:
            raise ValueError("CatalogedPackMeta repo_id or pack_hash_alg mismatch")
        p_b3 = dig_tuple(pdig)[1]
        if pdig[0] != 1 or dig_tuple(widx_dig)[0] != palg:
            raise ValueError("CatalogedPackMeta digest HashAlg mismatch")
        ulid, u_ep, _ = parse_pack_filename(pkey, repo_id, pkind, p_b3)
        if ulid in seen_pack_ulids:
            raise ValueError(f"duplicate pack incarnation_ulid {ulid}")
        if enforce_pack_ulid_epoch and u_ep != frame_epoch:
            raise ValueError(f"pack incarnation_ulid epoch {u_ep} != frame writer_epoch {frame_epoch}")
        seen_pack_ulids.add(ulid)
        if filter_repo is not None and repo_id != filter_repo:
            return {}
        if pkey in pack_bytes_by_key and pkey not in retired_at_ordinal:
            parsed = parsed_surviving_packs.get(pkey)
            if parsed is None:
                parsed = parse_and_verify_pack(
                    pack_bytes_by_key[pkey], pmeta, surviving_dicts.get(repo_id, {}), enforce_key_format=True,
                )
                parsed_surviving_packs[pkey] = parsed
                rmap = surviving_members_by_repo.setdefault(repo_id, {})
                for mk, mv in parsed.items():
                    rmap[mk] = (mv, pkey)
            already_red = live_redacted_by_repo.get(repo_id, set())
            for mid, kd_p in parsed:
                if mid in already_red:
                    raise ValueError("ERR_REDACTED_CONTENT_REINTRODUCED: pack contains previously redacted digest")
                if kd_p == 11:
                    validate_check_spec_obj(cbor_decode(parsed[(mid, 11)]))
                elif kd_p == 12:
                    validate_env_fp_obj(cbor_decode(parsed[(mid, 12)]))
            return parsed
        if pkey in retired_stamps_by_key and retired_stamps_by_key[pkey][0] > ord_i:
            _, st_repo, st_pkind, st_palg, st_wdig, st_mset, st_off, st_len = retired_stamps_by_key[pkey]
            if (st_repo, st_pkind, st_palg, st_wdig, len(st_mset), sz, idx_off, idx_len) != (
                repo_id, pkind, palg, widx_dig, cnt, st_off + st_len + 64, st_off, st_len,
            ):
                raise ValueError("RetiredPackRef / RetiredWidx disagrees with original CatalogedPackMeta")
            already_red = live_redacted_by_repo.get(repo_id, set())
            for mid, _ in st_mset:
                if mid in already_red:
                    raise ValueError("ERR_REDACTED_CONTENT_REINTRODUCED: retired pack contained previously redacted digest")
            return {}
        raise ValueError(f"missing physical pack {pkey}")

    def verify_pinned_packs(repo_id: str, pinned: Any, max_count: int = 512) -> None:
        if not (isinstance(pinned, list) and 1 <= len(pinned) <= max_count):
            raise ValueError(f"pinned_pack_keys count out of 1..{max_count}")
        if filter_repo is not None and repo_id != filter_repo:
            return
        seen_pk: set[str] = set()
        ap_map = active_packs.get(repo_id, {})
        for pm in pinned:
            if not (isinstance(pm, list) and len(pm) == 10 and type(pm[0]) is str):
                raise ValueError("malformed CatalogedPackMeta in pinned_pack_keys")
            _req_int(pm[4], 1, 2, "pinned.pack_kind")
            _req_int(pm[5], 1, 3, "pinned.pack_hash_alg")
            _req_int(pm[6], 64, M_SQL_MAX - 1, "pinned.size_bytes")
            _req_int(pm[7], 1, 262_144, "pinned.entry_count")
            _req_int(pm[8], 0, M_SQL_MAX - 1, "pinned.index_offset")
            _req_int(pm[9], 1024, M_SQL_MAX - 1, "pinned.index_len")
            dig_tuple(pm[2])
            dig_tuple(pm[3])
            if pm[0] in seen_pk:
                raise ValueError("duplicate pack key in pinned_pack_keys")
            seen_pk.add(pm[0])
            if ap_map.get(pm[0]) != pm:
                raise ValueError(f"pinned_pack_keys entry {pm[0]!r} does not match active_packs")

    def resolve_member(
        repo_id: str,
        mid_dig: list,
        kind: int,
        ord_i: int,
        visible_pack_keys: set[str],
        *,
        allow_future_redaction: bool = True,
        allow_already_redacted: bool = False,
    ) -> bytes | None:
        m_alg, mid = dig_tuple(mid_dig)
        if m_alg != repo_hash_algs[repo_id]:
            raise ValueError(f"member digest HashAlg {m_alg} != repo default_hash_alg {repo_hash_algs[repo_id]}")
        if not allow_already_redacted and mid in live_redacted_by_repo.get(repo_id, set()):
            raise ValueError("ERR_REDACTED_CONTENT_REINTRODUCED: record references already-redacted digest")
        in_original_cut = False
        for pk in visible_pack_keys:
            if pk in parsed_surviving_packs and (mid, kind) in parsed_surviving_packs[pk]:
                return parsed_surviving_packs[pk][(mid, kind)]
            if pk in retired_stamps_by_key:
                r_ord, _, _, _, _, r_mset, _, _ = retired_stamps_by_key[pk]
                if r_ord > ord_i and (mid, kind) in r_mset:
                    in_original_cut = True
        if not in_original_cut:
            raise ValueError(f"missing .widx closure in original isolated cut for ({mid.hex()[:16]}.., kind={kind}) at ordinal {ord_i}")
        rmap = surviving_members_by_repo.get(repo_id, {})
        if (mid, kind) in rmap:
            return rmap[(mid, kind)][0]
        r_ord = redacted_at_ordinal.get((repo_id, mid))
        if r_ord is not None and (r_ord > ord_i or allow_already_redacted):
            if kind not in REDACTABLE_KINDS:
                raise ValueError(f"RedactContent forbidden on non-DataPack kind {kind}")
            if allow_future_redaction:
                return None
        raise ValueError(f"non-redacted member ({mid.hex()[:16]}.., kind={kind}) lost across pack retirement")

    def resolve_whole_or_chunked_blob(
        repo_id: str,
        dig: list,
        ord_i: int,
        vis_pks: set[str],
        *,
        allow_future_redaction: bool = True,
    ) -> tuple[set[tuple[bytes, int]], set[bytes], bytes | None]:
        """Resolve a `?Digest` (`log_blob_id` or `session_trace_blob`) stored as WholeBlob (kind=3) or ChunkManifest (kind=2 + kind=4)."""
        m_alg, mid = dig_tuple(dig)
        if m_alg != repo_hash_algs[repo_id]:
            raise ValueError("blob/manifest HashAlg mismatch")
        has_k2 = any(
            (pk in parsed_surviving_packs and (mid, 2) in parsed_surviving_packs[pk])
            or (pk in retired_stamps_by_key and retired_stamps_by_key[pk][0] > ord_i and (mid, 2) in retired_stamps_by_key[pk][5])
            for pk in vis_pks
        )
        has_k3 = any(
            (pk in parsed_surviving_packs and (mid, 3) in parsed_surviving_packs[pk])
            or (pk in retired_stamps_by_key and retired_stamps_by_key[pk][0] > ord_i and (mid, 3) in retired_stamps_by_key[pk][5])
            for pk in vis_pks
        )
        if has_k2:
            if has_k3:
                raise ValueError("ambiguous WholeBlob and ChunkManifest under same digest")
            cm_raw = resolve_member(repo_id, dig, 2, ord_i, vis_pks, allow_future_redaction=False)
            assert cm_raw is not None
            cm = cbor_decode(cm_raw)
            if not (isinstance(cm, list) and len(cm) == 4 and _is_int(cm[0]) and cm[0] == 1 and _is_int(cm[2]) and 262_145 <= cm[2] < M_SQL_MAX and isinstance(cm[3], list) and 1 <= len(cm[3]) <= 16_384):
                raise ValueError("invalid ChunkManifest for > 256 KiB log/trace")
            whole_id = cm[1]
            dig_tuple(whole_id)
            members_used: set[tuple[bytes, int]] = {(mid, 2)}
            blob_ids: set[bytes] = {mid, whole_id[1]}
            tot = 0
            chunks_b: list[bytes] | None = []
            for ch_pair in cm[3]:
                if not (isinstance(ch_pair, list) and len(ch_pair) == 2):
                    raise ValueError("malformed ChunkManifest chunk pair")
                cid, clen = ch_pair
                _req_int(clen, 1, FASTCDC_MAX, "ChunkManifest.chunk_len")
                craw = resolve_member(repo_id, cid, 4, ord_i, vis_pks, allow_future_redaction=allow_future_redaction)
                if craw is not None:
                    if len(craw) != clen:
                        raise ValueError("FastCDCChunk length mismatch")
                    if chunks_b is not None:
                        chunks_b.append(craw)
                else:
                    chunks_b = None
                tot += clen
                members_used.add((cid[1], 4))
                blob_ids.add(cid[1])
            if tot != cm[2]:
                raise ValueError("ChunkManifest total_size_bytes mismatch")
            full_b = b"".join(chunks_b) if chunks_b is not None else None
            if full_b is not None:
                csig_w = (repo_id, whole_id[1], tuple((cid[1], clen) for cid, clen in cm[3]))
                if csig_w not in verified_chunk_manifests:
                    if digest_obj(full_b, repo_hash_algs[repo_id]) != whole_id:
                        raise ValueError("ChunkManifest whole_blob_id disagrees with joined chunk bytes")
                    if [b_c - a_c for a_c, b_c in fastcdc_cut(full_b)] != [clen for _, clen in cm[3]]:
                        raise ValueError("ERR_NON_CANONICAL_FASTCDC_CUTS: ChunkManifest cuts disagree with pinned FastCDC")
                    verified_chunk_manifests.add(csig_w)
            return members_used, blob_ids, full_b
        raw_b = resolve_member(repo_id, dig, 3, ord_i, vis_pks, allow_future_redaction=allow_future_redaction)
        return {(mid, 3)}, {mid}, raw_b

    def verify_blob_closure(
        repo_id: str,
        blob_dig: list,
        repr_dig: list,
        is_chunked: bool,
        size_b: int,
        ord_i: int,
        vis_pks: set[str],
        *,
        allow_future_redaction: bool = True,
        allow_already_redacted: bool = False,
    ) -> tuple[set[tuple[bytes, int]], bytes | None]:
        dig_tuple(blob_dig)
        dig_tuple(repr_dig)
        _req_bool(is_chunked, "blob.is_chunked")
        _req_int(size_b, 0, M_SQL_MAX - 1, "blob.size_bytes")
        members_used: set[tuple[bytes, int]] = set()
        if not is_chunked:
            if size_b > 262_144 or repr_dig != blob_dig:
                raise ValueError("unchunked blob exceeds 256 KiB or repr_id != blob_id")
            raw_b = resolve_member(
                repo_id, blob_dig, 3, ord_i, vis_pks,
                allow_future_redaction=allow_future_redaction, allow_already_redacted=allow_already_redacted,
            )
            if raw_b is not None and len(raw_b) != size_b:
                raise ValueError("WholeBlob size_bytes mismatch")
            members_used.add((blob_dig[1], 3))
            return members_used, raw_b
        if size_b <= 262_144:
            raise ValueError("chunked blob must be >= 262,145 B")
        cm_raw = resolve_member(repo_id, repr_dig, 2, ord_i, vis_pks, allow_future_redaction=False)
        assert cm_raw is not None
        members_used.add((repr_dig[1], 2))
        cm = cbor_decode(cm_raw)
        if not (isinstance(cm, list) and len(cm) == 4 and _is_int(cm[0]) and cm[0] == 1 and _cbor_eq(cm[1], blob_dig) and _is_int(cm[2]) and cm[2] == size_b and isinstance(cm[3], list) and 1 <= len(cm[3]) <= 16_384):
            raise ValueError("ERR_BLOB_TOO_MANY_CHUNKS or ChunkManifest mismatch")
        dig_tuple(cm[1])
        tot = 0
        chunks_bytes: list[bytes] | None = []
        for ch_pair in cm[3]:
            if not (isinstance(ch_pair, list) and len(ch_pair) == 2):
                raise ValueError("malformed ChunkManifest chunk pair")
            cid, clen = ch_pair
            dig_tuple(cid)
            _req_int(clen, 1, FASTCDC_MAX, "ChunkManifest.chunk_len")
            craw = resolve_member(
                repo_id, cid, 4, ord_i, vis_pks,
                allow_future_redaction=allow_future_redaction, allow_already_redacted=allow_already_redacted,
            )
            if craw is not None:
                if len(craw) != clen:
                    raise ValueError("FastCDCChunk length mismatch")
                if chunks_bytes is not None:
                    chunks_bytes.append(craw)
            else:
                chunks_bytes = None
            tot += clen
            members_used.add((cid[1], 4))
        if tot != size_b:
            raise ValueError("ChunkManifest total_size_bytes mismatch")
        full_b = b"".join(chunks_bytes) if chunks_bytes is not None else None
        if full_b is not None:
            csig_b = (repo_id, blob_dig[1], tuple((cid[1], clen) for cid, clen in cm[3]))
            if csig_b not in verified_chunk_manifests:
                if digest_obj(full_b, repo_hash_algs[repo_id]) != blob_dig:
                    raise ValueError("ChunkManifest whole_blob_id disagrees with joined chunk bytes")
                if [b_c - a_c for a_c, b_c in fastcdc_cut(full_b)] != [clen for _, clen in cm[3]]:
                    raise ValueError("ERR_NON_CANONICAL_FASTCDC_CUTS: ChunkManifest cuts disagree with pinned FastCDC")
                verified_chunk_manifests.add(csig_b)
        return members_used, full_b

    def verify_tree_closure(
        repo_id: str,
        root_tid: list,
        ord_i: int,
        vis_pks: set[str],
        *,
        allow_future_redaction: bool = True,
        allow_already_redacted: bool = False,
    ) -> tuple[dict[str, tuple[int, Any]], dict[str, bytes | None], int, bool]:
        """Recursively verify every Tree (1) & File/Conflict blob (2/3/4). Returns (flat_files, file_bytes, total_dirs, has_conflicts)."""
        flat_files: dict[str, tuple[int, Any]] = {}
        file_bytes: dict[str, bytes | None] = {}

        def walk(tid: list, prefix: str) -> tuple[int, int, int, bool, bool]:
            t_raw = resolve_member(repo_id, tid, 1, ord_i, vis_pks, allow_future_redaction=False)
            assert t_raw is not None
            tobj = cbor_decode(t_raw)
            if not (isinstance(tobj, list) and len(tobj) == 4):
                raise ValueError("malformed Tree")
            tv, has_conf, has_sub, entries = tobj
            _req_int(tv, 1, 1, "Tree.version")
            _req_bool(has_conf, "Tree.has_conflicts")
            _req_bool(has_sub, "Tree.has_submodules")
            if not isinstance(entries, list) or len(entries) > 65_536:
                raise ValueError("Tree.entries must be list(<=65536)")
            if prefix and not entries:
                raise ValueError("non-root Tree directory must be non-empty (prune empty directories)")
            prev_name: bytes | None = None
            seen_cf: set[str] = set()
            exp_files = 0
            exp_dirs = 1
            exp_bytes = len(prefix.encode("utf-8")) + 32
            calc_conf = False
            calc_sub = False
            for name, ent in entries:
                if not is_nfc_u17(name):
                    raise ValueError(f"TreeEntry name is not Unicode 17.0.0 NFC: {name!r}")
                nb = name.encode("utf-8")
                if not (1 <= len(nb) <= 255) or "/" in name or "\x00" in name or name in (".", ".."):
                    raise ValueError(f"illegal TreeEntry name {name!r}")
                if prev_name is not None and nb <= prev_name:
                    raise ValueError("Tree entries not sorted by raw UTF-8 name")
                prev_name = nb
                cf = simple_casefold_u17(name)
                if cf in seen_cf:
                    raise ValueError("casefold collision in Tree directory")
                seen_cf.add(cf)
                full_p = f"{prefix}/{name}" if prefix else name
                validate_repo_path(full_p)
                fp_len = len(full_p.encode("utf-8"))
                if not (isinstance(ent, list) and len(ent) == 2 and _is_int(ent[0]) and isinstance(ent[1], list)):
                    raise ValueError("malformed TreeEntry")
                etag, ebody = ent
                if etag == 0:
                    if len(ebody) != 5:
                        raise ValueError("TreeEntry::File must have 5 fields")
                    bid, rid, is_chk, exe, sz = ebody
                    _req_bool(is_chk, "TreeEntry::File.is_chunked")
                    _req_bool(exe, "TreeEntry::File.executable")
                    _req_int(sz, 0, M_SQL_MAX - 1, "TreeEntry::File.size_bytes")
                    _, raw_b = verify_blob_closure(
                        repo_id, bid, rid, is_chk, sz, ord_i, vis_pks,
                        allow_future_redaction=allow_future_redaction, allow_already_redacted=allow_already_redacted,
                    )
                    flat_files[full_p] = (0, (bid, rid, is_chk, exe, sz))
                    file_bytes[full_p] = raw_b
                    exp_files += 1
                    exp_bytes += fp_len + len(nb) + 80
                elif etag == 1:
                    if len(ebody) != 1 or not (isinstance(ebody[0], bytes) and 1 <= len(ebody[0]) <= 4096):
                        raise ValueError("symlink target_bytes out of bounds")
                    flat_files[full_p] = (1, ebody[0])
                    exp_files += 1
                    exp_bytes += fp_len + len(nb) + len(ebody[0]) + 32
                elif etag == 2:
                    if len(ebody) != 3:
                        raise ValueError("TreeEntry::Directory must have 3 fields")
                    ctid, c_conf, c_sub = ebody
                    _req_bool(c_conf, "TreeEntry::Directory.child_has_conflicts")
                    _req_bool(c_sub, "TreeEntry::Directory.child_has_submodules")
                    sub_f, sub_d, sub_b, actual_conf, actual_sub = walk(ctid, full_p)
                    if c_conf != actual_conf or c_sub != actual_sub:
                        raise ValueError("TreeEntry::Directory conflict/submodule rollup mismatch")
                    exp_files += sub_f
                    exp_dirs += sub_d
                    exp_bytes += len(nb) + sub_b
                    calc_conf = calc_conf or actual_conf
                    calc_sub = calc_sub or actual_sub
                elif etag == 3:
                    if len(ebody) != 1 or not (isinstance(ebody[0], list) and len(ebody[0]) == 2):
                        raise ValueError("invalid GitSubmodule")
                    goid = ebody[0]
                    if not (_is_int(goid[0]) and goid[0] in (0, 1)) or not isinstance(goid[1], bytes) or len(goid[1]) != (20 if goid[0] == 0 else 32):
                        raise ValueError("invalid GitOid")
                    flat_files[full_p] = (2, goid)
                    exp_files += 1
                    exp_bytes += fp_len + len(nb) + 64
                    calc_sub = True
                elif etag == 4:
                    if len(ebody) != 2:
                        raise ValueError("TreeEntry::Conflict must have 2 fields")
                    bside, psides = ebody
                    if not (isinstance(psides, list) and 2 <= len(psides) <= 16):
                        raise ValueError("Conflict positive_sides out of 2..16")
                    for ps in psides:
                        if not (isinstance(ps, list) and len(ps) == 2 and isinstance(ps[1], list) and len(ps[1]) == 4):
                            raise ValueError("malformed ConflictSide")
                        validate_segment_id(ps[1][0], "ConflictSide.change_id")
                        dig_tuple(ps[1][1])
                        _req_int(ps[1][2], 0, (1 << 32) - 1, "ConflictSide.start_line")
                        _req_utf8(ps[1][3], 0, 256, "ConflictSide.symbol_or_context")
                    terms = ([bside] if bside is not None else []) + [ps[0] for ps in psides]
                    for tm in terms:
                        if not (isinstance(tm, list) and len(tm) == 2 and _is_int(tm[0]) and tm[0] in (0, 1, 2) and isinstance(tm[1], list)):
                            raise ValueError("malformed ConflictTerm")
                        if tm[0] == 0:
                            if len(tm[1]) != 5:
                                raise ValueError("ConflictTerm::File must have 5 fields")
                            _req_bool(tm[1][2], "ConflictTerm::File.is_chunked")
                            _req_bool(tm[1][3], "ConflictTerm::File.executable")
                            _req_int(tm[1][4], 0, M_SQL_MAX - 1, "ConflictTerm::File.size_bytes")
                            verify_blob_closure(
                                repo_id, tm[1][0], tm[1][1], tm[1][2], tm[1][4], ord_i, vis_pks,
                                allow_future_redaction=allow_future_redaction, allow_already_redacted=allow_already_redacted,
                            )
                        elif tm[0] == 1:
                            if len(tm[1]) != 1 or not (isinstance(tm[1][0], bytes) and 1 <= len(tm[1][0]) <= 4096):
                                raise ValueError("ConflictTerm::Symlink invalid")
                        else:
                            if len(tm[1]) != 1 or not (isinstance(tm[1][0], list) and len(tm[1][0]) == 2 and _is_int(tm[1][0][0]) and tm[1][0][0] in (0, 1) and isinstance(tm[1][0][1], bytes) and len(tm[1][0][1]) == (20 if tm[1][0][0] == 0 else 32)):
                                raise ValueError("ConflictTerm::Submodule invalid")
                    flat_files[full_p] = (4, ebody)
                    exp_files += 1
                    exp_bytes += fp_len + len(nb) + len(cbor_encode(ebody))
                    calc_conf = True
                else:
                    raise ValueError(f"unknown TreeEntry tag {etag}")
                if exp_files > 1_048_576 or exp_dirs > 1_048_576 or exp_bytes > 268_435_456:
                    raise ValueError("ERR_TREE_EXPANSION_LIMIT")
            if has_conf != calc_conf or has_sub != calc_sub:
                raise ValueError("Tree has_conflicts/has_submodules rollup mismatch")
            return exp_files, exp_dirs, exp_bytes, calc_conf, calc_sub

        _, total_dirs, _, root_conf, _ = walk(root_tid, "")
        return flat_files, file_bytes, total_dirs, root_conf

    def _parse_role_item(rv: Any) -> int:
        if _is_int(rv) and 0 <= rv <= 5:
            return rv
        if isinstance(rv, str) and rv in _ROLE_NAME_TO_ID:
            return _ROLE_NAME_TO_ID[rv]
        raise ValueError(f"ERR_POLICY_TOML_INVALID: invalid role {rv!r}")

    def _parse_assurance_item(av: Any) -> int:
        if _is_int(av) and av in (0, 1):
            return av
        if isinstance(av, str) and av.lower() in _ASSURANCE_NAME_TO_ID:
            return _ASSURANCE_NAME_TO_ID[av.lower()]
        raise ValueError(f"ERR_POLICY_TOML_INVALID: invalid assurance {av!r}")

    def _reject_non_policy_toml_types(val: Any) -> None:
        if isinstance(val, dict):
            for k_v, v_v in val.items():
                if not isinstance(k_v, str):
                    raise ValueError("ERR_POLICY_TOML_INVALID: non-string table key")
                _reject_non_policy_toml_types(v_v)
        elif isinstance(val, list):
            for item_v in val:
                _reject_non_policy_toml_types(item_v)
        elif not (isinstance(val, (str, bool)) or _is_int(val)):
            raise ValueError(f"ERR_POLICY_TOML_INVALID: unsupported TOML value type {type(val).__name__}")

    def _check_branch_toml_against_cbor(bk: str, bdict: dict[str, Any], bpe: list) -> None:
        unknown = set(bdict.keys()) - _BRANCH_TOML_KEYS
        if unknown:
            raise ValueError(f"ERR_POLICY_TOML_UNKNOWN_KEY: unknown branch keys {sorted(unknown)}")
        if "carry_forward" in bdict and "approval_carry_forward" in bdict:
            raise ValueError(f"ERR_POLICY_TOML_INVALID: duplicate carry_forward and approval_carry_forward on {bk}")
        defaults = {
            "auto_enqueue": False,
            "auto_land": False,
            "max_batch_size": 8,
            "max_parallel_lanes": 4,
            "assurance": 1,
            "approver_roles": [0, 1, 2],
            "require_human_sponsor": False,
            "independent_sponsor_approval": False,
            "ready_checks": [],
            "landing_checks": [],
            "approval_carry_forward": [],
        }
        field_specs = (
            ("auto_enqueue", 0, "bool"),
            ("auto_land", 1, "bool"),
            ("max_batch_size", 2, "int"),
            ("max_parallel_lanes", 3, "int"),
            ("assurance", 4, "assur"),
            ("approver_roles", 5, "roles"),
            ("require_human_sponsor", 6, "bool"),
            ("independent_sponsor_approval", 7, "bool"),
            ("ready_checks", 8, "slist"),
            ("landing_checks", 9, "slist"),
        )
        for fk, idx, fkind in field_specs:
            if fk in bdict:
                val = bdict[fk]
                if fkind == "bool":
                    if not isinstance(val, bool) or val != bpe[idx]:
                        raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: branch {bk}.{fk} disagrees with .wvn/policy.cbor")
                elif fkind == "int":
                    if not _is_int(val) or val != bpe[idx]:
                        raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: branch {bk}.{fk} disagrees with .wvn/policy.cbor")
                elif fkind == "assur":
                    if _parse_assurance_item(val) != bpe[idx]:
                        raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: branch {bk}.assurance disagrees with .wvn/policy.cbor")
                elif fkind == "roles":
                    if not isinstance(val, list) or not val or [_parse_role_item(x) for x in val] != bpe[idx]:
                        raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: branch {bk}.approver_roles disagrees with .wvn/policy.cbor")
                elif fkind == "slist":
                    if not isinstance(val, list) or not all(isinstance(x, str) for x in val) or list(val) != bpe[idx]:
                        raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: branch {bk}.{fk} disagrees with .wvn/policy.cbor")
            else:
                if bpe[idx] != defaults[fk]:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: branch {bk}.{fk} omitted in .wvn/policy.toml but non-default in .wvn/policy.cbor")
        cf_key = "approval_carry_forward" if "approval_carry_forward" in bdict else ("carry_forward" if "carry_forward" in bdict else None)
        if cf_key is not None:
            cf_val = bdict[cf_key]
            if not isinstance(cf_val, list) or not all(isinstance(x, str) for x in cf_val) or list(cf_val) != bpe[10]:
                raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: branch {bk}.{cf_key} disagrees with .wvn/policy.cbor")
        elif bpe[10] != defaults["approval_carry_forward"]:
            raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: branch {bk}.approval_carry_forward omitted in .wvn/policy.toml but non-default in .wvn/policy.cbor")

    def _verify_policy_toml_consistency(
        repo_id: str, raw_toml: bytes, pol_obj: list, ord_i: int, vis_pks: set[str],
    ) -> None:
        try:
            text_toml = raw_toml.decode("utf-8")
        except Exception as exc:
            raise ValueError(f"ERR_POLICY_TOML_INVALID: .wvn/policy.toml is not valid UTF-8: {exc}") from exc
        _reject_toml_1_1_only(text_toml)
        try:
            doc = tomllib.loads(text_toml)
        except Exception as exc:
            raise ValueError(f"ERR_POLICY_TOML_INVALID: .wvn/policy.toml failed TOML 1.0.0 parse: {exc}") from exc
        if not isinstance(doc, dict):
            raise ValueError("ERR_POLICY_TOML_INVALID: root must be a table")
        _reject_non_policy_toml_types(doc)
        unknown_top = set(doc.keys()) - _TOP_POLICY_TOML_KEYS
        if unknown_top:
            raise ValueError(f"ERR_POLICY_TOML_UNKNOWN_KEY: unknown top-level keys {sorted(unknown_top)}")
        if "releases" in doc and "release_tracks" in doc:
            raise ValueError("ERR_POLICY_TOML_INVALID: duplicate [releases] and [release_tracks]")

        # 1. Top-level scalars/lists (complete compilation equivalence with documented defaults!)
        if "policy_owners" in doc:
            raw_owners = doc["policy_owners"]
            if not isinstance(raw_owners, list) or not raw_owners or [_parse_role_item(x) for x in raw_owners] != pol_obj[1]:
                raise ValueError("ERR_POLICY_TOML_CBOR_MISMATCH: policy_owners disagrees with .wvn/policy.cbor")
        elif pol_obj[1] != [0]:
            raise ValueError("ERR_POLICY_TOML_CBOR_MISMATCH: policy_owners omitted in .wvn/policy.toml but non-default in .wvn/policy.cbor")
        if "min_break_glass_owners" in doc:
            if not _is_int(doc["min_break_glass_owners"]) or doc["min_break_glass_owners"] != pol_obj[2]:
                raise ValueError("ERR_POLICY_TOML_CBOR_MISMATCH: min_break_glass_owners disagrees with .wvn/policy.cbor")
        elif pol_obj[2] != 1:
            raise ValueError("ERR_POLICY_TOML_CBOR_MISMATCH: min_break_glass_owners omitted in .wvn/policy.toml but non-default in .wvn/policy.cbor")
        if "slot_preserve_caches" in doc:
            if not isinstance(doc["slot_preserve_caches"], list) or doc["slot_preserve_caches"] != pol_obj[3]:
                raise ValueError("ERR_POLICY_TOML_CBOR_MISMATCH: slot_preserve_caches disagrees with .wvn/policy.cbor")
        elif pol_obj[3] != []:
            raise ValueError("ERR_POLICY_TOML_CBOR_MISMATCH: slot_preserve_caches omitted in .wvn/policy.toml but non-empty in .wvn/policy.cbor")
        if "slot_local_projections" in doc:
            if not isinstance(doc["slot_local_projections"], list) or doc["slot_local_projections"] != pol_obj[4]:
                raise ValueError("ERR_POLICY_TOML_CBOR_MISMATCH: slot_local_projections disagrees with .wvn/policy.cbor")
        elif pol_obj[4] != []:
            raise ValueError("ERR_POLICY_TOML_CBOR_MISMATCH: slot_local_projections omitted in .wvn/policy.toml but non-empty in .wvn/policy.cbor")

        # 2. Branches (supporting top-level shorthand for `main` + `[branches.<SlashId>]`; exact branch set required!)
        c_brs = dict(pol_obj[7].items)
        shorthand_main = {k: doc[k] for k in _BRANCH_TOML_KEYS if k in doc}
        raw_branches = doc.get("branches")
        toml_branches: dict[str, dict[str, Any]] = {}
        if raw_branches is not None:
            if not isinstance(raw_branches, dict):
                raise ValueError("ERR_POLICY_TOML_INVALID: [branches] must be a table")
            for bk, bv in raw_branches.items():
                if not isinstance(bv, dict):
                    raise ValueError(f"ERR_POLICY_TOML_INVALID: [branches.{bk}] must be a table")
                toml_branches[bk] = dict(bv)
        if shorthand_main:
            if "main" in toml_branches:
                if set(shorthand_main) & set(toml_branches["main"]):
                    raise ValueError("ERR_POLICY_TOML_INVALID: duplicate top-level and [branches.main] setting")
                toml_branches["main"].update(shorthand_main)
            else:
                toml_branches["main"] = dict(shorthand_main)
        if not toml_branches and set(c_brs.keys()) == {"main"}:
            toml_branches["main"] = {}
        if set(toml_branches.keys()) != set(c_brs.keys()):
            raise ValueError("ERR_POLICY_TOML_CBOR_MISMATCH: branch set in .wvn/policy.toml disagrees with .wvn/policy.cbor")
        referenced_chks: set[str] = set()
        for bk, merged_bv in toml_branches.items():
            _check_branch_toml_against_cbor(bk, merged_bv, c_brs[bk])
            referenced_chks |= set(c_brs[bk][8]) | set(c_brs[bk][9])

        # 3. Regenerators (exact set required!)
        c_regs = dict(pol_obj[6].items)
        raw_regs = doc.get("regenerators")
        if raw_regs is None:
            if c_regs:
                raise ValueError("ERR_POLICY_TOML_CBOR_MISMATCH: [regenerators] omitted in .wvn/policy.toml but present in .wvn/policy.cbor")
        else:
            if not isinstance(raw_regs, dict):
                raise ValueError("ERR_POLICY_TOML_INVALID: [regenerators] must be a table")
            if set(raw_regs.keys()) != set(c_regs.keys()):
                raise ValueError("ERR_POLICY_TOML_CBOR_MISMATCH: [regenerators] keys disagree with .wvn/policy.cbor")
            for rk, rv in raw_regs.items():
                if not isinstance(rv, dict) or (set(rv.keys()) - _REGEN_TOML_KEYS):
                    raise ValueError(f"ERR_POLICY_TOML_UNKNOWN_KEY: invalid [regenerators.{rk}]")
                rge = c_regs[rk]
                if "tier" not in rv or not _is_int(rv["tier"]) or rv["tier"] != rge[0]:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [regenerators.{rk}].tier disagrees")
                if "check_id" not in rv or not isinstance(rv["check_id"], str) or rv["check_id"] != rge[1]:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [regenerators.{rk}].check_id disagrees")
                if "allowed_paths" not in rv or not isinstance(rv["allowed_paths"], list) or rv["allowed_paths"] != rge[2]:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [regenerators.{rk}].allowed_paths disagrees")
                if "lock_format" in rv:
                    lfmt_v = rv["lock_format"]
                    if isinstance(lfmt_v, str):
                        lfmt_v = {"cargo": 0, "bun": 1}.get(lfmt_v.lower(), -1)
                    elif not _is_int(lfmt_v):
                        lfmt_v = -1
                    if lfmt_v != rge[3]:
                        raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [regenerators.{rk}].lock_format disagrees")
                elif rge[3] is not None:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [regenerators.{rk}].lock_format omitted")
                referenced_chks.add(rge[1])

        # 4. Releases (`[releases]` or `[release_tracks]`; exact set required!)
        c_rels = dict(pol_obj[8].items)
        rel_sec_k = "release_tracks" if "release_tracks" in doc else ("releases" if "releases" in doc else None)
        if rel_sec_k is None:
            if c_rels:
                raise ValueError("ERR_POLICY_TOML_CBOR_MISMATCH: [releases] omitted in .wvn/policy.toml but present in .wvn/policy.cbor")
        else:
            raw_rels = doc[rel_sec_k]
            if not isinstance(raw_rels, dict):
                raise ValueError(f"ERR_POLICY_TOML_INVALID: [{rel_sec_k}] must be a table")
            if set(raw_rels.keys()) != set(c_rels.keys()):
                raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [{rel_sec_k}] keys disagree with .wvn/policy.cbor")
            for trk, tv in raw_rels.items():
                if not isinstance(tv, dict) or (set(tv.keys()) - _RELEASE_TOML_KEYS):
                    raise ValueError(f"ERR_POLICY_TOML_UNKNOWN_KEY: invalid [{rel_sec_k}.{trk}]")
                rte = c_rels[trk]
                if "source_branches" not in tv or not isinstance(tv["source_branches"], list) or tv["source_branches"] != rte[0]:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [{rel_sec_k}.{trk}].source_branches disagrees")
                if "build_check_id" not in tv or not isinstance(tv["build_check_id"], str) or tv["build_check_id"] != rte[1]:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [{rel_sec_k}.{trk}].build_check_id disagrees")
                rel_chks_v = tv.get("release_checks", [])
                if not isinstance(rel_chks_v, list) or rel_chks_v != rte[2]:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [{rel_sec_k}.{trk}].release_checks disagrees")
                of_v = tv.get("on_release_check_failure", 0)
                if isinstance(of_v, str):
                    of_v = {"alert_only": 0, "auto_revert": 1}.get(of_v.lower(), -1)
                elif not _is_int(of_v):
                    of_v = -1
                if of_v != rte[3]:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [{rel_sec_k}.{trk}].on_release_check_failure disagrees")
                referenced_chks.add(rte[1])
                referenced_chks |= set(rte[2])

        # 5. Consumers & export_rules (exact lists required!)
        if "consumers" in doc:
            raw_cons = doc["consumers"]
            if not isinstance(raw_cons, list):
                raise ValueError("ERR_POLICY_TOML_INVALID: [[consumers]] must be a list of tables")
            want_cons: list[list] = []
            for cv in raw_cons:
                if not isinstance(cv, dict) or (set(cv.keys()) - _CONSUMER_TOML_KEYS):
                    raise ValueError("ERR_POLICY_TOML_UNKNOWN_KEY: invalid [[consumers]] entry")
                cm_v = cv.get("mode", 0)
                if isinstance(cm_v, str):
                    cm_v = {"required": 0, "advisory": 1}.get(cm_v.lower(), -1)
                elif not _is_int(cm_v):
                    cm_v = -1
                want_cons.append([cv.get("downstream_repo"), cv.get("downstream_branch"), cv.get("check_ids"), cm_v])
            if want_cons != pol_obj[9]:
                raise ValueError("ERR_POLICY_TOML_CBOR_MISMATCH: .wvn/policy.toml [[consumers]] disagrees with .wvn/policy.cbor")
        elif pol_obj[9] != []:
            raise ValueError("ERR_POLICY_TOML_CBOR_MISMATCH: [[consumers]] omitted in .wvn/policy.toml but non-empty in .wvn/policy.cbor")

        if "export_rules" in doc:
            raw_exps = doc["export_rules"]
            if not isinstance(raw_exps, list):
                raise ValueError("ERR_POLICY_TOML_INVALID: [[export_rules]] must be a list of tables")
            want_exps: list[list] = []
            for ev in raw_exps:
                if not isinstance(ev, dict) or (set(ev.keys()) - _EXPORT_TOML_KEYS):
                    raise ValueError("ERR_POLICY_TOML_UNKNOWN_KEY: invalid [[export_rules]] entry")
                em_v = ev.get("mode", 0)
                if isinstance(em_v, str):
                    em_v = {"lfs": 0, "skip": 1}.get(em_v.lower(), -1)
                elif not _is_int(em_v):
                    em_v = -1
                want_exps.append([ev.get("glob"), em_v])
            if want_exps != pol_obj[10]:
                raise ValueError("ERR_POLICY_TOML_CBOR_MISMATCH: .wvn/policy.toml [[export_rules]] disagrees with .wvn/policy.cbor")
        elif pol_obj[10] != []:
            raise ValueError("ERR_POLICY_TOML_CBOR_MISMATCH: [[export_rules]] omitted in .wvn/policy.toml but non-empty in .wvn/policy.cbor")

        # 6. Checks (`[checks.<id>]`; EVERY PolicyConfig.checks entry MUST be explicitly declared with approved_env_fingerprints AND check_spec_digest or command!)
        c_chks = dict(pol_obj[5].items)
        raw_chks = doc.get("checks")
        if raw_chks is not None and not isinstance(raw_chks, dict):
            raise ValueError("ERR_POLICY_TOML_INVALID: [checks] must be a table")
        toml_chks = dict(raw_chks) if raw_chks is not None else {}
        if set(toml_chks.keys()) != set(c_chks.keys()):
            raise ValueError("ERR_POLICY_TOML_CBOR_MISMATCH: [checks] keys in .wvn/policy.toml disagree with .wvn/policy.cbor")
        for cid, pce in c_chks.items():
            t_chk = toml_chks[cid]
            if not isinstance(t_chk, dict) or (set(t_chk.keys()) - _CHECK_TOML_KEYS):
                raise ValueError(f"ERR_POLICY_TOML_UNKNOWN_KEY: invalid [checks.{cid}]")
            if "command" in t_chk and "command_argv" in t_chk:
                raise ValueError(f"ERR_POLICY_TOML_INVALID: duplicate command and command_argv in [checks.{cid}]")
            if "drivers" in t_chk and "driver_paths" in t_chk:
                raise ValueError(f"ERR_POLICY_TOML_INVALID: duplicate drivers and driver_paths in [checks.{cid}]")
            if t_chk.get("platform", "linux") != pce[1]:
                raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].platform disagrees")
            if _parse_assurance_item(t_chk.get("assurance", 1)) != pce[2]:
                raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].assurance disagrees")
            if t_chk.get("variants", ["default"]) != pce[3]:
                raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].variants disagrees")
            if "max_age_ms" in t_chk:
                if not _is_int(t_chk["max_age_ms"]) or t_chk["max_age_ms"] != pce[5]:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].max_age_ms disagrees")
            elif pce[5] is not None:
                raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].max_age_ms omitted in .wvn/policy.toml")
            if "min_discovered_tests" in t_chk:
                if not _is_int(t_chk["min_discovered_tests"]) or t_chk["min_discovered_tests"] != pce[6]:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].min_discovered_tests disagrees")
            elif pce[6] is not None:
                raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].min_discovered_tests omitted in .wvn/policy.toml")
            # approved_env_fingerprints MUST be explicitly declared in .wvn/policy.toml
            if "approved_env_fingerprints" not in t_chk:
                raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].approved_env_fingerprints is required in .wvn/policy.toml")
            t_envs = t_chk["approved_env_fingerprints"]
            if not isinstance(t_envs, list) or len(t_envs) != len(pce[4]):
                raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].approved_env_fingerprints length mismatch")
            for te_s, pe_d in zip(t_envs, pce[4]):
                eh = pe_d[1].hex()
                if not isinstance(te_s, str) or te_s.lower() not in (eh, f"{pe_d[0]}:{eh}"):
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].approved_env_fingerprints disagrees")
            has_cs_dig = "check_spec_digest" in t_chk
            has_cmd = ("command" in t_chk) or ("command_argv" in t_chk)
            if not (has_cs_dig or has_cmd):
                raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}] must declare check_spec_digest or command")
            if has_cs_dig:
                want_h = pce[0][1].hex()
                want_ah = f"{pce[0][0]}:{want_h}"
                if not isinstance(t_chk["check_spec_digest"], str) or t_chk["check_spec_digest"].lower() not in (want_h, want_ah):
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].check_spec_digest disagrees")
            cs_fields_used = {
                "command", "command_argv", "drivers", "driver_paths", "strict_inputs",
                "is_diff_relative", "git_bundle_base", "idempotent_hermetic_dup_safe",
                "scope_rules", "flake_retries",
            } & set(t_chk.keys())
            if (not has_cs_dig) or cs_fields_used:
                try:
                    cs_raw = resolve_member(repo_id, pce[0], 11, ord_i, vis_pks, allow_future_redaction=False)
                except ValueError:
                    cs_raw = None
                if cs_raw is None:
                    raise ValueError(f"ERR_POLICY_CHECKSPEC_UNAVAILABLE: [checks.{cid}] CheckSpec (kind=11) is absent from pack closure at ordinal {ord_i}")
                cs_obj = cbor_decode(cs_raw)
                validate_check_spec_obj(cs_obj)
                if cs_obj[1] != cid:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}] CheckSpec.check_id disagrees")
                cmd_toml = t_chk.get("command", t_chk.get("command_argv"))
                if cmd_toml is not None:
                    if not (isinstance(cmd_toml, list) and all(isinstance(x, str) for x in cmd_toml)) or list(cs_obj[2]) != cmd_toml:
                        raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}] command disagrees with CheckSpec")
                elif not has_cs_dig:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}] command required when check_spec_digest omitted")
                # Check EVERY CheckSpec boolean/list/int field against TOML or documented defaults!
                want_strict = t_chk.get("strict_inputs", False)
                if not _is_bool(want_strict) or cs_obj[3] != want_strict:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].strict_inputs disagrees with CheckSpec")
                want_diff = t_chk.get("is_diff_relative", False)
                if not _is_bool(want_diff) or cs_obj[4] != want_diff:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].is_diff_relative disagrees with CheckSpec")
                want_gbase = t_chk.get("git_bundle_base", False)
                if not _is_bool(want_gbase) or cs_obj[5] != want_gbase:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].git_bundle_base disagrees with CheckSpec")
                want_idem = t_chk.get("idempotent_hermetic_dup_safe", want_strict)
                if not _is_bool(want_idem) or cs_obj[6] != want_idem:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].idempotent_hermetic_dup_safe disagrees with CheckSpec")
                want_rules = t_chk.get("scope_rules", [])
                if not (isinstance(want_rules, list) and all(isinstance(x, str) for x in want_rules)) or cs_obj[8] != want_rules:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].scope_rules disagrees with CheckSpec")
                want_retries = t_chk.get("flake_retries", 0)
                if not _is_int(want_retries) or cs_obj[10] != want_retries:
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].flake_retries disagrees with CheckSpec")
                if not has_cs_dig and cs_obj[9] not in (None, pce[6]):
                    raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}] CheckSpec.min_discovered_tests disagrees")
                drv_toml = t_chk.get("drivers", t_chk.get("driver_paths"))
                cs_drv_map = {k_d: v_d for k_d, v_d in cs_obj[7].items}
                if drv_toml is None:
                    if cs_drv_map:
                        raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}].drivers omitted in .wvn/policy.toml but non-empty in CheckSpec")
                elif isinstance(drv_toml, list):
                    if not has_cs_dig and drv_toml:
                        raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}] drivers list without check_spec_digest cannot pin driver digests; use a drivers table or specify check_spec_digest")
                    if not all(isinstance(x, str) for x in drv_toml) or sorted(drv_toml) != sorted(cs_drv_map.keys()):
                        raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}] drivers disagrees with CheckSpec")
                elif isinstance(drv_toml, dict):
                    if set(drv_toml.keys()) != set(cs_drv_map.keys()):
                        raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}] drivers keys disagree with CheckSpec")
                    for dk_t, dv_t in drv_toml.items():
                        drv_dig, drv_exe = cs_drv_map[dk_t]
                        dh = drv_dig[1].hex()
                        want_strs = (dh, f"{drv_dig[0]}:{dh}")
                        if isinstance(dv_t, str):
                            if dv_t.lower() not in want_strs or drv_exe is not True:
                                raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}] bare driver digest requires executable=true and matching digest")
                        elif isinstance(dv_t, dict):
                            if set(dv_t.keys()) != {"digest", "executable"}:
                                raise ValueError(f"ERR_POLICY_TOML_INVALID: [checks.{cid}] driver table must specify both digest and executable")
                            if not isinstance(dv_t["digest"], str) or dv_t["digest"].lower() not in want_strs:
                                raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}] driver digest disagrees with CheckSpec")
                            if not _is_bool(dv_t["executable"]) or dv_t["executable"] != drv_exe:
                                raise ValueError(f"ERR_POLICY_TOML_CBOR_MISMATCH: [checks.{cid}] driver executable flag disagrees with CheckSpec")
                        else:
                            raise ValueError(f"ERR_POLICY_TOML_INVALID: [checks.{cid}] driver value invalid type")
                else:
                    raise ValueError(f"ERR_POLICY_TOML_INVALID: [checks.{cid}] drivers invalid type")

    def effective_policy_from_tree(
        repo_id: str,
        flat_files: dict[str, tuple[int, Any]],
        file_bytes: dict[str, bytes | None],
        ord_i: int,
        vis_pks: set[str],
        *,
        allow_future_redaction: bool = False,
        skip_toml_check: bool = False,
    ) -> tuple[list | None, list | None]:
        """Derive `(PolicyDigest, PolicyConfig)` directly from `.wvn/policy.cbor` in `Tree`."""
        ralg = repo_hash_algs[repo_id]
        has_cbor = ".wvn/policy.cbor" in flat_files
        has_toml = ".wvn/policy.toml" in flat_files
        if not has_cbor:
            if has_toml and not skip_toml_check:
                raise ValueError("Tree contains .wvn/policy.toml without compiled .wvn/policy.cbor")
            return bootstrap_policy_digest(ralg), BOOTSTRAP_POLICY_OBJ
        ent_tag, ent_val = flat_files[".wvn/policy.cbor"]
        if ent_tag != 0 or ent_val[2] or ent_val[3]:
            raise ValueError(".wvn/policy.cbor must be a non-chunked non-executable regular File")
        raw_pol = file_bytes.get(".wvn/policy.cbor")
        if raw_pol is None:
            if allow_future_redaction:
                return None, None
            raise ValueError(".wvn/policy.cbor cannot be redacted")
        pol_obj = cbor_decode(raw_pol)
        validate_policy_config_bounds(pol_obj)
        pol_dig = domain_digest(b"wvn-policy-v1\x00", raw_pol, ralg)
        k13_raw = resolve_member(repo_id, pol_dig, 13, ord_i, vis_pks, allow_future_redaction=False)
        if k13_raw != raw_pol:
            raise ValueError(".wvn/policy.cbor bytes disagree with .widx PolicyConfig (kind=13)")
        if has_toml and not skip_toml_check:
            tent_tag, tent_val = flat_files[".wvn/policy.toml"]
            if tent_tag != 0 or tent_val[2] or tent_val[3]:
                raise ValueError(".wvn/policy.toml must be a non-chunked non-executable regular File")
            raw_toml = file_bytes.get(".wvn/policy.toml")
            if raw_toml is not None:
                _verify_policy_toml_consistency(repo_id, raw_toml, pol_obj, ord_i, vis_pks)
        return pol_dig, pol_obj

    def compute_scope_digest_for_tree(
        repo_id: str,
        cand_tree: list,
        flat_files: dict[str, tuple[int, Any]],
        total_dirs: int,
        cspec_obj: list,
    ) -> list:
        ralg = repo_hash_algs[repo_id]
        strict_in = cspec_obj[3]
        rules = cspec_obj[8]
        if not strict_in:
            sman_cbor = cbor_encode([1, True, [cand_tree], len(flat_files), total_dirs])
            return domain_digest(b"wvn-scope-v1\x00", sman_cbor, ralg)

        selected: list[tuple[str, list]] = []
        dir_children: dict[str | None, set[str]] = {None: set()}
        for p in sorted(flat_files.keys()):
            hit = False
            for r in rules:
                neg = r.startswith("!")
                pat = r[1:] if neg else r
                if seg_glob_match(pat, p):
                    hit = not neg
            if hit:
                k, val = flat_files[p]
                if k == 4:
                    raise ValueError("Conflict entry inside strict_inputs scope")
                if k == 0:
                    sc_ent = [0, [val[0], val[3], val[4]]]
                elif k == 1:
                    sc_ent = [1, [val]]
                else:
                    sc_ent = [2, [val]]
                selected.append((p, sc_ent))
                segs = p.split("/")
                parent_d: str | None = None
                for seg in segs:
                    dir_children.setdefault(parent_d, set()).add(seg)
                    parent_d = f"{parent_d}/{seg}" if parent_d else seg
                dir_children.pop(p, None)

        sorted_dirs = sorted(
            [(d, sorted(ch)) for d, ch in dir_children.items()],
            key=lambda x: (b"" if x[0] is None else b"\x01" + x[0].encode("utf-8")),
        )
        _, sdig, _ = pack_scope_manifest_pages(selected, sorted_dirs, ralg)
        return sdig

    def _is_same_change_ancestor(repo_id: str, chg_id: str, anc_rev_b: bytes, desc_rev_b: bytes) -> bool:
        if anc_rev_b == desc_rev_b:
            return True
        vis_r: set[bytes] = set()
        stack = [desc_rev_b]
        while stack:
            cur = stack.pop()
            if cur in vis_r:
                continue
            vis_r.add(cur)
            r_inf = revisions.get((repo_id, cur))
            if r_inf is None or r_inf["change_id"] != chg_id:
                continue
            if cur == anc_rev_b:
                return True
            for p_d in r_inf["parents"]:
                p_inf = revisions.get((repo_id, p_d[1]))
                if p_inf is not None and p_inf["change_id"] == chg_id and p_d[1] not in vis_r:
                    stack.append(p_d[1])
        return False

    def verify_signed_approval_obj(
        s_app: list,
        expected_repo: str,
        expected_chg: str,
        expected_branch: str | None,
        frame_clock: int,
        *,
        is_landing: bool = False,
    ) -> dict[str, Any]:
        app_cbor, auth, sig = s_app
        app = cbor_decode(app_cbor)
        if not (isinstance(app, list) and len(app) == 12):
            raise ValueError("ApprovalRecord v0.27 must have 12 fields (including target_branch)")
        av, arepo, achg, atarget_branch, arev, atree, abase_tree, aactor, asponsor, asp_kind, athread, aat_ms = app
        _req_int(av, 1, 1, "ApprovalRecord.version")
        _req_int(asp_kind, 0, 1, "ApprovalRecord.approver_sponsor_kind")
        dig_tuple(arev)
        dig_tuple(atree)
        if abase_tree is not None:
            dig_tuple(abase_tree)
        _req_sig(sig, "SignedApproval.sig")
        validate_segment_id(arepo, "ApprovalRecord.repo_id")
        validate_segment_id(achg, "ApprovalRecord.change_id")
        validate_slash_id(atarget_branch, "ApprovalRecord.target_branch")
        validate_segment_id(aactor, "ApprovalRecord.approver_actor")
        validate_segment_id(asponsor, "ApprovalRecord.approver_sponsor")
        validate_segment_id(athread, "ApprovalRecord.approver_thread")
        if expected_branch is not None and atarget_branch != expected_branch:
            raise ValueError(f"ERR_APPROVAL_BRANCH_MISMATCH: ApprovalRecord.target_branch {atarget_branch!r} != {expected_branch!r}")
        if arepo != expected_repo or achg != expected_chg or asponsor in revoked_principals or not (_is_int(aat_ms) and 1 <= aat_ms <= frame_clock):
            raise ValueError("invalid ApprovalRecord or revoked sponsor")
        if principal_kind.get(asponsor) != asp_kind:
            raise ValueError("ApprovalRecord approver_sponsor_kind mismatch")
        if not (isinstance(auth, list) and len(auth) == 2 and _is_int(auth[0]) and auth[0] in (0, 1)):
            raise ValueError("malformed ApprovalAuth")
        signing_keys_used: set[tuple[int, bytes]] = set()
        chain_tids_used: set[bytes] = set()
        if auth[0] == 0:
            if aactor != asponsor:
                raise ValueError("direct SignedApproval requires approver_actor == approver_sponsor")
            ak = dig_tuple(auth[1])
            if ak in revoked_keys or ak not in principal_keys.get(asponsor, set()):
                raise ValueError("SignedApproval key revoked or not owned by approver_sponsor")
            pqc_verify(keys[ak], b"wvn-approval-v1\x00", app_cbor, sig, work_dir)
            signing_keys_used.add(ak)
        elif auth[0] == 1:
            if not (isinstance(auth[1], list) and len(auth[1]) == 2):
                raise ValueError("ApprovalAuth::Delegated must be [1, [token_chain, opened_path_rules]]")
            tchain, opened_rules = auth[1]
            iss_map = {k: (iid, keys[k]) for iid, ks in issuer_keys.items() for k in ks}
            tinfo = verify_token_chain_2050(
                tchain, opened_rules, arepo, repo_seeds, repo_hash_algs[arepo],
                iss_map, revoked_keys, revoked_issuers, revoked_principals, revoked_tokens,
                aat_ms, work_dir, required_verb_bit=3,
                seen_presented_tokens=seen_presented_tokens,
                principal_kind=principal_kind, principal_sponsor=principal_sponsor,
                reserved_entity_ids=_reserved_entity_ids_now(),
            )
            if not is_landing:
                # At ApproveRevision (tag 12), token MUST also be currently unexpired at frame_clock!
                for st_chk in tchain:
                    cl_chk = cbor_decode(st_chk[0])
                    if not (cl_chk[12] <= frame_clock < cl_chk[13]):
                        raise ValueError("delegated SignedApproval token expired before ApproveRevision frame")
            else:
                # At CommitLanding (tag 17), token MUST either be currently unexpired at frame_clock
                # OR have been logged via ApproveRevision (tag 12) after any approval withdrawal!
                currently_live = all(
                    cbor_decode(st_chk[0])[12] <= frame_clock < cbor_decode(st_chk[0])[13]
                    for st_chk in tchain
                )
                if not currently_live and (filter_repo is None or arepo == filter_repo):
                    chg_chk = changes.get((arepo, achg))
                    cleared_ord = chg_chk.get("approvals_cleared_ordinal", -1) if chg_chk is not None else -1
                    prior_log = logged_approvals.get((arepo, achg, atarget_branch, cbor_encode(s_app)))
                    if prior_log is None or prior_log[0] <= cleared_ord:
                        raise ValueError("ERR_EXPIRED_TOKEN_APPROVAL: delegated approval token expired without prior logged ApproveRevision")
            if tinfo["holder_pair"] is None:
                raise ValueError("delegated SignedApproval leaf token missing holder_key")
            if tinfo["sponsor_id"] != asponsor or tinfo["actor_id"] != aactor or tinfo["thread_id"] != athread:
                raise ValueError("delegated SignedApproval token sponsor/actor/thread mismatch")
            pqc_verify(tinfo["holder_pair"][1], b"wvn-approval-v1\x00", app_cbor, sig, work_dir)
            signing_keys_used |= set(tinfo["chain_holder_keys"])
            chain_tids_used |= set(tinfo["chain_token_ids"])
        else:
            raise ValueError("unknown ApprovalAuth tag")
        if filter_repo is None or arepo == filter_repo:
            app_rev_info = revisions.get((arepo, dig_tuple(arev)[1]))
            if app_rev_info is None or app_rev_info["change_id"] != achg:
                raise ValueError("ApprovalRecord.approved_rev unknown or belongs to a different Change")
            if aat_ms < app_rev_info["created_at_ms"]:
                raise ValueError("ApprovalRecord.approved_at_ms precedes approved_rev.created_at_ms (back-dated approval!)")
            if atree != app_rev_info["tree_id"] or abase_tree != app_rev_info["base_tree"]:
                raise ValueError("ApprovalRecord approved_tree / approved_base_tree disagrees with approved_rev")
            chg_info = changes.get((arepo, achg))
            if chg_info is None:
                raise ValueError("ApprovalRecord references unknown Change")
            if arev[1] in chg_info["landed_revs"] or aat_ms <= chg_info["last_landed_ms"]:
                raise ValueError("ApprovalRecord covers an already-landed Revision or pre-landing approval after revert")
            if aat_ms <= chg_info.get("approvals_cleared_at_ms", 0):
                raise ValueError("ERR_APPROVAL_WITHDRAWN: SignedApproval predates ChangeLifecycle::WithdrawApprovals")
            if (
                aactor in chg_info["all_actors"]
                or athread in chg_info["all_threads"]
                or bool(signing_keys_used & chg_info.get("all_author_keys", set()))
                or bool(chain_tids_used & chg_info.get("all_token_ids", set()))
            ):
                raise ValueError("self-approval forbidden across cumulative Change actors, threads, keys, and delegated token lineage")
        return {
            "app": app,
            "change_id": achg,
            "target_branch": atarget_branch,
            "approved_rev": arev,
            "approved_tree": atree,
            "approved_base_tree": abase_tree,
            "approver_actor": aactor,
            "approver_sponsor": asponsor,
            "approver_sponsor_kind": asp_kind,
            "approver_thread": athread,
            "approved_at_ms": aat_ms,
        }

    def _lookup_env_fp_rec(repo_id: str, efp_dig: list, ord_i: int, vis_pks: set[str]) -> tuple[list, dict | None] | None:
        """Resolve EnvFingerprint (kind=12) & SaltedEnvMap STRICTLY from packs active at ord_i (never future frames!)."""
        try:
            efp_raw = resolve_member(repo_id, efp_dig, 12, ord_i, vis_pks, allow_future_redaction=False)
        except ValueError:
            return None
        if efp_raw is None:
            return None
        e_obj = cbor_decode(efp_raw)
        validate_env_fp_obj(e_obj)
        if e_obj[2] is None:
            return (e_obj, {})
        try:
            eb_raw = resolve_member(repo_id, e_obj[2], 3, ord_i, vis_pks, allow_future_redaction=True)
        except ValueError:
            return None
        if eb_raw is None:
            return (e_obj, None)
        bdec = cbor_decode(eb_raw)
        return (e_obj, validate_salted_env_map(bdec))

    def _env_fp_matches_approved(repo_id: str, got_efp_dig: list, app_envs: list[list], ord_i: int, vis_pks: set[str]) -> bool:
        if got_efp_dig in app_envs:
            return True
        got_rec = _lookup_env_fp_rec(repo_id, got_efp_dig, ord_i, vis_pks)
        if got_rec is None:
            return False
        got_obj, got_map = got_rec
        live_red_e = live_redacted_by_repo.get(repo_id, set())
        if got_obj[2] is not None and got_obj[2][1] in live_red_e:
            return False
        got_future_red = (
            got_obj[2] is not None and got_map is None
            and redacted_at_ordinal.get((repo_id, got_obj[2][1]), -1) > ord_i
        )
        if got_map is None and not got_future_red:
            return False
        for ae_dig in app_envs:
            if dig_tuple(ae_dig)[0] != got_efp_dig[0]:
                continue
            ae_rec = _lookup_env_fp_rec(repo_id, ae_dig, ord_i, vis_pks)
            if ae_rec is None:
                continue
            ae_obj, ae_map = ae_rec
            if ae_obj[2] is not None and ae_obj[2][1] in live_red_e:
                continue
            if not (
                got_obj[1] == ae_obj[1] and got_obj[3] == ae_obj[3]
                and got_obj[4] == ae_obj[4] and got_obj[5] == ae_obj[5]
            ):
                continue
            if got_map is not None and ae_map is not None:
                if got_map == ae_map:
                    return True
            else:
                ae_future_red = (
                    ae_obj[2] is not None and ae_map is None
                    and redacted_at_ordinal.get((repo_id, ae_obj[2][1]), -1) > ord_i
                )
                if (got_obj[2] is not None) == (ae_obj[2] is not None) and (got_map is not None or got_future_red) and (ae_map is not None or ae_future_red):
                    return True
        return False

    def check_satisfied_11(
        repo_id: str,
        base_tree: list | None,
        base_flat: dict[str, tuple[int, Any]] | None,
        base_dirs: int,
        cand_tree: list,
        cand_flat: dict[str, tuple[int, Any]],
        cand_dirs: int,
        check_id: str,
        pol_chk: list,
        rec_entry: dict[str, Any],
        now_ms: int,
        *,
        expected_upstream_binding: list | None = None,
        min_assurance: int = 0,
        ord_i: int | None = None,
        vis_pks: set[str] | None = None,
    ) -> bool:
        """All 11 numbered CheckSatisfied conditions (including variant, strict_inputs, branch assurance & upstream_binding)."""
        cspec_dig, plat, assur, variants, app_envs, max_age, min_tests = pol_chk
        r = rec_entry["payload"]
        cspec = rec_entry["cspec"]
        if (
            r[1] != repo_id or r[3] != check_id or r[4] != cspec_dig
            or r[6] != plat or r[5] != assur or r[5] < min_assurance or r[7] not in variants or r[11] != cspec[3]
            or r[22] != expected_upstream_binding
        ):
            return False
        rk = dig_tuple(r[2])
        run_id = rec_entry["runner_id"]
        if run_id in revoked_runners or rk in revoked_keys or rk not in runner_keys.get(run_id, set()):
            return False
        if repo_id not in runner_repos.get(run_id, set()):
            return False
        use_ord = cur_ord_idx if ord_i is None else ord_i
        use_vis = set(active_packs.get(repo_id, {}).keys()) if vis_pks is None else vis_pks
        if not _env_fp_matches_approved(repo_id, r[13], app_envs, use_ord, use_vis):
            return False
        if r[21] > now_ms:
            return False
        if max_age is not None and (now_ms - r[21]) > max_age:
            return False
        want_taint = repo_taint_epoch.get(repo_id, 0) + scope_taint_gen.get((repo_id, r[9][1]), 0)
        if r[12] != want_taint:
            return False
        want_sdig = compute_scope_digest_for_tree(repo_id, cand_tree, cand_flat, cand_dirs, cspec)
        if r[9] != want_sdig:
            return False
        if any(m in live_redacted_by_repo.get(repo_id, set()) for m in rec_entry["artifact_blob_ids"]):
            return False
        if cspec[4]:
            if base_tree is None or base_flat is None:
                return False
            if r[10] != compute_scope_digest_for_tree(repo_id, base_tree, base_flat, base_dirs, cspec):
                return False
        else:
            if r[10] is not None:
                return False
        eff_min = min_tests if min_tests is not None else cspec[9]
        if eff_min is not None and r[17] < eff_min:
            return False
        if r[14] != 0 or not r[15] or not r[16]:
            return False
        if r[8] == cand_tree:
            return True
        if not cspec[3]:
            return False
        sq = scope_quals.get((repo_id, check_id, cspec_dig[1], plat, assur))
        if sq is None:
            return False
        if any(sk in revoked_keys or rn in revoked_runners or repo_id not in runner_repos.get(rn, set()) for sk, rn in sq["signers"]):
            return False
        if repo_taint_epoch.get(repo_id, 0) != sq["repo_taint_at_qual"]:
            return False
        return True

    # ------------------------------------------------------------------------
    # Frame-by-frame traversal
    # ------------------------------------------------------------------------
    for ord_idx, item in enumerate(filtered_frames):
        cur_ord_idx = ord_idx
        hdr_cbor, w_kid, w_sig, slots = item
        hdr = cbor_decode(hdr_cbor)
        if not (isinstance(hdr, list) and len(hdr) == 8):
            raise ValueError(f"frame {ord_idx} malformed FrameHeader")
        hv, h_ord, h_prev, h_ep, h_node, h_clock, h_cnt, h_root = hdr
        validate_segment_id(h_node, "FrameHeader.writer_node_id")
        frame_alg, _ = dig_tuple(h_root)
        if (
            not _is_int(hv) or hv != 1 or not _is_int(h_ord) or h_ord != ord_idx or h_ord >= MAX_ORDINAL_EXCLUSIVE
            or not _is_int(h_ep) or not (1 <= h_ep < M_SQL_MAX)
            or h_prev != prev_fdig or not _is_int(h_cnt) or h_cnt != len(slots) or not (1 <= h_cnt <= 64)
            or not _is_int(h_clock) or not (0 <= h_clock < MAX_CLOCK_EXCLUSIVE)
        ):
            raise ValueError(f"frame {ord_idx} header bounds/chain/count mismatch")
        fdig = domain_digest(b"wvn-jframe-v1\x00", hdr_cbor, frame_alg)
        if ord_idx == 0 and fdig != genesis_anchor:
            raise ValueError("genesis_frame_0_digest mismatch")

        leaves = []
        disclosed_entries: list[list] = []
        withheld_count = 0
        for s_idx, sl in enumerate(slots):
            if not (isinstance(sl, list) and len(sl) == 2 and _is_int(sl[0])):
                raise ValueError("malformed BundleFrameSlot")
            if sl[0] == 0:
                ent = sl[1]
                if not (isinstance(ent, list) and len(ent) == 3 and _is_int(ent[1])):
                    raise ValueError("malformed disclosed LogEntry")
                if not (0 <= ent[1] <= 21):
                    raise ValueError(f"unknown LogEntry tag {ent[1]} (JournalFrame v1 fail-closed)")
                if ord_idx > 0 and ent[1] == 0:
                    raise ValueError("GenesisBootstrap (tag 0) forbidden at ordinal > 0")
                if filter_repo is not None and ent[0] is not None and ent[0] != filter_repo:
                    raise ValueError(f"cross-repo disclosure in filtered bundle: {ent[0]!r}")
                leaves.append(entry_leaf_digest(ord_idx, s_idx, ent, repo_seeds, frame_alg))
                disclosed_entries.append(ent)
            elif sl[0] == 1:
                if filter_repo is None:
                    raise ValueError("withheld stub forbidden in full raw/unfiltered verification")
                if not (isinstance(sl[1], list) and len(sl[1]) == 2):
                    raise ValueError("withheld BundleFrameSlot must be [1, [scope_tag, body_digest]]")
                stag, bdig = sl[1]
                if dig_tuple(stag)[0] != frame_alg or dig_tuple(bdig)[0] != frame_alg:
                    raise ValueError("withheld stub HashAlg disagrees with frame entries_root")
                if stag == compute_scope_tag(ord_idx, s_idx, None, repo_seeds, frame_alg):
                    raise ValueError("ILLEGAL OMISSION: global (scope_repo == null) entry hidden behind stub")
                if stag == compute_scope_tag(ord_idx, s_idx, filter_repo, repo_seeds, frame_alg):
                    raise ValueError(f"ILLEGAL OMISSION: {filter_repo!r} entry hidden behind stub")
                leaves.append(entry_leaf_from_parts(s_idx, stag, bdig, frame_alg))
                withheld_count += 1
            else:
                raise ValueError("unknown BundleFrameSlot tag")
        if merkle_entries_root(leaves, frame_alg) != h_root:
            raise ValueError(f"frame {ord_idx} entries_root Merkle verification failed")
        if filter_repo is None:
            # Universal ProjectionBudget.complete check (`PS-WIRE-JF-01`, `S06`): bare, full, other & every repo projection <= 16 MiB!
            if len(cbor_encode([hdr_cbor, w_kid, w_sig, disclosed_entries])) > MAX_JOURNAL_FRAME_BYTES:
                raise ValueError("ERR_JOURNAL_FRAME_TOO_LARGE: bare SignedJournalFrame exceeds 16 MiB cap")
            frame_stags = [compute_scope_tag(ord_idx, i_s, e_s[0], repo_seeds, frame_alg) for i_s, e_s in enumerate(disclosed_entries)]
            frame_bdigs = [entry_body_digest(ord_idx, i_s, e_s, repo_seeds, frame_alg) for i_s, e_s in enumerate(disclosed_entries)]
            proj_classes: list[tuple[str, str | None]] = [("full", None), ("other", None)] + [
                ("repo", r_s) for r_s in sorted({e_s[0] for e_s in disclosed_entries if e_s[0] is not None})
            ]
            for pkind_c, prepo_c in proj_classes:
                if pkind_c == "full":
                    pslots = [[0, e_s] for e_s in disclosed_entries]
                elif pkind_c == "other":
                    pslots = [
                        [0, e_s] if e_s[0] is None else [1, [frame_stags[i_s], frame_bdigs[i_s]]]
                        for i_s, e_s in enumerate(disclosed_entries)
                    ]
                else:
                    pslots = [
                        [0, e_s] if e_s[0] in (None, prepo_c) else [1, [frame_stags[i_s], frame_bdigs[i_s]]]
                        for i_s, e_s in enumerate(disclosed_entries)
                    ]
                if len(cbor_encode([hdr_cbor, w_kid, w_sig, pslots])) > MAX_JOURNAL_FRAME_BYTES:
                    raise ValueError("ERR_JOURNAL_FRAME_TOO_LARGE: projected bundle frame exceeds 16 MiB cap")
        if disclosed_entries:
            iss_owner_map = {k: iid for iid, ks in issuer_keys.items() for k in ks}
            ev_signers_map: dict[tuple[str, bytes], list[tuple[str, tuple[int, bytes]]]] = {}
            for (r_ev, id_ev), rec_ev in receipts.items():
                pair_ev = (rec_ev["runner_id"], rec_ev["signer_key"])
                ev_signers_map[(r_ev, id_ev)] = [pair_ev]
                all_r_lst = ev_signers_map.setdefault((r_ev, b"__ALL_RECEIPTS__"), [])
                if pair_ev not in all_r_lst:
                    all_r_lst.append(pair_ev)
            for (r_ev, id_ev), set_ev in settlements.items():
                ev_signers_map[(r_ev, id_ev)] = [(set_ev["runner_id"], set_ev["signer_key"])]
            for (r_sq, _, _, _, _), sq_ev in scope_quals.items():
                lst = ev_signers_map.setdefault((r_sq, b"__ALL_QUALS__"), [])
                for sk_q, rn_q in sq_ev["signers"]:
                    if (rn_q, sk_q) not in lst:
                        lst.append((rn_q, sk_q))
            ext_op_map: dict[tuple[str, int, str, int], tuple[int, bytes]] = {
                jk_e: dig_tuple(dj_e["lease_inputs"][8])
                for jk_e, dj_e in dispatched_jobs.items()
                if jk_e[1] == 3 and dj_e["lease_inputs"][8] is not None
            }
            for e_s in disclosed_entries:
                if e_s[1] == 14 and e_s[0] in repos and isinstance(e_s[2], list) and len(e_s[2]) == 6 and e_s[2][1][1] == 3:
                    sid_s, orig_s, _, _, _, added_s = e_s[2]
                    vis_s = set(active_packs.get(e_s[0], {}).keys()) | {pm_s[0] for pm_s in added_s if isinstance(pm_s, list) and pm_s}
                    try:
                        s_raw_pre = resolve_member(e_s[0], sid_s, 8, ord_idx, vis_s, allow_future_redaction=False)
                        if s_raw_pre is not None:
                            spay_pre = cbor_decode(cbor_decode(s_raw_pre)[0])
                            if isinstance(spay_pre, list) and len(spay_pre) == 4 and spay_pre[2][8] is not None:
                                ext_op_map[(e_s[0], 3, orig_s[2], orig_s[3])] = dig_tuple(spay_pre[2][8])
                    except Exception:
                        pass
            q_caller_reads: dict[tuple[str, str, str], set[tuple]] = {}
            for qk_c, qv_c in queue_entries.items():
                eq_c = qv_c.get("enqueued_by")
                if eq_c is not None:
                    r_qc: set[tuple] = {("Principal", eq_c["sponsor"])} | _role_reads_for(qk_c[0], eq_c["sponsor"], ROLE_PERMS_QUEUE)
                    for a_qc in eq_c.get("actors", ()):
                        r_qc.add(("Principal", a_qc))
                    for k_qc in eq_c["keys"]:
                        r_qc.add(("GlobalKey", k_qc))
                    for t_qc in eq_c["tokens"]:
                        r_qc.add(("TokenChain", t_qc))
                    for i_qc in eq_c["issuers"]:
                        r_qc.add(("KeyOwner", 1, i_qc))
                    q_caller_reads[qk_c] = r_qc
            frame_consumed_groups: set[str] = set()
            for e_cg_scan in disclosed_entries:
                if (
                    isinstance(e_cg_scan, list) and len(e_cg_scan) == 3 and e_cg_scan[1] == 17
                    and isinstance(e_cg_scan[2], list) and len(e_cg_scan[2]) >= 2
                    and isinstance(e_cg_scan[2][1], list) and len(e_cg_scan[2][1]) >= 6
                    and isinstance(e_cg_scan[2][1][5], list)
                ):
                    cg_repo, cg_br = e_cg_scan[2][1][0], e_cg_scan[2][1][1]
                    for cg_it in e_cg_scan[2][1][5]:
                        if isinstance(cg_it, list) and cg_it:
                            cg_qe = queue_entries.get((cg_repo, cg_br, cg_it[0]))
                            if cg_qe is not None and cg_qe["co_land_group"] is not None:
                                frame_consumed_groups.add(cg_qe["co_land_group"][0])
            assert_frame_disjoint(
                disclosed_entries, iss_owner_map, ev_signers_map,
                frame_node_id=h_node, external_op_by_attempt=ext_op_map,
                queue_caller_reads=q_caller_reads, consumed_coland_groups=frame_consumed_groups,
            )

        if ord_idx == 0:
            if len(disclosed_entries) != 1 or disclosed_entries[0][0] is not None or disclosed_entries[0][1] != 0 or h_ep != 1:
                raise ValueError("frame 0 must be singleton GenesisBootstrap at epoch 1")
            gbody = disclosed_entries[0][2]
            if not (isinstance(gbody, list) and len(gbody) == 10):
                raise ValueError("malformed GenesisBootstrap")
            root_pid, root_kind, root_kid, root_vk, iss_id, iss_kid, iss_vk, init_node, init_nkid, init_nvk = gbody
            _req_int(root_kind, 0, 1, "GenesisBootstrap.root_kind")
            validate_segment_id(root_pid, "GenesisBootstrap.root_principal_id")
            validate_segment_id(iss_id, "GenesisBootstrap.initial_issuer_id")
            validate_segment_id(init_node, "GenesisBootstrap.initial_node_id")
            rk = reg_key(root_kid, root_vk)
            ik = reg_key(iss_kid, iss_vk)
            nk = reg_key(init_nkid, init_nvk)
            principal_keys[root_pid] = {rk}
            principal_kind[root_pid] = root_kind
            principal_sponsor[root_pid] = root_pid
            roles[(None, root_pid)] = {0}
            issuer_keys[iss_id] = {ik}
            node_keys[init_node] = {nk}
            for g_id in (root_pid, iss_id, init_node):
                if g_id in seen_global_ids:
                    raise ValueError(f"duplicate GenesisBootstrap global identity {g_id!r}")
                seen_global_ids.add(g_id)
            epoch_owner[1] = init_node
            if h_node != init_node or w_kid != init_nkid:
                raise ValueError("genesis writer_node_id/key mismatch")
            pqc_verify(keys[nk], b"wvn-jframe-sig-v1\x00", hdr_cbor, w_sig, work_dir)
            frame_digests.append(fdig)
            prev_fdig = fdig
            prev_clock = h_clock
            continue

        # Clock monotonicity & bounded autonomous clock step (`PS-MUT-00` + clock parity)
        if h_clock < prev_clock:
            raise ValueError("non-monotonic journal_clock_ms")
        dt = h_clock - prev_clock
        has_advance_clock_quorum = (
            len(disclosed_entries) == 1 and disclosed_entries[0][1] == 9
            and len(disclosed_entries[0][2]) == 6 and len(disclosed_entries[0][2][5]) > 0
        )

        def _entry_has_live_global_admin_cmd(e_chk: list) -> bool:
            etag_c, ebody_c = e_chk[1], e_chk[2]
            if etag_c == 9:
                return isinstance(ebody_c, list) and len(ebody_c) == 6 and len(ebody_c[5]) > 0
            if etag_c == 20:
                return isinstance(ebody_c, list) and len(ebody_c) >= 5 and len(ebody_c[4]) > 0
            if etag_c in (2, 3, 4, 5, 6, 7, 8) and isinstance(ebody_c, list) and ebody_c:
                cmd_obj = cbor_decode(ebody_c[0][0])
                sp_c = cmd_obj[2]
                return sp_c not in revoked_principals and (0 in roles.get((None, sp_c), set()))
            return False

        has_global_admin_cmd = has_advance_clock_quorum or any(_entry_has_live_global_admin_cmd(e) for e in disclosed_entries)
        is_autonomous_only = (withheld_count == 0) and all(
            e[1] in (1, 13, 14)
            or (e[1] == 9 and not (len(e[2]) == 6 and e[2][5]))
            or (e[1] == 10 and e[2][12][0] == 2)
            or (e[1] == 16 and e[2][5][0] == 2)
            or (e[1] == 17 and e[2][6][0] == 2)
            or (e[1] == 18 and e[2][0] == 1)
            or (e[1] == 21 and e[2][7] is None)
            for e in disclosed_entries
        )
        if not has_advance_clock_quorum:
            if dt > MAX_SINGLE_FRAME_CLOCK_JUMP_MS:
                raise ValueError("ERR_CLOCK_JUMP_TOO_LARGE: > 24h jump requires GlobalAdmin AdvanceClock")
            if is_autonomous_only and dt > MAX_AUTONOMOUS_CLOCK_STEP_MS:
                raise ValueError("ERR_AUTONOMOUS_CLOCK_JUMP_TOO_LARGE: autonomous/checkpoint frame jumped > 1h without client/admin signature")
            if (
                withheld_count == 0 and prev_withheld_count == 0
                and dt > MAX_CONSECUTIVE_UNSIGNED_JUMP_MS and prev_big_jump and not has_global_admin_cmd
            ):
                raise ValueError("ERR_CONSECUTIVE_CLOCK_JUMP: consecutive > 12h jumps require GlobalAdmin command")

        is_claim = len(disclosed_entries) == 1 and disclosed_entries[0][1] == 1
        if is_claim:
            if len(slots) != 1 or disclosed_entries[0][0] is not None:
                raise ValueError("ClaimWriterEpoch must be global singleton")
            if not (isinstance(disclosed_entries[0][2], list) and len(disclosed_entries[0][2]) == 3):
                raise ValueError("malformed ClaimWriterEpoch")
            new_ep, new_node, claim_reason = disclosed_entries[0][2]
            _req_int(new_ep, 1, M_SQL_MAX - 1, "ClaimWriterEpoch.new_writer_epoch")
            validate_segment_id(new_node, "ClaimWriterEpoch.node_id")
            _req_utf8(claim_reason, 1, 512, "ClaimWriterEpoch.reason")
            if new_ep != cur_epoch + 1 or h_ep != new_ep or h_node != new_node or h_clock < prev_clock + WRITER_READ_LEASE_MS:
                raise ValueError("ClaimWriterEpoch epoch/node/10s-lease-fence violation")
            cur_epoch = new_ep
            epoch_owner[cur_epoch] = new_node
        else:
            if h_ep != cur_epoch or h_node != epoch_owner.get(cur_epoch):
                raise ValueError("writer_epoch or writer_node_id does not match single epoch_owner")

        owner_node = epoch_owner[cur_epoch]
        wk = dig_tuple(w_kid)
        if owner_node in revoked_nodes or wk in revoked_keys or wk not in node_keys.get(owner_node, set()):
            raise ValueError("SignedJournalFrame writer_key_id not active on epoch_owner WriterNode")
        pqc_verify(keys[wk], b"wvn-jframe-sig-v1\x00", hdr_cbor, w_sig, work_dir)

        pre_pack_keys = {r: set(pmap.keys()) for r, pmap in active_packs.items()}
        pre_frame_queue_entries = dict(queue_entries)
        groups_landed_in_frame: set[str] = set()
        # Pre-compute co-landed changes and repositories in this frame keyed by `landing_group_id`
        frame_landed_items_by_lg: dict[str, list[tuple[str, str, str]]] = {}
        frame_landed_by_lg: dict[str, dict[tuple[str, str], list]] = {}
        for d_srepo, d_tag, d_body in disclosed_entries:
            if d_tag == 17 and isinstance(d_body, list) and len(d_body) >= 2 and isinstance(d_body[1], list) and len(d_body[1]) >= 6:
                d_lg = d_body[0]
                d_win = d_body[1]
                frame_landed_by_lg.setdefault(d_lg, {})[(d_win[0], d_win[1])] = d_win
                for d_it in d_win[5]:
                    frame_landed_items_by_lg.setdefault(d_lg, []).append((d_win[0], d_win[1], d_it[0]))

        def _is_head_landed(c_obj_s: dict[str, Any] | None) -> bool:
            """True iff any current head of Change has already landed (allows unlanded follow-up/backport revisions while protecting landed heads even if divergent)."""
            return (
                c_obj_s is not None
                and any(h_s[1] in c_obj_s["landed_revs"] for h_s in c_obj_s["heads"])
            )

        def _restore_change_status(r_id: str, chg_id_s: str) -> int:
            """Deterministic Ring 0 Change.status after removing a queue entry (checks current head, never invents stale Approved)."""
            c_obj_s = changes.get((r_id, chg_id_s))
            if c_obj_s is None:
                return 0
            if _is_head_landed(c_obj_s):
                return 5
            if c_obj_s["status"] == 7:
                return 7
            if any(qr_x == r_id and qc_x == chg_id_s for (qr_x, _, qc_x) in queue_entries):
                return 4
            if len(c_obj_s["heads"]) > 1:
                return 2
            if not c_obj_s["heads"]:
                return 0
            cur_head_b = c_obj_s["heads"][0][1]
            cleared_o = c_obj_s.get("approvals_cleared_ordinal", -1)
            has_live_ap = False
            for (ra_x, ca_x, _, app_bytes_x), (ord_ax, _) in logged_approvals.items():
                if ra_x == r_id and ca_x == chg_id_s and ord_ax > cleared_o:
                    ap_outer_x = cbor_decode(app_bytes_x)
                    ap_pay_x = cbor_decode(ap_outer_x[0])
                    if ap_pay_x[4][1] == cur_head_b:
                        has_live_ap = True
                        break
            return 3 if has_live_ap else 1

        for scope_repo, tag, body in disclosed_entries:
            if scope_repo is not None:
                validate_segment_id(scope_repo, "LogEntry.scope_repo")
            if tag == 1:
                continue
            elif tag == 2:
                _, cbody = check_admin_cmd(body[0], 2, h_ep, h_clock, scope_repo)
                rid, halg, rseed = cbody
                validate_segment_id(rid, "CreateRepository.repo_id")
                if scope_repo != rid or rid in repos or rid in seen_global_ids or not (_is_int(halg) and halg in (1, 2, 3)) or not (isinstance(rseed, bytes) and len(rseed) == 32):
                    raise ValueError("bad CreateRepository")
                seen_global_ids.add(rid)
                repos.add(rid)
                repo_hash_algs[rid] = halg
                active_packs.setdefault(rid, {})
                pre_pack_keys.setdefault(rid, set())
                repo_taint_epoch[rid] = 0
                next_qadm_id_by_repo[rid] = 1
            elif tag == 3:
                _, cbody = check_admin_cmd(body[0], 3, h_ep, h_clock, scope_repo)
                pid, akind, root_sp, ikey = cbody
                validate_segment_id(pid, "EnrollPrincipal.principal_id")
                validate_segment_id(root_sp, "EnrollPrincipal.root_sponsor_id")
                if scope_repo is not None or pid in principal_kind or pid in seen_global_ids or not (_is_int(akind) and akind in (0, 1, 2)):
                    raise ValueError("bad EnrollPrincipal")
                seen_global_ids.add(pid)
                if akind in (0, 1):
                    if root_sp != pid or ikey is None:
                        raise ValueError("Human/Fleet principal must self-sponsor with initial_key")
                else:
                    if root_sp not in principal_kind or principal_kind[root_sp] not in (0, 1) or root_sp in revoked_principals or ikey is not None:
                        raise ValueError("AgentActor must name a live Human|Fleet sponsor and initial_key == null")
                principal_kind[pid] = akind
                principal_sponsor[pid] = root_sp
                principal_keys[pid] = set()
                if ikey is not None:
                    principal_keys[pid].add(reg_key(ikey[0], ikey[1]))
            elif tag == 4:
                inner_cmd = cbor_decode(body[0][0])
                sub_kind, sub_id = inner_cmd[6][1][0]
                _req_int(sub_kind, 0, 3, "RotateKey.subject_kind")
                validate_segment_id(sub_id, "RotateKey.subject_id")
                _, cbody = check_admin_cmd(body[0], 4, h_ep, h_clock, scope_repo, self_owner=(sub_kind, sub_id))
                (sk, sid), add_k, rev_k = cbody
                _req_int(sk, 0, 3, "RotateKey.subject_kind")
                table = {0: principal_keys, 1: issuer_keys, 2: runner_keys, 3: node_keys}[sk]
                if scope_repo is not None or sid not in table:
                    raise ValueError("RotateKey unknown subject")
                if add_k is not None:
                    table[sid].add(reg_key(add_k[0], add_k[1]))
                if rev_k is not None:
                    rk = dig_tuple(rev_k)
                    if rk not in table[sid]:
                        raise ValueError("RotateKey revoking non-member key")
                    revoked_keys.add(rk)
                live_k = [k for k in table[sid] if k not in revoked_keys]
                if not (1 <= len(live_k) <= 8):
                    raise ValueError("RotateKey must preserve 1..8 active keys")
            elif tag == 5:
                _, cbody = check_admin_cmd(body[0], 5, h_ep, h_clock, scope_repo)
                sk, sb = cbody
                _req_int(sk, 0, 1, "EnrollIssuerOrNode.kind")
                validate_segment_id(sb[0], "EnrollIssuerOrNode.id")
                if scope_repo is not None or sb[0] in seen_global_ids:
                    raise ValueError("EnrollIssuerOrNode scope_repo must be null and id fresh")
                seen_global_ids.add(sb[0])
                if sk == 0 and sb[0] not in issuer_keys:
                    issuer_keys[sb[0]] = {reg_key(sb[1], sb[2])}
                elif sk == 1 and sb[0] not in node_keys:
                    node_keys[sb[0]] = {reg_key(sb[1], sb[2])}
                else:
                    raise ValueError("bad or duplicate EnrollIssuerOrNode")
            elif tag == 6:
                _, cbody = check_admin_cmd(body[0], 6, h_ep, h_clock, scope_repo)
                run_id, rkid, rvk, plat, assur = cbody
                validate_segment_id(run_id, "EnrollRunnerSigner.runner_id")
                validate_segment_id(plat, "EnrollRunnerSigner.platform")
                if scope_repo is not None or run_id in runner_keys or run_id in seen_global_ids or not (_is_int(assur) and assur in (0, 1)):
                    raise ValueError("bad EnrollRunnerSigner")
                seen_global_ids.add(run_id)
                runner_keys[run_id] = {reg_key(rkid, rvk)}
                runner_info[run_id] = (plat, assur)
                runner_repos[run_id] = set()
            elif tag == 7:
                inner_cmd = cbor_decode(body[0][0])
                gk, gb = inner_cmd[6][1]
                _req_int(gk, 0, 2, "SetAccessGrant.grant_kind")
                if gk == 0:
                    if not (isinstance(gb, list) and len(gb) == 4):
                        raise ValueError("SetAccessGrant::SetRole must have 4 fields")
                    grant, target_repo, pid, role_id = gb
                    _req_bool(grant, "SetRole.grant")
                    if target_repo is not None:
                        validate_segment_id(target_repo, "SetAccessGrant.repo_id")
                    validate_segment_id(pid, "SetAccessGrant.principal_id")
                    _req_int(role_id, 0, 5, "SetRole.role_id")
                    if scope_repo != target_repo:
                        raise ValueError("SetAccessGrant scope_repo mismatch")
                    allow_ra = target_repo if role_id in (2, 3, 4, 5) else None
                    check_admin_cmd(body[0], 7, h_ep, h_clock, scope_repo, allow_repo_admin=allow_ra)
                    if pid not in principal_kind:
                        raise ValueError("SetAccessGrant unknown principal")
                    if target_repo is not None and target_repo not in repos:
                        raise ValueError("SetAccessGrant unknown repo")
                    rset = roles.setdefault((target_repo, pid), set())
                    (rset.add if grant else rset.discard)(role_id)
                elif gk == 1:
                    if not (isinstance(gb, list) and len(gb) == 3):
                        raise ValueError("SetAccessGrant::SetRunnerRepo must have 3 fields")
                    allow, rrepo, run_id = gb
                    _req_bool(allow, "SetRunnerRepo.allow")
                    validate_segment_id(rrepo, "SetRunnerRepo.repo_id")
                    validate_segment_id(run_id, "SetRunnerRepo.runner_id")
                    if scope_repo != rrepo:
                        raise ValueError("SetRunnerRepo scope_repo mismatch")
                    check_admin_cmd(body[0], 7, h_ep, h_clock, scope_repo, allow_repo_admin=rrepo)
                    if rrepo not in repos or run_id not in runner_keys:
                        raise ValueError("SetRunnerRepo unknown repo or runner")
                    rset = runner_repos.setdefault(run_id, set())
                    (rset.add if allow else rset.discard)(rrepo)
                else:
                    if not (isinstance(gb, list) and len(gb) == 2):
                        raise ValueError("SetAccessGrant::SetPrimaryBranch must have 2 fields [repo_id, primary_branch]")
                    p_repo, p_br = gb
                    validate_segment_id(p_repo, "SetPrimaryBranch.repo_id")
                    validate_slash_id(p_br, "SetPrimaryBranch.primary_branch")
                    if scope_repo != p_repo:
                        raise ValueError("SetPrimaryBranch scope_repo mismatch")
                    check_admin_cmd(body[0], 7, h_ep, h_clock, scope_repo, allow_repo_admin=None)
                    if p_repo not in repos or branch_tips.get((p_repo, p_br)) is None:
                        raise ValueError("SetPrimaryBranch requires an existing already-landed branch in repo")
                    repo_primary_branch[p_repo] = p_br
            elif tag == 8:
                _, cbody = check_admin_cmd(body[0], 8, h_ep, h_clock, scope_repo)
                if scope_repo is not None or not (isinstance(cbody, list) and len(cbody) == 2 and isinstance(cbody[0], list) and len(cbody[0]) == 2):
                    raise ValueError("RevokeIdentity must have scope_repo == null and 2-field body")
                (sk, sv), rev_reason = cbody
                _req_int(sk, 0, 5, "RevokeSubject.kind")
                _req_utf8(rev_reason, 1, 1024, "RevokeIdentity.reason")
                if sk == 0:
                    revoked_keys.add(dig_tuple(sv))
                elif sk == 1:
                    validate_segment_id(sv, "RevokeIdentity.principal_id")
                    revoked_principals.add(sv)
                elif sk == 2:
                    if not (isinstance(sv, list) and len(sv) == 2):
                        raise ValueError("RevokeIdentity Runner subject must be [runner_id, confirm_terminated]")
                    validate_segment_id(sv[0], "RevokeIdentity.runner_id")
                    _req_bool(sv[1], "RevokeIdentity.confirm_terminated")
                    revoked_runners.add(sv[0])
                elif sk == 3:
                    _req_bytes(sv, 16, 16, "RevokeIdentity.token_id")
                    revoked_tokens.add(sv)
                elif sk == 4:
                    validate_segment_id(sv, "RevokeIdentity.issuer_id")
                    revoked_issuers.add(sv)
                elif sk == 5:
                    validate_segment_id(sv, "RevokeIdentity.node_id")
                    revoked_nodes.add(sv)
            elif tag == 9:
                if not (isinstance(body, list) and len(body) == 6):
                    raise ValueError("PublishCheckpoint v0.25 must have 6 fields (including advance_votes)")
                cov_len, tip_dig, comp_dig, uncomp_dig, cat_ms, adv_votes = body
                dig_tuple(comp_dig)
                dig_tuple(uncomp_dig)
                _req_int(cov_len, 1, ord_idx, "PublishCheckpoint.covered_log_len")
                _req_int(cat_ms, 0, h_clock, "PublishCheckpoint.created_at_ms")
                if scope_repo is not None or not isinstance(adv_votes, list) or len(adv_votes) > 64:
                    raise ValueError("PublishCheckpoint bounds mismatch")
                if frame_digests[cov_len - 1] != tip_dig:
                    raise ValueError("PublishCheckpoint tip_frame_digest does not match journal[covered_log_len - 1]")
                if adv_votes:
                    need = max(1, min(2, len(live_global_admins())))
                    voters = set()
                    for vcmd in adv_votes:
                        vsp, vc = check_admin_cmd(vcmd, 9, h_ep, h_clock, None, record_idem=True)
                        if not (isinstance(vc, list) and len(vc) == 2 and _is_int(vc[0]) and vc[0] == h_clock):
                            raise ValueError("AdvanceClock vote target_clock_ms mismatch")
                        _req_utf8(vc[1], 1, 1024, "AdvanceClock.reason")
                        voters.add(vsp)
                    if len(voters) < need:
                        raise ValueError("AdvanceClock GlobalAdmin quorum not met")
            elif tag == 10:
                if not (isinstance(body, list) and len(body) == 13):
                    raise ValueError("PublishRevision must have 13 fields")
                chg, rev_id, tree_id, intent_id, exp_heads, new_heads, new_st, added, actor, sponsor, idem_k, rhash, cauth = body
                validate_segment_id(chg, "PublishRevision.change_id")
                validate_segment_id(actor, "PublishRevision.actor_id")
                validate_segment_id(sponsor, "PublishRevision.sponsor_id")
                _req_int(new_st, 0, 2, "PublishRevision.new_status")
                if scope_repo is None or scope_repo not in repos or intent_id is None or (sponsor in revoked_principals and sponsor != h_node):
                    raise ValueError("PublishRevision invalid repo/intent/sponsor")
                if not (isinstance(new_heads, list) and 1 <= len(new_heads) <= 16):
                    raise ValueError("PublishRevision new_heads out of 1..16")
                if len(new_heads) > 1:
                    if new_st not in (0, 1, 2):
                        raise ValueError("PublishRevision with > 1 head must have new_status in {0, 1, 2}")
                elif new_st not in (0, 1):
                    raise ValueError("PublishRevision with 1 head must have new_status in {0 (Wip), 1 (Ready)}")
                if not (isinstance(added, list) and 1 <= len(added) <= 256):
                    raise ValueError("PublishRevision added_packs must contain 1..256 packs")
                check_idem_and_req_hash(scope_repo, 10, body, actor, idem_k, rhash)
                vis_pks = set(pre_pack_keys.get(scope_repo, set()))
                for pm in added:
                    register_added_pack(scope_repo, pm, h_ep, ord_idx)
                    active_packs[scope_repo][pm[0]] = pm
                    vis_pks.add(pm[0])
                if filter_repo is None or scope_repo == filter_repo:
                    existing_chg = changes.get((scope_repo, chg))
                    cur_heads = existing_chg["heads"] if existing_chg is not None else []
                    if exp_heads != cur_heads:
                        raise ValueError("PublishRevision expected_heads mismatch")
                    rev_raw = resolve_member(scope_repo, rev_id, 6, ord_idx, vis_pks, allow_future_redaction=False)
                    assert rev_raw is not None
                    rev_hdr = cbor_decode(rev_raw)
                    if not (isinstance(rev_hdr, list) and len(rev_hdr) == 13):
                        raise ValueError("RevisionHeader must have 13 fields")
                    (
                        rv, r_repo, r_chg, r_base, r_parents, r_fcset, r_tree,
                        r_intent, r_is_btip, r_orig, r_desc_blob, r_prov, r_cat,
                    ) = rev_hdr
                    _req_int(rv, 1, 1, "RevisionHeader.version")
                    _req_bool(r_is_btip, "RevisionHeader.is_batch_tip")
                    _req_int(r_orig, 0, 6, "RevisionHeader.origin")
                    _req_int(r_cat, 1, h_clock, "RevisionHeader.created_at_ms")
                    if r_base is not None:
                        dig_tuple(r_base)
                    dig_tuple(r_tree)
                    dig_tuple(r_intent)
                    if r_desc_blob is not None:
                        dig_tuple(r_desc_blob)
                    if (
                        r_repo != scope_repo or r_chg != chg
                        or not _cbor_eq(r_tree, tree_id) or not _cbor_eq(r_intent, intent_id)
                        or r_prov[0] != actor or r_prov[2] != sponsor
                    ):
                        raise ValueError("RevisionHeader disagrees with PublishRevision log entry")
                    allow_pub_auto = (
                        r_orig in (3, 5) and existing_chg is not None
                        and len(exp_heads) == 1 and existing_chg["status"] not in (5, 7)
                    )
                    validate_provenance_record(
                        r_prov,
                        want_actor=actor,
                        want_sponsor=sponsor,
                        want_sponsor_kind=None if (cauth[0] == 2 and allow_pub_auto) else principal_kind.get(sponsor),
                    )
                    for pr in r_parents:
                        if (scope_repo, pr[1]) not in revisions:
                            raise ValueError("RevisionHeader.parent_revisions references unknown Revision")
                    parent_set = {dig_tuple(pr) for pr in r_parents}
                    exp_set = {dig_tuple(eh) for eh in exp_heads}
                    if r_orig == 4:
                        if len(exp_heads) < 2 or not exp_set.issubset(parent_set) or new_heads != [rev_id]:
                            raise ValueError("HeadReconcile must consume all >= 2 live heads into sole [revision_id]")
                    else:
                        if len(exp_set & parent_set) > 1:
                            raise ValueError("replacing > 1 live head requires RevisionOrigin::HeadReconcile (origin == 4) and Reconcile verb")
                        surviving_heads = [eh for eh in exp_heads if dig_tuple(eh) not in parent_set]
                        want_heads = sorted(surviving_heads + [rev_id], key=cbor_encode)
                        dedup_heads: list[list] = []
                        for wh in want_heads:
                            if not dedup_heads or cbor_encode(dedup_heads[-1]) != cbor_encode(wh):
                                dedup_heads.append(wh)
                        if new_heads != dedup_heads:
                            raise ValueError("PublishRevision new_heads dropped concurrent head without HeadReconcile")

                    tinfo = verify_caller_auth(
                        scope_repo, 10, actor, sponsor, idem_k, rhash, cauth, h_clock,
                        req_verb_bit=(2 if r_orig == 4 else 1), req_roles=ROLE_PERMS_SUBMIT,
                        allow_writer_auto=allow_pub_auto, frame_node=h_node,
                    )
                    if tinfo is not None and r_prov[5] != tinfo["thread_id"]:
                        raise ValueError("RevisionHeader.provenance.thread_id disagrees with capability token thread_id")
                    # Decode FileChangeSet (inline or paged kind=15) & enforce 256 MiB total byte cap
                    fc_pairs: list[tuple[str, list]] = []
                    if not (isinstance(r_fcset, list) and len(r_fcset) == 2 and _is_int(r_fcset[0])):
                        raise ValueError("malformed FileChangeSet")
                    if r_fcset[0] == 0:
                        if not isinstance(r_fcset[1], CborMap):
                            raise ValueError("Inline FileChangeSet must be CborMap")
                        fc_pairs = list(r_fcset[1].items)
                    elif r_fcset[0] == 1:
                        if not (isinstance(r_fcset[1], list) and 1 <= len(r_fcset[1]) <= 64):
                            raise ValueError("FileChangeSet page count out of 1..64")
                        prev_fc_key: bytes | None = None
                        for expected_pidx, fcp_dig in enumerate(r_fcset[1]):
                            fcp_raw = resolve_member(scope_repo, fcp_dig, 15, ord_idx, vis_pks, allow_future_redaction=False)
                            assert fcp_raw is not None
                            if len(fcp_raw) > MAX_SCOPE_PAGE_CBOR_BYTES:
                                raise ValueError("FileChangePage > 24 MiB")
                            fcp_obj = cbor_decode(fcp_raw)
                            if not (isinstance(fcp_obj, list) and len(fcp_obj) == 3 and _is_int(fcp_obj[0]) and fcp_obj[0] == 1 and _is_int(fcp_obj[1]) and fcp_obj[1] == expected_pidx and isinstance(fcp_obj[2], CborMap)):
                                raise ValueError("FileChangePage header/page_idx mismatch")
                            for fk_p, fv_p in fcp_obj[2].items:
                                fk_enc = cbor_encode(fk_p)
                                if prev_fc_key is not None and fk_enc <= prev_fc_key:
                                    raise ValueError("FileChangePages keys not strictly ascending across pages")
                                prev_fc_key = fk_enc
                                fc_pairs.append((fk_p, fv_p))
                    else:
                        raise ValueError("unknown FileChangeSet tag")
                    tot_fc_bytes = sum(len(cbor_encode(k)) + len(cbor_encode(v)) for k, v in fc_pairs)
                    if len(fc_pairs) > 1_048_576 or tot_fc_bytes > MAX_FILE_CHANGE_TOTAL_CBOR_BYTES:
                        raise ValueError("ERR_FILE_CHANGES_BYTE_LIMIT")

                    base_tree_id = None
                    base_flat: dict[str, tuple[int, Any]] = {}
                    if r_base is not None:
                        if (scope_repo, r_base[1]) not in revisions:
                            raise ValueError("RevisionHeader.base_revision unknown")
                        base_rev_info = revisions[(scope_repo, r_base[1])]
                        base_tree_id = base_rev_info["tree_id"]
                        base_flat = dict(base_rev_info["flat_files"])

                    # Verify FULL recursive Tree + File/Subdir closure AND O(N log N) ApplyFileChanges == tree_id!
                    flat_files, file_bytes, total_dirs, has_conf = verify_tree_closure(scope_repo, tree_id, ord_idx, vis_pks)
                    expected_flat = dict(base_flat)
                    sorted_base_keys = sorted(base_flat.keys())
                    touched_paths: set[str] = set()
                    for fpath, fchg in fc_pairs:
                        f_segs = validate_repo_path(fpath)
                        touched_paths.add(fpath)
                        if not (isinstance(fchg, list) and len(fchg) == 2 and _is_int(fchg[0]) and isinstance(fchg[1], list)):
                            raise ValueError("malformed FileChange")
                        ftag, fbody = fchg
                        if ftag == 4:
                            if fbody != [] or fpath not in expected_flat:
                                raise ValueError(f"FileChange::Delete invalid or on absent path {fpath!r}")
                            expected_flat.pop(fpath)
                        else:
                            # O(depth) ancestor-file check + O(log N + k) descendant-under-dir range scan
                            anc_cur = ""
                            for seg_a in f_segs[:-1]:
                                anc_cur = f"{anc_cur}/{seg_a}" if anc_cur else seg_a
                                if anc_cur in expected_flat:
                                    touched_paths.add(anc_cur)
                                    expected_flat.pop(anc_cur)
                            dir_pref = fpath + "/"
                            lo_d = bisect.bisect_left(sorted_base_keys, dir_pref)
                            while lo_d < len(sorted_base_keys) and sorted_base_keys[lo_d].startswith(dir_pref):
                                child_p = sorted_base_keys[lo_d]
                                if child_p in expected_flat:
                                    touched_paths.add(child_p)
                                    expected_flat.pop(child_p)
                                lo_d += 1
                            if ftag == 0:
                                if len(fbody) != 7:
                                    raise ValueError("FileChange::UpsertFile must have 7 fields")
                                bid, rid, is_chk, exe, sz, cinfo, lfs_blob = fbody
                                dig_tuple(bid)
                                dig_tuple(rid)
                                _req_bool(is_chk, "FileChange::UpsertFile.is_chunked")
                                _req_bool(exe, "FileChange::UpsertFile.executable")
                                _req_int(sz, 0, M_SQL_MAX - 1, "FileChange::UpsertFile.size_bytes")
                                if lfs_blob is not None:
                                    lfs_raw = resolve_member(scope_repo, lfs_blob, 3, ord_idx, vis_pks)
                                    if lfs_raw is not None and len(lfs_raw) > 1024:
                                        raise ValueError("non_canonical_lfs_blob > 1024 B")
                                if cinfo is not None:
                                    from_rev, from_path = cinfo
                                    dig_tuple(from_rev)
                                    validate_repo_path(from_path)
                                    src_rev = revisions.get((scope_repo, from_rev[1]))
                                    if src_rev is None or from_path not in src_rev["flat_files"]:
                                        raise ValueError("CopyInfo references unpublished Revision or missing source leaf")
                                    touched_paths.add(from_path)
                                expected_flat[fpath] = (0, (bid, rid, is_chk, exe, sz))
                            elif ftag == 1:
                                if len(fbody) != 2:
                                    raise ValueError("FileChange::UpsertSymlink must have 2 fields")
                                tgt_b, cinfo = fbody
                                if cinfo is not None:
                                    from_rev, from_path = cinfo
                                    dig_tuple(from_rev)
                                    validate_repo_path(from_path)
                                    src_rev = revisions.get((scope_repo, from_rev[1]))
                                    if src_rev is None or from_path not in src_rev["flat_files"]:
                                        raise ValueError("CopyInfo references unpublished Revision or missing source leaf")
                                    touched_paths.add(from_path)
                                expected_flat[fpath] = (1, tgt_b)
                            elif ftag == 2:
                                if len(fbody) != 1 or not (isinstance(fbody[0], list) and len(fbody[0]) == 2 and _is_int(fbody[0][0])):
                                    raise ValueError("FileChange::UpsertSubmodule invalid")
                                expected_flat[fpath] = (2, fbody[0])
                            elif ftag == 3:
                                expected_flat[fpath] = (4, fbody)
                            else:
                                raise ValueError(f"unknown FileChange tag {ftag}")
                    if expected_flat != flat_files:
                        raise ValueError("ApplyFileChanges(base_tree, file_changes) disagrees with RevisionHeader.tree_id")
                    # Validate `.wvn/policy.cbor` inside tree at publication time (allowing future redaction on unlanded drafts, and half-typed policy.toml on Wip checkpoints!)
                    effective_policy_from_tree(
                        scope_repo, flat_files, file_bytes, ord_idx, vis_pks,
                        allow_future_redaction=True, skip_toml_check=(r_orig == 0 and new_st == 0),
                    )

                    if tinfo is not None:
                        allow_p, deny_p = tinfo["allow_paths"], tinfo["deny_paths"]

                        def _path_in_write_lane(pth_l: str) -> bool:
                            return any(_seg_prefix(ap, pth_l) for ap in allow_p) and not any(_seg_prefix(dp, pth_l) for dp in deny_p)

                        # Check out-of-lane preservation STRICTLY against base_flat + replaced UNLANDED live heads in exp_heads ∩ parent_revisions (`PS-MUT-PUB-01`)!
                        live_red_l = live_redacted_by_repo.get(scope_repo, set())
                        landed_repo_set_l = all_landed_in_repo.get(scope_repo, set())
                        base_bytes_l = revisions[(scope_repo, r_base[1])]["file_bytes"] if r_base is not None else {}
                        all_lane_paths = set(touched_paths) | set(base_flat) | set(flat_files)
                        replaced_heads_set = {dig_tuple(eh) for eh in exp_heads if eh[1] not in landed_repo_set_l}
                        pr_infos_l: list[tuple[dict[str, tuple[int, Any]], dict[str, bytes | None], dict[str, tuple[int, Any]], dict[str, bytes | None]]] = []
                        for pr_l in r_parents:
                            if dig_tuple(pr_l) not in replaced_heads_set:
                                continue
                            pr_rec_l = revisions[(scope_repo, pr_l[1])]
                            pr_b_rec_l = revisions[(scope_repo, pr_rec_l["base_rev"][1])] if pr_rec_l["base_rev"] is not None else None
                            pr_bf_l = pr_b_rec_l["flat_files"] if pr_b_rec_l is not None else {}
                            pr_bb_l = pr_b_rec_l["file_bytes"] if pr_b_rec_l is not None else {}
                            pr_infos_l.append((pr_bf_l, pr_bb_l, pr_rec_l["flat_files"], pr_rec_l["file_bytes"]))
                            all_lane_paths |= set(pr_bf_l) | set(pr_rec_l["flat_files"])
                        for tp in all_lane_paths:
                            if _path_in_write_lane(tp):
                                continue
                            # Out-of-lane path: cannot be modified by token unless inherited cleanly from base_flat or parent's out-of-lane delta!
                            vt_l = base_flat.get(tp)
                            vp_l = flat_files.get(tp)
                            mod_parents = [(pbf, pbb, pf, pb) for (pbf, pbb, pf, pb) in pr_infos_l if pf.get(tp) != pbf.get(tp)]
                            if not mod_parents:
                                if vp_l != vt_l:
                                    raise ValueError(f"delegated Submit write lane forbids modifying out-of-lane path {tp!r}")
                            else:
                                # Every parent that carried an out-of-lane delta on tp must project cleanly and agree with vp_l
                                for (pbf, pbb, pf, pb) in mod_parents:
                                    vb_l, va_l = pbf.get(tp), pf.get(tp)
                                    if vt_l == vb_l:
                                        if vp_l != va_l:
                                            raise ValueError(f"delegated Submit write lane forbids dropping parent's out-of-lane edit on {tp!r}")
                                    elif va_l == vt_l:
                                        if vp_l != va_l:
                                            raise ValueError(f"delegated Submit write lane forbids altering agreed out-of-lane path {tp!r}")
                                    else:
                                        if (
                                            vb_l is None or va_l is None or vt_l is None or vp_l is None
                                            or vb_l[0] != 0 or va_l[0] != 0 or vt_l[0] != 0 or vp_l[0] != 0
                                            or vb_l[1][2] or va_l[1][2] or vt_l[1][2] or vp_l[1][2]
                                            or not (vb_l[1][3] == va_l[1][3] == vt_l[1][3] == vp_l[1][3])
                                            or any(ent_x[1][0][1] in live_red_l for ent_x in (vb_l, va_l, vt_l, vp_l))
                                        ):
                                            raise ValueError(f"delegated Submit write lane cannot resolve out-of-lane conflict on {tp!r}")
                                        bb_l, ba_l, bt_l, bp_l = pbb.get(tp), pb.get(tp), base_bytes_l.get(tp), file_bytes.get(tp)
                                        if bb_l is not None and ba_l is not None and bt_l is not None and bp_l is not None:
                                            wm_l = diff3_merge_nonoverlapping(bb_l, ba_l, bt_l)
                                            if wm_l is None or bp_l != wm_l:
                                                raise ValueError(f"delegated Submit out-of-lane path {tp!r} disagrees with 3-way projection")

                    # Recompute & verify server-autonomous (`WriterAutonomous` cauth == [2, []]) AutoRestack (3) / Regenerate (5) content!
                    if cauth[0] == 2:
                        if len(exp_heads) != 1 or r_parents != exp_heads or new_heads != [rev_id] or has_conf:
                            raise ValueError("WriterAutonomous PublishRevision must cleanly advance sole head [prev_head] -> [revision_id]")
                        if r_prov != [h_node, 1, h_node, None, None, h_node, None, None]:
                            raise ValueError("ERR_WRITER_AUTO_PROVENANCE_ALTERED: WriterAutonomous PublishRevision provenance must be [writer_node_id, 1, writer_node_id, null, null, writer_node_id, null, null]")
                        ph_rec = revisions[(scope_repo, exp_heads[0][1])]
                        if r_intent != ph_rec["intent_id"] or r_desc_blob != ph_rec["desc_blob"]:
                            raise ValueError("ERR_WRITER_AUTO_INTENT_ALTERED: WriterAutonomous PublishRevision must preserve parent intent_id and description_blob")
                        live_red_now = live_redacted_by_repo.get(scope_repo, set())
                        if r_orig == 3:
                            if r_base is None or (scope_repo, r_base[1]) not in revisions:
                                raise ValueError("WriterAutonomous AutoRestack requires valid base_revision")
                            tgt_rec = revisions[(scope_repo, r_base[1])]
                            ab_flat_a = revisions[(scope_repo, ph_rec["base_rev"][1])]["flat_files"] if ph_rec["base_rev"] is not None else {}
                            ab_bytes_a = revisions[(scope_repo, ph_rec["base_rev"][1])]["file_bytes"] if ph_rec["base_rev"] is not None else {}
                            ph_flat_a = ph_rec["flat_files"]
                            ph_bytes_a = ph_rec["file_bytes"]
                            tg_flat_a = tgt_rec["flat_files"]
                            tg_bytes_a = tgt_rec["file_bytes"]
                            for p3_a in (set(ab_flat_a) | set(ph_flat_a) | set(tg_flat_a) | set(flat_files)):
                                vb_a, va_a, vt_a, vp_a = ab_flat_a.get(p3_a), ph_flat_a.get(p3_a), tg_flat_a.get(p3_a), flat_files.get(p3_a)
                                if vt_a == vb_a:
                                    if vp_a != va_a:
                                        raise ValueError(f"WriterAutonomous AutoRestack altered path {p3_a!r} untouched by target")
                                elif va_a == vb_a:
                                    if vp_a != vt_a:
                                        raise ValueError(f"WriterAutonomous AutoRestack altered/added path {p3_a!r} untouched by author")
                                elif va_a == vt_a:
                                    if vp_a != va_a:
                                        raise ValueError(f"WriterAutonomous AutoRestack dropped agreed change on {p3_a!r}")
                                else:
                                    if (
                                        vb_a is None or va_a is None or vt_a is None or vp_a is None
                                        or vb_a[0] != 0 or va_a[0] != 0 or vt_a[0] != 0 or vp_a[0] != 0
                                        or vb_a[1][2] or va_a[1][2] or vt_a[1][2] or vp_a[1][2]
                                        or not (vb_a[1][3] == va_a[1][3] == vt_a[1][3] == vp_a[1][3])
                                        or any(ent_x[1][0][1] in live_red_now for ent_x in (vb_a, va_a, vt_a, vp_a))
                                    ):
                                        raise ValueError(f"WriterAutonomous AutoRestack on {p3_a!r} has non-mergable, chunked, or pre-redacted input")
                                    bb_a, ba_a, bt_a, bp_a = ab_bytes_a.get(p3_a), ph_bytes_a.get(p3_a), tg_bytes_a.get(p3_a), file_bytes.get(p3_a)
                                    if bb_a is not None and ba_a is not None and bt_a is not None and bp_a is not None:
                                        wm_a = diff3_merge_nonoverlapping(bb_a, ba_a, bt_a)
                                        if wm_a is None or bp_a != wm_a:
                                            raise ValueError(f"WriterAutonomous AutoRestack on {p3_a!r} disagrees with CleanAutoRestack3Way")
                        elif r_orig == 5:
                            if r_base != ph_rec["base_rev"]:
                                raise ValueError("WriterAutonomous Regenerate changed base_revision")
                            ph_flat_r = ph_rec["flat_files"]
                            diff_r = {p for p in (set(ph_flat_r) | set(flat_files)) if ph_flat_r.get(p) != flat_files.get(p)}
                            if not diff_r:
                                raise ValueError("WriterAutonomous Regenerate modified 0 paths")
                            _, ph_pol_r = effective_policy_from_tree(scope_repo, ph_flat_r, ph_rec["file_bytes"], ord_idx, vis_pks, allow_future_redaction=True)
                            if ph_pol_r is None:
                                raise ValueError("WriterAutonomous Regenerate missing base PolicyConfig")
                            ph_chks_r = dict(ph_pol_r[5].items)
                            ph_regs_r = dict(ph_pol_r[6].items)
                            ph_base_tree_r = revisions[(scope_repo, r_base[1])]["tree_id"] if r_base is not None else None
                            ph_base_flat_r = revisions[(scope_repo, r_base[1])]["flat_files"] if r_base is not None else None
                            ph_base_dirs_r = revisions[(scope_repo, r_base[1])]["total_dirs"] if r_base is not None else 1
                            for dp_r in diff_r:
                                c_ent_ar = flat_files.get(dp_r)
                                p_ent_ar = ph_flat_r.get(dp_r)
                                if c_ent_ar is None or c_ent_ar[0] != 0 or c_ent_ar[1][3] or (p_ent_ar is not None and (p_ent_ar[0] != 0 or p_ent_ar[1][3])):
                                    raise ValueError(f"WriterAutonomous Regenerate illegal file entry on {dp_r!r}")
                                matched_reg = False
                                for _, rg_e in ph_regs_r.items():
                                    _, rg_cid, rg_globs, _ = rg_e
                                    if any(seg_glob_match(gp, dp_r) for gp in rg_globs) and rg_cid in ph_chks_r and ph_chks_r[rg_cid][2] == 1:
                                        for (rr_k, _), er_r in receipts.items():
                                            if rr_k != scope_repo or er_r.get("job_kind") != 1 or er_r["payload"][5] != 1 or er_r["payload"][8] != ph_rec["tree_id"]:
                                                continue
                                            art_d_r = dict(er_r["payload"][18].items).get(dp_r)
                                            if (
                                                art_d_r is not None and art_d_r[0] == 0
                                                and art_d_r[1][0] == c_ent_ar[1][0] and art_d_r[1][3] == c_ent_ar[1][4]
                                                and check_satisfied_11(
                                                    scope_repo, ph_base_tree_r, ph_base_flat_r, ph_base_dirs_r,
                                                    ph_rec["tree_id"], ph_flat_r, ph_rec["total_dirs"],
                                                    rg_cid, ph_chks_r[rg_cid], er_r, h_clock, min_assurance=1,
                                                    ord_i=ord_idx, vis_pks=vis_pks,
                                                )
                                            ):
                                                matched_reg = True
                                                break
                                    if matched_reg:
                                        break
                                if not matched_reg:
                                    raise ValueError(f"WriterAutonomous Regenerate on {dp_r!r} lacks backing Protected JobKind=1 Regenerate receipt")

                    if r_desc_blob is not None:
                        db_raw = resolve_member(scope_repo, r_desc_blob, 3, ord_idx, vis_pks)
                        if db_raw is not None:
                            d_obj = cbor_decode(db_raw)
                            if not (
                                isinstance(d_obj, list) and len(d_obj) == 3 and _is_int(d_obj[0]) and d_obj[0] == 1
                                and isinstance(d_obj[1], bytes) and len(d_obj[1]) == 32
                                and isinstance(d_obj[2], str) and len(d_obj[2].encode("utf-8")) <= 65_536
                            ):
                                raise ValueError("malformed SaltedTextBlob description_blob")

                    # Verify mandatory IntentRecord (kind 7) & salted IntentProse (kind 3) + whole/chunked session_trace_blob
                    int_raw = resolve_member(scope_repo, intent_id, 7, ord_idx, vis_pks, allow_future_redaction=False)
                    assert int_raw is not None
                    int_obj = cbor_decode(int_raw)
                    if not (isinstance(int_obj, list) and len(int_obj) == 4):
                        raise ValueError("malformed IntentRecord")
                    iv, prose_dig, task_refs, trace_dig = int_obj
                    dig_tuple(prose_dig)
                    if trace_dig is not None:
                        dig_tuple(trace_dig)
                    if not (_is_int(iv) and iv == 1) or not isinstance(task_refs, list) or len(task_refs) > 64 or any(not (isinstance(tr, list) and len(tr) == 2) for tr in task_refs):
                        raise ValueError("malformed IntentRecord or TaskRef")
                    for tr_sys, tr_ext in task_refs:
                        validate_segment_id(tr_sys, "TaskRef.system")
                        validate_slash_id(tr_ext, "TaskRef.external_id")
                    if tinfo is not None and task_refs and ((tinfo["verbs"] >> 7) & 1) == 0:
                        raise ValueError("delegated Submit binding non-empty task_refs requires TaskRefBind verb bit 7")
                    prose_raw = resolve_member(scope_repo, prose_dig, 3, ord_idx, vis_pks, allow_future_redaction=True)
                    if prose_raw is not None:
                        p_obj = cbor_decode(prose_raw)
                        validate_intent_prose(p_obj)
                    if trace_dig is not None:
                        _, _, tr_raw = resolve_whole_or_chunked_blob(scope_repo, trace_dig, ord_idx, vis_pks, allow_future_redaction=True)
                        if tr_raw is not None:
                            tr_obj = cbor_decode(tr_raw)
                            if not (isinstance(tr_obj, list) and len(tr_obj) == 3 and _is_int(tr_obj[0]) and tr_obj[0] == 1 and isinstance(tr_obj[1], bytes) and len(tr_obj[1]) == 32 and isinstance(tr_obj[2], bytes)):
                                raise ValueError("malformed SaltedBytesBlob session_trace_blob")

                    revisions[(scope_repo, rev_id[1])] = {
                        "rev_id": rev_id,
                        "change_id": chg,
                        "base_rev": r_base,
                        "base_tree": base_tree_id,
                        "parents": r_parents,
                        "tree_id": tree_id,
                        "flat_files": flat_files,
                        "file_bytes": file_bytes,
                        "total_dirs": total_dirs,
                        "has_conflicts": has_conf,
                        "origin": r_orig,
                        "intent_id": intent_id,
                        "desc_blob": r_desc_blob,
                        "prov": r_prov,
                        "actor": actor,
                        "sponsor": sponsor,
                        "thread": r_prov[5],
                        "created_at_ms": r_cat,
                        "ordinal": ord_idx,
                    }
                    still_queued = False
                    if cauth[0] == 2 and r_orig in (3, 5):
                        for (qr_u, qb_u, qc_u), qv_u in queue_entries.items():
                            if qr_u == scope_repo and qc_u == chg:
                                if qv_u["expected_rev"] == exp_heads[0]:
                                    qv_u["expected_rev"] = rev_id
                                still_queued = True
                    else:
                        for qk in [k for k in list(queue_entries.keys()) if k[0] == scope_repo and k[2] == chg]:
                            queue_entries.pop(qk, None)
                        for bk in [k for k in list(auto_enq_blocked) if k[0] == scope_repo and k[2] == chg]:
                            auto_enq_blocked.discard(bk)
                    prev_actors = set(existing_chg["all_actors"]) if existing_chg is not None else set()
                    prev_sponsors = set(existing_chg["all_sponsors"]) if existing_chg is not None else set()
                    prev_threads = set(existing_chg["all_threads"]) if existing_chg is not None else set()
                    prev_tids = set(existing_chg.get("all_token_ids", set())) if existing_chg is not None else set()
                    prev_akeys = set(existing_chg.get("all_author_keys", set())) if existing_chg is not None else set()
                    prev_landed_revs = set(existing_chg["landed_revs"]) if existing_chg is not None else set()
                    prev_last_landed = existing_chg["last_landed_ms"] if existing_chg is not None else 0
                    prev_cleared_ms = existing_chg.get("approvals_cleared_at_ms", 0) if existing_chg is not None else 0
                    prev_cleared_ord = existing_chg.get("approvals_cleared_ordinal", -1) if existing_chg is not None else -1
                    if cauth[0] != 2:
                        prev_actors.add(actor)
                        prev_sponsors.add(sponsor)
                        prev_threads.add(r_prov[5])
                        if cauth[0] == 0:
                            prev_akeys.add(dig_tuple(cauth[1][0]))
                        elif tinfo is not None:
                            prev_tids |= set(tinfo["chain_token_ids"])
                            prev_akeys |= set(tinfo["chain_holder_keys"])
                    changes[(scope_repo, chg)] = {
                        "heads": new_heads,
                        "status": 4 if still_queued else (2 if len(new_heads) > 1 else new_st),
                        "actor": actor,
                        "sponsor": sponsor,
                        "thread": r_prov[5],
                        "all_actors": prev_actors,
                        "all_sponsors": prev_sponsors,
                        "all_threads": prev_threads,
                        "all_token_ids": prev_tids,
                        "all_author_keys": prev_akeys,
                        "landed_revs": prev_landed_revs,
                        "last_landed_ms": prev_last_landed,
                        "approvals_cleared_at_ms": prev_cleared_ms,
                        "approvals_cleared_ordinal": prev_cleared_ord,
                    }
                else:
                    verify_caller_auth(
                        scope_repo, 10, actor, sponsor, idem_k, rhash, cauth, h_clock,
                        req_verb_bit=1, req_roles=ROLE_PERMS_SUBMIT,
                        allow_writer_auto=(cauth[0] == 2), frame_node=h_node,
                    )
            elif tag == 11:
                if not (isinstance(body, list) and len(body) == 7):
                    raise ValueError("ChangeLifecycle must have 7 fields")
                chg, act, actor, sponsor, idem_k, rhash, cauth = body
                validate_segment_id(chg, "ChangeLifecycle.change_id")
                validate_segment_id(actor, "ChangeLifecycle.actor_id")
                validate_segment_id(sponsor, "ChangeLifecycle.sponsor_id")
                if scope_repo is None or scope_repo not in repos or sponsor in revoked_principals or not (_is_int(act) and act in (0, 1, 2)):
                    raise ValueError("ChangeLifecycle invalid repo/sponsor/action")
                check_idem_and_req_hash(scope_repo, 11, body, actor, idem_k, rhash)
                if act == 2:
                    req_v11 = 3 if (cauth[0] == 1 and ((cbor_decode(cauth[1][0][-1][0])[11] >> 3) & 1) == 1) else (1 if cauth[0] == 1 else 3)
                    req_r11 = ROLE_PERMS_APPROVE_LOG
                else:
                    req_v11 = 1
                    req_r11 = ROLE_PERMS_SUBMIT
                tinfo_11 = verify_caller_auth(scope_repo, 11, actor, sponsor, idem_k, rhash, cauth, h_clock, req_verb_bit=req_v11, req_roles=req_r11)
                if filter_repo is None or scope_repo == filter_repo:
                    existing_c = changes.get((scope_repo, chg))
                    if act == 0:
                        if existing_c is None:
                            changes[(scope_repo, chg)] = {
                                "heads": [], "status": 0, "actor": actor, "sponsor": sponsor, "thread": "",
                                "all_actors": {actor}, "all_sponsors": {sponsor}, "all_threads": set(),
                                "all_token_ids": set(), "all_author_keys": set(),
                                "landed_revs": set(), "last_landed_ms": 0,
                                "approvals_cleared_at_ms": 0, "approvals_cleared_ordinal": -1,
                            }
                    elif act == 1:
                        if _is_head_landed(existing_c):
                            raise ValueError("ChangeLifecycle::Abandon forbidden on already-Landed Change")
                        if tinfo_11 is not None and (tinfo_11["allow_paths"] != [None] or tinfo_11["deny_paths"] != []):
                            if existing_c is None or (actor not in existing_c["all_actors"] and sponsor not in existing_c["all_sponsors"]):
                                raise ValueError("path-restricted delegated token cannot abandon another author's Change")
                        for qk in [k for k in list(queue_entries.keys()) if k[0] == scope_repo and k[2] == chg]:
                            queue_entries.pop(qk, None)
                        changes[(scope_repo, chg)] = {
                            "heads": [], "status": 7, "actor": actor, "sponsor": sponsor, "thread": "",
                            "all_actors": (existing_c["all_actors"] | {actor}) if existing_c else {actor},
                            "all_sponsors": (existing_c["all_sponsors"] | {sponsor}) if existing_c else {sponsor},
                            "all_threads": existing_c["all_threads"] if existing_c else set(),
                            "all_token_ids": existing_c.get("all_token_ids", set()) if existing_c else set(),
                            "all_author_keys": existing_c.get("all_author_keys", set()) if existing_c else set(),
                            "landed_revs": existing_c["landed_revs"] if existing_c else set(),
                            "last_landed_ms": existing_c["last_landed_ms"] if existing_c else 0,
                            "approvals_cleared_at_ms": existing_c.get("approvals_cleared_at_ms", 0) if existing_c else 0,
                            "approvals_cleared_ordinal": existing_c.get("approvals_cleared_ordinal", -1) if existing_c else -1,
                        }
                    else:
                        if existing_c is None or _is_head_landed(existing_c) or existing_c["status"] == 7:
                            raise ValueError("ChangeLifecycle::WithdrawApprovals requires an active non-landed non-abandoned Change")
                        if tinfo_11 is not None and req_v11 != 3 and (tinfo_11["allow_paths"] != [None] or tinfo_11["deny_paths"] != []):
                            if actor not in existing_c["all_actors"] and sponsor not in existing_c["all_sponsors"]:
                                raise ValueError("path-restricted non-approver token cannot withdraw approvals on another author's Change")
                        for ak_del in [k for k in approvals if k[0] == scope_repo and k[1] == chg]:
                            approvals.pop(ak_del, None)
                        for lk_del in [k for k in logged_approvals if k[0] == scope_repo and k[1] == chg]:
                            logged_approvals.pop(lk_del, None)
                        for qk in [k for k in list(queue_entries.keys()) if k[0] == scope_repo and k[2] == chg]:
                            queue_entries.pop(qk, None)
                            auto_enq_blocked.add(qk)
                        existing_c["approvals_cleared_at_ms"] = h_clock
                        existing_c["approvals_cleared_ordinal"] = ord_idx
                        existing_c["status"] = 2 if len(existing_c["heads"]) > 1 else (1 if existing_c["heads"] else 0)
            elif tag == 12:
                if not (isinstance(body, list) and len(body) == 3):
                    raise ValueError("ApproveRevision must have 3 fields")
                signed_app, idem_k, rhash = body
                if scope_repo is None or scope_repo not in repos:
                    raise ValueError("ApproveRevision invalid repo")
                _req_utf8(idem_k, 1, 256, "ApproveRevision.idem_key")
                dec_app12 = cbor_decode(signed_app[0])
                if not (isinstance(dec_app12, list) and len(dec_app12) == 12):
                    raise ValueError("ApprovalRecord v0.27 must have 12 fields")
                ainfo = verify_signed_approval_obj(signed_app, scope_repo, dec_app12[2], dec_app12[3], h_clock, is_landing=False)
                check_idem_and_req_hash(scope_repo, 12, body, ainfo["approver_actor"], idem_k, rhash)
                if not (effective_roles(scope_repo, ainfo["approver_sponsor"]) & ROLE_PERMS_APPROVE_LOG):
                    raise ValueError("approver lacks approver role")
                ap_rev_rec = revisions[(scope_repo, ainfo["approved_rev"][1])]
                ap_vis = set(pre_pack_keys.get(scope_repo, set()))
                ap_pol_dig, ap_pol_obj = effective_policy_from_tree(
                    scope_repo, ap_rev_rec["flat_files"], ap_rev_rec["file_bytes"], ord_idx, ap_vis, allow_future_redaction=True,
                )
                if ap_pol_obj is not None and ap_pol_dig != bootstrap_policy_digest(repo_hash_algs[scope_repo]):
                    if ainfo["target_branch"] not in dict(ap_pol_obj[7].items):
                        raise ValueError(f"ERR_UNCONFIGURED_BRANCH: ApprovalRecord.target_branch {ainfo['target_branch']!r} missing from PolicyConfig.branches")
                approvals[(scope_repo, ainfo["change_id"], ainfo["target_branch"])] = ainfo
                logged_approvals[(scope_repo, ainfo["change_id"], ainfo["target_branch"], cbor_encode(signed_app))] = (ord_idx, h_clock)
            elif tag == 13:
                if not (isinstance(body, list) and len(body) == 2):
                    raise ValueError("DispatchStatefulJob must have 2 fields")
                origin, lease_inputs = body
                validate_job_origin_key(origin)
                validate_job_lease_inputs(lease_inputs)
                if scope_repo is None or origin[0] != scope_repo or origin[7] != h_ep:
                    raise ValueError("DispatchStatefulJob repo/epoch mismatch")
                d_run_id = origin[4]
                d_rk = dig_tuple(origin[5])
                if (
                    d_run_id not in runner_keys or d_run_id in revoked_runners
                    or d_rk in revoked_keys or d_rk not in runner_keys.get(d_run_id, set())
                    or scope_repo not in runner_repos.get(d_run_id, set())
                ):
                    raise ValueError("DispatchStatefulJob runner unknown, revoked, key inactive, or unauthorized for repository")
                ralg = repo_hash_algs[scope_repo]
                if origin[6][0] != ralg:
                    raise ValueError("DispatchStatefulJob request_hash HashAlg mismatch")
                if lease_inputs[7] is not None and lease_inputs[7][0] != scope_repo:
                    raise ValueError("DispatchStatefulJob QueueTarget.repo_id disagrees with scope_repo")
                if origin[1] == 3 and lease_inputs[8] is None:
                    raise ValueError("ExternalEffect DispatchStatefulJob requires non-null external_op_id")
                if lease_inputs[9] is not None and dig_tuple(lease_inputs[9])[0] != ralg:
                    raise ValueError("DispatchStatefulJob upstream_binding HashAlg mismatch")
                if origin[1] == 3:
                    ext_b = dig_tuple(lease_inputs[8])[1]
                    for pk_e, pjk_e, patt_e in external_op_attempts.get((scope_repo, ext_b), []):
                        prev_d = dispatched_jobs.get((scope_repo, pk_e, pjk_e, patt_e))
                        if prev_d is None or prev_d.get("terminal_kind") != 3:
                            raise ValueError("ExternalEffect external_op_id already dispatched without logged NeverStarted settlement")
                want_jreq = domain_digest(b"wvn-job-req-v1\x00", cbor_encode([1, scope_repo, origin[1], origin[2]] + lease_inputs), ralg)
                if want_jreq != origin[6]:
                    raise ValueError("DispatchStatefulJob origin.request_hash disagrees with lease_inputs")
                jkey = (scope_repo, origin[1], origin[2], origin[3])
                if jkey in dispatched_jobs or jkey in settled_attempts:
                    raise ValueError("duplicate DispatchStatefulJob attempt")
                dispatched_jobs[jkey] = {
                    "ordinal": ord_idx,
                    "clock_ms": h_clock,
                    "origin": origin,
                    "lease_inputs": lease_inputs,
                    "settled": False,
                    "terminal_kind": None,
                }
                if origin[1] == 3:
                    external_op_attempts.setdefault((scope_repo, dig_tuple(lease_inputs[8])[1]), []).append((origin[1], origin[2], origin[3]))
            elif tag == 14:
                if not (isinstance(body, list) and len(body) == 6):
                    raise ValueError("RecordSettlement must have 6 fields")
                sid, origin, tkind, rid, qtarget, added = body
                dig_tuple(sid)
                validate_job_origin_key(origin)
                _req_int(tkind, 0, 3, "RecordSettlement.terminal_kind")
                if rid is not None:
                    dig_tuple(rid)
                if qtarget is not None:
                    validate_queue_target(qtarget)
                run_id = origin[4]
                rk = dig_tuple(origin[5])
                if (
                    scope_repo is None or origin[0] != scope_repo or origin[7] > h_ep or run_id in revoked_runners
                    or rk in revoked_keys or rk not in runner_keys.get(run_id, set())
                ):
                    raise ValueError("RecordSettlement runner/epoch/key revoked or unknown")
                if scope_repo not in runner_repos.get(run_id, set()):
                    raise ValueError("runner not authorized for repository")
                if (rid is not None) != (tkind == 0):
                    raise ValueError("RecordSettlement terminal_kind / receipt_id mismatch")
                jkey = (scope_repo, origin[1], origin[2], origin[3])
                if jkey in settled_attempts:
                    raise ValueError("attempt_id already settled once")
                vis_pks = set(pre_pack_keys.get(scope_repo, set()))
                for pm in added:
                    register_added_pack(scope_repo, pm, h_ep, ord_idx)
                    active_packs[scope_repo][pm[0]] = pm
                    vis_pks.add(pm[0])
                if filter_repo is None or scope_repo == filter_repo:
                    ralg = repo_hash_algs[scope_repo]
                    if origin[6][0] != ralg:
                        raise ValueError("RecordSettlement request_hash HashAlg mismatch")
                    s_raw = resolve_member(scope_repo, sid, 8, ord_idx, vis_pks, allow_future_redaction=False)
                    assert s_raw is not None
                    s_outer = cbor_decode(s_raw)
                    if not (isinstance(s_outer, list) and len(s_outer) == 2 and isinstance(s_outer[0], bytes)):
                        raise ValueError("malformed SignedJobSettlement outer envelope")
                    _req_sig(s_outer[1], "SignedJobSettlement.sig")
                    pqc_verify(keys[rk], b"wvn-settlement-v1\x00", s_outer[0], s_outer[1], work_dir)
                    s_pay = cbor_decode(s_outer[0])
                    if not (
                        isinstance(s_pay, list) and len(s_pay) == 4 and _is_int(s_pay[0]) and s_pay[0] == 1
                        and _cbor_eq(s_pay[1], origin) and isinstance(s_pay[3], list) and len(s_pay[3]) == 2
                        and _is_int(s_pay[3][0]) and s_pay[3][0] == tkind
                    ):
                        raise ValueError("SignedJobSettlement origin or outcome tag disagrees with RecordSettlement log entry")
                    validate_job_origin_key(s_pay[1])
                    lease_inputs = s_pay[2]
                    validate_job_lease_inputs(lease_inputs)
                    if lease_inputs[7] is not None and lease_inputs[7][0] != scope_repo:
                        raise ValueError("RecordSettlement QueueTarget.repo_id disagrees with scope_repo")
                    if origin[1] == 3 and lease_inputs[8] is None:
                        raise ValueError("ExternalEffect RecordSettlement requires non-null external_op_id")
                    if lease_inputs[9] is not None and dig_tuple(lease_inputs[9])[0] != ralg:
                        raise ValueError("RecordSettlement upstream_binding HashAlg mismatch")
                    want_jreq = domain_digest(b"wvn-job-req-v1\x00", cbor_encode([1, scope_repo, origin[1], origin[2]] + lease_inputs), ralg)
                    if not _cbor_eq(want_jreq, origin[6]) or not _cbor_eq(qtarget, lease_inputs[7]):
                        raise ValueError("SignedJobSettlement lease_inputs / queue_target disagrees with origin.request_hash")
                    li_cand, li_base, _, li_sdig, li_cspec_dig, li_eff_strict, li_taint, li_qt, _, li_upstream = lease_inputs
                    cspec_raw = resolve_member(scope_repo, li_cspec_dig, 11, ord_idx, vis_pks, allow_future_redaction=False)
                    sman_raw = resolve_member(scope_repo, li_sdig, 10, ord_idx, vis_pks, allow_future_redaction=False)
                    assert cspec_raw is not None and sman_raw is not None
                    cspec_obj = cbor_decode(cspec_raw)
                    validate_check_spec_obj(cspec_obj)
                    sman_obj = cbor_decode(sman_raw)
                    if not (
                        isinstance(sman_obj, list) and len(sman_obj) == 5
                        and _is_int(sman_obj[0]) and sman_obj[0] == 1 and _is_bool(sman_obj[1])
                        and isinstance(sman_obj[2], list) and 1 <= len(sman_obj[2]) <= 64
                        and _is_int(sman_obj[3]) and 0 <= sman_obj[3] < M_SQL_MAX
                        and _is_int(sman_obj[4]) and 0 <= sman_obj[4] < M_SQL_MAX
                    ):
                        raise ValueError("malformed ScopeManifest")
                    for pdig_sm in sman_obj[2]:
                        dig_tuple(pdig_sm)
                    cand_flat_s, _, cand_dirs_s, _ = verify_tree_closure(scope_repo, li_cand, ord_idx, vis_pks)
                    if sman_obj[1] is True:
                        if not _cbor_eq(sman_obj[2], [li_cand]) or sman_obj[3] != len(cand_flat_s) or sman_obj[4] != cand_dirs_s:
                            raise ValueError("whole-tree ScopeManifest must bind [candidate_tree, total_entries, total_directories]")
                    else:
                        for pidx_sm, pdig in enumerate(sman_obj[2]):
                            pg_raw_sm = resolve_member(scope_repo, pdig, 14, ord_idx, vis_pks, allow_future_redaction=False)
                            assert pg_raw_sm is not None
                            pg_sm = cbor_decode(pg_raw_sm)
                            if not (isinstance(pg_sm, list) and len(pg_sm) == 4 and _is_int(pg_sm[0]) and pg_sm[0] == 1 and _is_int(pg_sm[1]) and pg_sm[1] == pidx_sm):
                                raise ValueError("malformed ScopeManifestPage")

                    requires_dispatch = (origin[1] != 0) or (not li_eff_strict) or (not cspec_obj[3]) or (not cspec_obj[6])
                    disp = dispatched_jobs.get(jkey)
                    if disp is not None:
                        if disp["settled"] or disp["ordinal"] >= ord_idx or not _cbor_eq(disp["origin"], origin) or not _cbor_eq(disp["lease_inputs"], lease_inputs):
                            raise ValueError("RecordSettlement disagrees with prior DispatchStatefulJob inputs or already settled")
                        disp["settled"] = True
                        disp["terminal_kind"] = tkind
                    elif requires_dispatch:
                        raise ValueError("non-strict or stateful job settled without prior-frame DispatchStatefulJob")
                    settled_attempts.add(jkey)

                    if tkind == 0:
                        assert rid is not None
                        r_raw = resolve_member(scope_repo, rid, 9, ord_idx, vis_pks, allow_future_redaction=False)
                        assert r_raw is not None
                        r_outer = cbor_decode(r_raw)
                        if not (isinstance(r_outer, list) and len(r_outer) == 2 and isinstance(r_outer[0], bytes)):
                            raise ValueError("malformed SignedReceipt outer envelope")
                        _req_sig(r_outer[1], "SignedReceipt.sig")
                        if not _cbor_eq(r_outer, s_pay[3][1]) or not _cbor_eq(domain_digest(b"wvn-receipt-v1\x00", r_outer[0], ralg), rid):
                            raise ValueError("SignedReceipt bytes/digest mismatch between settlement and .widx")
                        pqc_verify(keys[rk], b"wvn-receipt-v1\x00", r_outer[0], r_outer[1], work_dir)
                        r_pay = cbor_decode(r_outer[0])
                        r_plat, r_assur = runner_info[run_id]
                        if not (isinstance(r_pay, list) and len(r_pay) == 23):
                            raise ValueError("ReceiptPayload must have 23 fields")
                        _req_int(r_pay[0], 1, 1, "ReceiptPayload.version")
                        dig_tuple(r_pay[2])
                        dig_tuple(r_pay[4])
                        _req_int(r_pay[5], 0, 1, "ReceiptPayload.assurance")
                        dig_tuple(r_pay[8])
                        dig_tuple(r_pay[9])
                        if r_pay[10] is not None:
                            dig_tuple(r_pay[10])
                        _req_bool(r_pay[11], "ReceiptPayload.strict_inputs")
                        _req_int(r_pay[12], 0, M_SQL_MAX - 1, "ReceiptPayload.taint_gen")
                        dig_tuple(r_pay[13])
                        _req_int(r_pay[14], 0, 0, "ReceiptPayload.exit_code")
                        _req_bool(r_pay[15], "ReceiptPayload.cleanup_verified")
                        _req_bool(r_pay[16], "ReceiptPayload.complete_output")
                        _req_int(r_pay[17], 0, (1 << 32) - 1, "ReceiptPayload.discovered_tests")
                        if r_pay[19] is not None:
                            dig_tuple(r_pay[19])
                        _req_int(r_pay[20], 0, M_SQL_MAX - 1, "ReceiptPayload.started_ms")
                        _req_int(r_pay[21], 0, M_SQL_MAX - 1, "ReceiptPayload.settled_ms")
                        if r_pay[22] is not None:
                            dig_tuple(r_pay[22])
                        if not isinstance(r_pay[18], CborMap):
                            raise ValueError("ReceiptPayload.artifacts must be CborMap")
                        if (
                            r_pay[1] != scope_repo or not _cbor_eq(r_pay[2], origin[5]) or r_pay[3] != origin[2]
                            or r_pay[6] != r_plat or r_pay[5] != r_assur
                            or not _cbor_eq(r_pay[4], li_cspec_dig) or not _cbor_eq(r_pay[8], li_cand) or not _cbor_eq(r_pay[9], li_sdig)
                            or r_pay[11] != li_eff_strict or r_pay[12] != li_taint
                            or not r_pay[15] or not r_pay[16]
                            or r_pay[20] > r_pay[21] or r_pay[21] > h_clock + MAX_RUNNER_CLOCK_SKEW_MS
                            or not _cbor_eq(r_pay[22], li_upstream)
                        ):
                            raise ValueError("ReceiptPayload fields/timestamps/lease-binding invalid")
                        if disp is not None and r_pay[20] < disp["clock_ms"]:
                            raise ValueError("ReceiptPayload started_ms precedes DispatchStatefulJob")
                        validate_scoped_id(r_pay[3], "ReceiptPayload.check_id")
                        validate_segment_id(r_pay[6], "ReceiptPayload.platform")
                        validate_segment_id(r_pay[7], "ReceiptPayload.variant")
                        efp_raw = resolve_member(scope_repo, r_pay[13], 12, ord_idx, vis_pks, allow_future_redaction=False)
                        assert efp_raw is not None
                        env_obj = cbor_decode(efp_raw)
                        validate_env_fp_obj(env_obj)
                        if cspec_obj[1] != r_pay[3] or cspec_obj[2] != env_obj[1]:
                            raise ValueError("Receipt check_id / CheckSpec.command_argv / EnvFingerprint.expanded_argv mismatch")
                        if env_obj[2] is not None:
                            eb_raw = resolve_member(scope_repo, env_obj[2], 3, ord_idx, vis_pks, allow_future_redaction=True)
                            if eb_raw is not None:
                                validate_salted_env_map(cbor_decode(eb_raw))
                        art_members: set[tuple[bytes, int]] = set()
                        art_blob_ids: set[bytes] = set()
                        for art_key_p, adesc in r_pay[18].items:
                            validate_repo_path(art_key_p)
                            validate_artifact_descriptor(adesc)
                            if adesc[0] == 0:
                                abid, arid, achk, asz, _, _ = adesc[1]
                                m_used, _ = verify_blob_closure(scope_repo, abid, arid, achk, asz, ord_idx, vis_pks)
                                art_members |= m_used
                                art_blob_ids.add(abid[1])
                        if r_pay[19] is not None:
                            log_m_used, log_b_ids, _ = resolve_whole_or_chunked_blob(scope_repo, r_pay[19], ord_idx, vis_pks)
                            art_members |= log_m_used
                            art_blob_ids |= log_b_ids
                        if len(art_members) > 4_096:
                            raise ValueError("Receipt exceeds MAX_ARTIFACT_MEMBERS = 4,096")
                        receipts[(scope_repo, rid[1])] = {
                            "payload": r_pay,
                            "cspec": cspec_obj,
                            "job_kind": origin[1],
                            "runner_id": run_id,
                            "signer_key": rk,
                            "artifact_blob_ids": art_blob_ids,
                            "ordinal": ord_idx,
                        }
                    elif tkind == 1:
                        f_pay = s_pay[3][1]
                        if not (isinstance(f_pay, list) and len(f_pay) == 12):
                            raise ValueError("FailureReportPayload must have 12 fields")
                        _req_int(f_pay[0], 1, 1, "FailureReportPayload.version")
                        dig_tuple(f_pay[1])
                        if f_pay[2] is not None:
                            dig_tuple(f_pay[2])
                        dig_tuple(f_pay[3])
                        dig_tuple(f_pay[4])
                        if f_pay[5] is not None:
                            validate_queue_target(f_pay[5])
                        _req_int(f_pay[6], 1, (1 << 32) - 1, "FailureReportPayload.exit_code")
                        _req_bool(f_pay[7], "FailureReportPayload.cleanup_verified")
                        _req_bool(f_pay[8], "FailureReportPayload.complete_output")
                        _req_int(f_pay[9], 0, 1, "FailureReportPayload.failure_class")
                        if f_pay[10] is not None:
                            dig_tuple(f_pay[10])
                        if f_pay[11] is not None:
                            dig_tuple(f_pay[11])
                        if (
                            not _cbor_eq(f_pay[1], li_cand) or not _cbor_eq(f_pay[2], li_base) or not _cbor_eq(f_pay[3], li_cspec_dig)
                            or not _cbor_eq(f_pay[4], li_sdig) or not _cbor_eq(f_pay[5], li_qt)
                        ):
                            raise ValueError("FailureReportPayload disagrees with SignedJobSettlement lease_inputs")
                        if f_pay[10] is not None:
                            resolve_whole_or_chunked_blob(scope_repo, f_pay[10], ord_idx, vis_pks)
                        diag_text: str | None = None
                        if f_pay[11] is not None:
                            diag_raw = resolve_member(scope_repo, f_pay[11], 3, ord_idx, vis_pks, allow_future_redaction=True)
                            if diag_raw is not None:
                                d_obj = cbor_decode(diag_raw)
                                if not (
                                    isinstance(d_obj, list) and len(d_obj) == 3 and _is_int(d_obj[0]) and d_obj[0] == 1
                                    and isinstance(d_obj[1], bytes) and len(d_obj[1]) == 32
                                    and isinstance(d_obj[2], str) and len(d_obj[2].encode("utf-8")) <= 16_384
                                ):
                                    raise ValueError("malformed SaltedTextBlob diagnostic_blob")
                                diag_text = d_obj[2]
                        settlements[(scope_repo, sid[1])] = {
                            "payload": s_pay,
                            "cspec": cspec_obj,
                            "runner_id": run_id,
                            "signer_key": rk,
                            "diag_text": diag_text,
                            "ordinal": ord_idx,
                        }
                    elif tkind == 2:
                        c_pay = s_pay[3][1]
                        if not (isinstance(c_pay, list) and len(c_pay) == 3 and _is_int(c_pay[0]) and c_pay[0] == 1 and _is_bool(c_pay[1])):
                            raise ValueError("malformed Cancelled settlement payload")
                        _req_utf8(c_pay[2], 0, 4096, "Cancelled.reason")
                        settlements[(scope_repo, sid[1])] = {
                            "payload": s_pay,
                            "cspec": cspec_obj,
                            "runner_id": run_id,
                            "signer_key": rk,
                            "diag_text": None,
                            "ordinal": ord_idx,
                        }
                    else:
                        ns_pay = s_pay[3][1]
                        if not (
                            isinstance(ns_pay, list) and len(ns_pay) == 3 and _is_int(ns_pay[0]) and ns_pay[0] == 1
                            and _is_int(ns_pay[1]) and 0 <= ns_pay[1] <= h_clock + MAX_RUNNER_CLOCK_SKEW_MS
                            and _is_bool(ns_pay[2]) and ns_pay[2] is True
                        ):
                            raise ValueError("NeverStarted settlement requires tombstoned_in_local_ledger == true")
                        settlements[(scope_repo, sid[1])] = {
                            "payload": s_pay,
                            "cspec": cspec_obj,
                            "runner_id": run_id,
                            "signer_key": rk,
                            "diag_text": None,
                            "ordinal": ord_idx,
                        }
                else:
                    settled_attempts.add(jkey)
            elif tag == 15:
                if not (isinstance(body, list) and len(body) == 17):
                    raise ValueError("QualifyScope must have 17 fields")
                chk, cspec, plat, assur, trev, ttree, sr, wr, ns, neg_tree, sub_str, pinned_qs, actor, sponsor, idem_k, rhash, cauth = body
                validate_scoped_id(chk, "QualifyScope.check_id")
                validate_segment_id(plat, "QualifyScope.platform")
                _req_int(assur, 0, 1, "QualifyScope.assurance")
                _req_utf8(sub_str, 1, 1024, "QualifyScope.expected_diag_substring")
                if scope_repo is None or scope_repo not in repos or sponsor in revoked_principals:
                    raise ValueError("QualifyScope invalid repo/sponsor")
                check_idem_and_req_hash(scope_repo, 15, body, actor, idem_k, rhash)
                verify_caller_auth(scope_repo, 15, actor, sponsor, idem_k, rhash, cauth, h_clock, req_verb_bit=5, req_roles=ROLE_PERMS_QUALIFY)
                verify_pinned_packs(scope_repo, pinned_qs, max_count=256)
                if filter_repo is None or scope_repo == filter_repo:
                    trev_rec = revisions.get((scope_repo, dig_tuple(trev)[1]))
                    if trev_rec is None or trev_rec["tree_id"] != ttree:
                        raise ValueError("QualifyScope transition_rev unknown or tree_id != transition_tree")
                    r_strict = receipts.get((scope_repo, sr[1]))
                    r_whole = receipts.get((scope_repo, wr[1]))
                    s_neg = settlements.get((scope_repo, ns[1]))
                    if r_strict is None or r_whole is None or s_neg is None:
                        raise ValueError("QualifyScope missing stored receipts/settlement")
                    if (
                        r_strict["ordinal"] >= ord_idx or r_whole["ordinal"] >= ord_idx or s_neg["ordinal"] >= ord_idx
                        or r_strict["payload"][3] != chk or r_whole["payload"][3] != chk or s_neg["payload"][1][2] != chk
                        or not r_strict["payload"][11] or r_whole["payload"][11]
                        or r_strict["payload"][8] != ttree or r_whole["payload"][8] != ttree
                        or r_strict["payload"][4] != cspec or r_whole["payload"][4] != cspec
                        or neg_tree == ttree or s_neg["payload"][2][5] is not True
                    ):
                        raise ValueError("QualifyScope parity/negative-control check_id/strict_inputs mismatch")
                    signers_3 = [
                        (r_strict["signer_key"], r_strict["runner_id"]),
                        (r_whole["signer_key"], r_whole["runner_id"]),
                        (s_neg["signer_key"], s_neg["runner_id"]),
                    ]
                    if any(
                        sk in revoked_keys or rn in revoked_runners
                        or scope_repo not in runner_repos.get(rn, set())
                        or runner_info.get(rn) != (plat, assur)
                        for sk, rn in signers_3
                    ):
                        raise ValueError("QualifyScope control runner/key revoked, unauthorized, or platform/assurance mismatch")
                    neg_out = s_neg["payload"][3]
                    if neg_out[0] != 1 or neg_out[1][1] != neg_tree or neg_out[1][3] != cspec:
                        raise ValueError("QualifyScope negative settlement tree/check_spec mismatch")
                    neg_diag_dig = neg_out[1][11]
                    if neg_diag_dig is None:
                        raise ValueError("QualifyScope negative settlement missing diagnostic_blob")
                    if s_neg["diag_text"] is not None:
                        if sub_str not in s_neg["diag_text"]:
                            raise ValueError("QualifyScope expected_diag_substring missing from diagnostic_blob")
                    else:
                        diag_r_ord = redacted_at_ordinal.get((scope_repo, neg_diag_dig[1]))
                        if diag_r_ord is None or diag_r_ord <= ord_idx:
                            raise ValueError("QualifyScope diagnostic_blob missing or already redacted at qualification cut")
                    scope_quals[(scope_repo, chk, cspec[1], plat, assur)] = {
                        "transition_rev": trev,
                        "transition_tree": ttree,
                        "repo_taint_at_qual": repo_taint_epoch.get(scope_repo, 0),
                        "signers": signers_3,
                    }
            elif tag == 16:
                if not (isinstance(body, list) and len(body) == 6):
                    raise ValueError("QueueTransition must have 6 fields")
                op, actor, sponsor, idem_k, rhash, cauth = body
                if (
                    scope_repo is None or scope_repo not in repos or (sponsor in revoked_principals and sponsor != h_node)
                    or not (isinstance(op, list) and len(op) == 2 and _is_int(op[0]) and op[0] in (0, 1, 2) and isinstance(op[1], list))
                ):
                    raise ValueError("QueueTransition invalid repo/sponsor/op")
                check_idem_and_req_hash(scope_repo, 16, body, actor, idem_k, rhash)
                if op[0] == 0:
                    if len(op[1]) != 6:
                        raise ValueError("QueueOp::Enqueue v0.29 must have 6 fields [qadm_id, branch, change_id, expected_rev, depends_on_change, co_land_group]")
                    qbranch_16, qchg_16 = op[1][1], op[1][2]
                elif op[0] == 1:
                    if len(op[1]) != 2:
                        raise ValueError("QueueOp::Withdraw must have 2 fields [branch, change_id]")
                    qbranch_16, qchg_16 = op[1][0], op[1][1]
                else:
                    if len(op[1]) != 4:
                        raise ValueError("QueueOp::EvictToNeedsRepair v0.29 must have 4 fields [branch, change_id, qadm_id, reason]")
                    qbranch_16, qchg_16 = op[1][0], op[1][1]
                validate_slash_id(qbranch_16, "QueueOp.branch")
                validate_segment_id(qchg_16, "QueueOp.change_id")
                if filter_repo is None or scope_repo == filter_repo:
                    qbranch_chk = qbranch_16
                    bp_q = bootstrap_policy_digest(repo_hash_algs[scope_repo])
                    b_pol_dq = branch_policies.get((scope_repo, qbranch_chk))
                    vis_q = set(pre_pack_keys.get(scope_repo, set()))
                    if b_pol_dq is None or b_pol_dq == bp_q:
                        pol_q = BOOTSTRAP_POLICY_OBJ
                        br_pol_q = BOOTSTRAP_POLICY_OBJ[7].items[0][1]
                    else:
                        pol_q = cbor_decode(resolve_member(scope_repo, b_pol_dq, 13, ord_idx, vis_q, allow_future_redaction=False))  # type: ignore[arg-type]
                        br_map_q = dict(pol_q[7].items)
                        if qbranch_chk not in br_map_q:
                            raise ValueError(f"ERR_UNCONFIGURED_BRANCH: branch {qbranch_chk!r} missing from PolicyConfig.branches")
                        br_pol_q = br_map_q[qbranch_chk]
                    # Ring 0 MergeTrain boundary (`v0.30`):
                    # - Enqueue: WriterAutonomous permitted ONLY when auto_enqueue == true, solo (depends_on_change == null && co_land_group == null),
                    #   NOT withdrawn/evicted (auto_enq_blocked), NOT NeedsRepair, and base_revision is landed.
                    # - Withdraw: NEVER WriterAutonomous (always caller-authorized revocation of train permission).
                    # - EvictToNeedsRepair: WriterAutonomous permitted with cryptographic MergeConflict / CheckFailed evidence.
                    if op[0] == 0 and isinstance(cauth, list) and len(cauth) == 2 and cauth[0] == 2 and (
                        (scope_repo, qbranch_chk, qchg_16) in auto_enq_blocked
                        or (scope_repo, qbranch_chk, qchg_16) in constrained_auto_enq_blocked
                    ):
                        raise ValueError("ERR_AUTO_ENQUEUE_BLOCKED: Change was withdrawn, evicted, or last queued with depends_on_change / CoLandGroupSpec and requires caller-authorized Enqueue")
                    allow_q_auto = (
                        (op[0] == 2)
                        or (
                            op[0] == 0 and bool(br_pol_q[0]) and op[1][4] is None and op[1][5] is None
                        )
                    )
                    tinfo_16 = verify_caller_auth(
                        scope_repo, 16, actor, sponsor, idem_k, rhash, cauth, h_clock,
                        req_verb_bit=4, req_roles=ROLE_PERMS_QUEUE,
                        allow_writer_auto=allow_q_auto, frame_node=h_node,
                    )
                    if op[0] == 0:
                        qadm_id, qbranch, qchg, qrev, qdep, qgrp_spec = op[1]
                        _req_int(qadm_id, 1, M_SQL_MAX - 1, "QueueOp::Enqueue.qadm_id")
                        dig_tuple(qrev)
                        ralg_q = repo_hash_algs[scope_repo]
                        if qgrp_spec is not None:
                            if not (isinstance(qgrp_spec, list) and len(qgrp_spec) == 4):
                                raise ValueError("CoLandGroupSpec must have 4 fields [group_id, member_nonce, expected_repos, group_commit]")
                            g_id, g_nonce, g_exp, g_commit = qgrp_spec
                            decode_fixed_ulid(g_id)
                            _req_bytes(g_nonce, 32, 32, "CoLandGroupSpec.member_nonce")
                            _req_int(g_exp, 2, 16, "CoLandGroupSpec.expected_repos")
                            if dig_tuple(g_commit)[0] != ralg_q:
                                raise ValueError("CoLandGroupSpec.group_commit HashAlg disagrees with repository default_hash_alg")
                            if g_id in landed_co_land_groups:
                                raise ValueError("ERR_COLAND_GROUP_ALREADY_LANDED: co_land_group already landed")
                            if any(
                                qr_g == scope_repo and qv_g["co_land_group"] is not None and qv_g["co_land_group"][0] == g_id
                                for (qr_g, _, _), qv_g in pre_frame_queue_entries.items()
                            ):
                                raise ValueError("ERR_COLAND_GROUP_DUPLICATE_REPO: co_land_group already has an active QueueEntry in this repository")
                        want_qadm = next_qadm_id_by_repo.get(scope_repo, 1)
                        if qadm_id != want_qadm:
                            raise ValueError(f"Enqueue qadm_id {qadm_id} != next_qadm_id {want_qadm}")
                        c_rec = changes.get((scope_repo, qchg))
                        r_rec = revisions.get((scope_repo, qrev[1]))
                        if (
                            c_rec is None or r_rec is None or c_rec["heads"] != [qrev]
                            or c_rec["status"] in (4, 7) or _is_head_landed(c_rec) or r_rec["has_conflicts"]
                            or qrev[1] in c_rec["landed_revs"]
                            or (scope_repo, qbranch, qchg) in queue_entries
                        ):
                            raise ValueError("Enqueue requires existing non-queued Change with sole conflict-free head == expected_rev")
                        if cauth[0] == 2:
                            if c_rec["status"] == 6:
                                raise ValueError("ERR_AUTO_ENQUEUE_BLOCKED: WriterAutonomous Enqueue forbidden on NeedsRepair Change")
                            landed_set_q = all_landed_in_repo.get(scope_repo, set())
                            chk_r = r_rec
                            seen_ar: set[bytes] = set()
                            while chk_r is not None:
                                if chk_r["base_rev"] is not None and chk_r["base_rev"][1] not in landed_set_q:
                                    raise ValueError("ERR_AUTO_ENQUEUE_UNLANDED_BASE: WriterAutonomous Enqueue requires an already-landed base_revision")
                                if chk_r["origin"] in (3, 5) and chk_r["actor"] in node_keys and len(chk_r["parents"]) == 1:
                                    pb_ar = chk_r["parents"][0][1]
                                    if pb_ar in seen_ar:
                                        break
                                    seen_ar.add(pb_ar)
                                    chk_r = revisions.get((scope_repo, pb_ar))
                                else:
                                    break
                        # Validate `.wvn/policy.toml` <-> `.wvn/policy.cbor` consistency AND branch membership on candidate policy (`PS-MUT-QUE-01` + `EnqueuePolicy.lean`)
                        cand_pol_dq, cand_pol_q = effective_policy_from_tree(
                            scope_repo, r_rec["flat_files"], r_rec["file_bytes"], ord_idx, vis_q,
                            allow_future_redaction=True, skip_toml_check=False,
                        )
                        if cand_pol_dq != bp_q and qbranch not in dict(cand_pol_q[7].items):
                            raise ValueError(f"ERR_UNCONFIGURED_BRANCH: branch {qbranch!r} missing from candidate PolicyConfig.branches")
                        if qdep is not None:
                            validate_segment_id(qdep, "QueueOp.depends_on_change")
                            if qdep == qchg:
                                raise ValueError("Enqueue depends_on_change self-cycle")
                            dep_c_rec = changes.get((scope_repo, qdep))
                            live_dep_landed_chgs_br = {
                                revisions[(scope_repo, rb_l)]["change_id"]
                                for rb_l in dep_landed_on_branch.get((scope_repo, qbranch), set())
                                if (scope_repo, rb_l) in revisions
                            }
                            if qdep not in live_dep_landed_chgs_br:
                                if dep_c_rec is None or dep_c_rec["status"] == 7:
                                    raise ValueError("Enqueue depends_on_change unknown or Abandoned")
                                if (scope_repo, qbranch, qdep) not in pre_frame_queue_entries:
                                    raise ValueError("Enqueue depends_on_change is neither queued nor landed on branch")
                            seen_d: set[str] = {qchg}
                            cur_d: str | None = qdep
                            depth = 0
                            while cur_d is not None:
                                if cur_d in seen_d:
                                    raise ValueError("Enqueue depends_on_change cycle")
                                seen_d.add(cur_d)
                                depth += 1
                                if depth > 64:
                                    raise ValueError("Enqueue depends_on_change exceeds depth 64")
                                q_cur = pre_frame_queue_entries.get((scope_repo, qbranch, cur_d))
                                if q_cur is None:
                                    break
                                cur_d = q_cur["depends_on"]
                        enq_caller: dict[str, Any] | None = None
                        if cauth[0] == 0:
                            enq_caller = {
                                "sponsor": sponsor,
                                "actors": {actor},
                                "keys": {dig_tuple(cauth[1][0])},
                                "tokens": set(),
                                "issuers": set(),
                            }
                        elif cauth[0] == 1 and tinfo_16 is not None:
                            enq_caller = {
                                "sponsor": sponsor,
                                "actors": set(tinfo_16["chain_actors"]),
                                "keys": set(tinfo_16["chain_holder_keys"]) | {tinfo_16["root_issuer_key"]},
                                "tokens": set(tinfo_16["chain_token_ids"]),
                                "issuers": {tinfo_16["root_issuer_id"]},
                            }
                        if cauth[0] != 2:
                            auto_enq_blocked.discard((scope_repo, qbranch, qchg))
                            if qgrp_spec is not None or qdep is not None:
                                constrained_auto_enq_blocked.add((scope_repo, qbranch, qchg))
                            else:
                                constrained_auto_enq_blocked.discard((scope_repo, qbranch, qchg))
                        queue_entries[(scope_repo, qbranch, qchg)] = {
                            "qadm_id": qadm_id,
                            "expected_rev": qrev,
                            "depends_on": qdep,
                            "co_land_group": qgrp_spec,
                            "enqueued_by": enq_caller,
                        }
                        next_qadm_id_by_repo[scope_repo] = qadm_id + 1
                        c_rec["status"] = 4
                    elif op[0] == 1:
                        qbranch, qchg = op[1]
                        if (scope_repo, qbranch, qchg) not in queue_entries:
                            raise ValueError("Withdraw on non-queued Change")
                        queue_entries.pop((scope_repo, qbranch, qchg), None)
                        auto_enq_blocked.add((scope_repo, qbranch, qchg))
                        c_wd = changes.get((scope_repo, qchg))
                        if c_wd is not None:
                            c_wd["status"] = _restore_change_status(scope_repo, qchg)
                    else:
                        qbranch, qchg, qadm_id, reason = op[1]
                        _req_int(qadm_id, 1, M_SQL_MAX - 1, "EvictToNeedsRepair.qadm_id")
                        if not (isinstance(reason, list) and len(reason) == 2 and _is_int(reason[0]) and reason[0] in (0, 1) and isinstance(reason[1], list)):
                            raise ValueError("malformed EvictReason")
                        qrec = queue_entries.get((scope_repo, qbranch, qchg))
                        if qrec is None or qrec["qadm_id"] != qadm_id:
                            raise ValueError("EvictToNeedsRepair on non-queued Change or mismatched qadm_id")
                        if reason[0] == 0:
                            if len(reason[1]) != 1:
                                raise ValueError("EvictReason::MergeConflict must have 1 field [conflict_base_rev]")
                            cbase = reason[1][0]
                            dig_tuple(cbase)
                            if cbase != branch_tips.get((scope_repo, qbranch)) or (scope_repo, cbase[1]) not in revisions:
                                raise ValueError("EvictToNeedsRepair conflict_base_rev != current BranchTip")
                            cb_rev = revisions[(scope_repo, cbase[1])]
                            qe_rev = revisions[(scope_repo, qrec["expected_rev"][1])]
                            eb_flat = revisions[(scope_repo, qe_rev["base_rev"][1])]["flat_files"] if qe_rev["base_rev"] else {}
                            eb_bytes = revisions[(scope_repo, qe_rev["base_rev"][1])]["file_bytes"] if qe_rev["base_rev"] else {}
                            has_real_conflict = False
                            for mp_k in (set(eb_flat) | set(qe_rev["flat_files"]) | set(cb_rev["flat_files"])):
                                vb_m, va_m, vt_m = eb_flat.get(mp_k), qe_rev["flat_files"].get(mp_k), cb_rev["flat_files"].get(mp_k)
                                if vt_m != vb_m and va_m != vb_m and va_m != vt_m:
                                    if (
                                        vb_m is None or va_m is None or vt_m is None
                                        or vb_m[0] != 0 or va_m[0] != 0 or vt_m[0] != 0
                                        or vb_m[1][2] or va_m[1][2] or vt_m[1][2]
                                        or not (vb_m[1][3] == va_m[1][3] == vt_m[1][3])
                                        or eb_bytes.get(mp_k) is None or qe_rev["file_bytes"].get(mp_k) is None or cb_rev["file_bytes"].get(mp_k) is None
                                        or diff3_merge_nonoverlapping(eb_bytes[mp_k], qe_rev["file_bytes"][mp_k], cb_rev["file_bytes"][mp_k]) is None
                                    ):
                                        has_real_conflict = True
                                        break
                            if not has_real_conflict:
                                raise ValueError("EvictToNeedsRepair claims MergeConflict on cleanly mergeable trees")
                        else:
                            if len(reason[1]) != 5:
                                raise ValueError("EvictReason::CheckFailed must have 5 fields")
                            r_chk, r_cspec, r_csdig, r_bsdig, sids = reason[1]
                            validate_scoped_id(r_chk, "EvictReason.check_id")
                            dig_tuple(r_cspec)
                            dig_tuple(r_csdig)
                            if r_bsdig is not None:
                                dig_tuple(r_bsdig)
                            if not (isinstance(sids, list) and 1 <= len(sids) <= 9) or len({dig_tuple(x) for x in sids}) != len(sids):
                                raise ValueError("EvictToNeedsRepair settlement_ids invalid or duplicate")
                            pchk_ev = dict(pol_q[5].items).get(r_chk)
                            if pchk_ev is None or r_chk not in (set(br_pol_q[8]) | set(br_pol_q[9])) or pchk_ev[0] != r_cspec:
                                raise ValueError("EvictToNeedsRepair check_id/check_spec_digest is not configured on branch policy")
                            want_plat_ev, want_assur_ev = pchk_ev[1], pchk_ev[2]
                            need_fails = 1
                            cand_tree_ev: list | None = None
                            base_tree_ev: list | None = None
                            for sid_ev in sids:
                                fs = settlements.get((scope_repo, sid_ev[1]))
                                if fs is None or fs["payload"][3][0] != 1:
                                    raise ValueError("EvictToNeedsRepair cites unknown or non-Failed settlement")
                                frun_ev, frk_ev = fs["runner_id"], fs["signer_key"]
                                if (
                                    frun_ev in revoked_runners or frk_ev in revoked_keys
                                    or scope_repo not in runner_repos.get(frun_ev, set())
                                    or runner_info.get(frun_ev) != (want_plat_ev, want_assur_ev)
                                ):
                                    raise ValueError("EvictToNeedsRepair settlement from unauthorized or wrong-assurance/platform runner")
                                fp = fs["payload"][3][1]
                                qt = fp[5]
                                if (
                                    fp[9] != 0 or qt is None
                                    or qt[0] != scope_repo or qt[1] != qbranch or qt[2] != qchg or qt[3] != qadm_id
                                    or qt[4] != qrec["expected_rev"]
                                    or qt[6] != r_chk or qt[7] != r_cspec or qt[8] != r_csdig or qt[9] != r_bsdig
                                ):
                                    raise ValueError("EvictToNeedsRepair settlement does not match queued expected_rev/period or is not DeterministicCheckFailure")
                                need_fails = 1 + fs["cspec"][10]
                                if cand_tree_ev is not None and cand_tree_ev != qt[5]:
                                    raise ValueError("EvictToNeedsRepair settlements disagree on candidate_tree")
                                cand_tree_ev = qt[5]
                                base_tree_ev = fp[2]
                            if len(sids) < need_fails:
                                raise ValueError("EvictToNeedsRepair has fewer than 1 + flake_retries deterministic failures")
                            if cand_tree_ev is not None:
                                cf_ev, cb_ev, cd_ev, _ = verify_tree_closure(scope_repo, cand_tree_ev, ord_idx, vis_q)
                                qe_rev_ev = revisions[(scope_repo, qrec["expected_rev"][1])]
                                cur_tip_ev = branch_tips.get((scope_repo, qbranch))
                                if cur_tip_ev is None or qe_rev_ev["base_rev"] == cur_tip_ev:
                                    if cand_tree_ev != qe_rev_ev["tree_id"]:
                                        raise ValueError("EvictToNeedsRepair candidate_tree disagrees with queued expected_rev.tree")
                                else:
                                    tip_rec_ev = revisions[(scope_repo, cur_tip_ev[1])]
                                    ab_flat_ev = revisions[(scope_repo, qe_rev_ev["base_rev"][1])]["flat_files"] if qe_rev_ev["base_rev"] is not None else {}
                                    ab_bytes_ev = revisions[(scope_repo, qe_rev_ev["base_rev"][1])]["file_bytes"] if qe_rev_ev["base_rev"] is not None else {}
                                    for p_ev in (set(ab_flat_ev) | set(qe_rev_ev["flat_files"]) | set(tip_rec_ev["flat_files"]) | set(cf_ev)):
                                        vb_e, va_e, vt_e, vp_e = ab_flat_ev.get(p_ev), qe_rev_ev["flat_files"].get(p_ev), tip_rec_ev["flat_files"].get(p_ev), cf_ev.get(p_ev)
                                        if vt_e == vb_e:
                                            if vp_e != va_e:
                                                raise ValueError("EvictToNeedsRepair candidate_tree is not the merged queued change")
                                        elif va_e == vb_e:
                                            if vp_e != vt_e:
                                                raise ValueError("EvictToNeedsRepair candidate_tree is not the merged queued change")
                                        elif va_e == vt_e:
                                            if vp_e != va_e:
                                                raise ValueError("EvictToNeedsRepair candidate_tree is not the merged queued change")
                                        else:
                                            if (
                                                vb_e is None or va_e is None or vt_e is None or vp_e is None
                                                or vb_e[0] != 0 or va_e[0] != 0 or vt_e[0] != 0 or vp_e[0] != 0
                                                or vb_e[1][2] or va_e[1][2] or vt_e[1][2] or vp_e[1][2]
                                                or not (vb_e[1][3] == va_e[1][3] == vt_e[1][3] == vp_e[1][3])
                                            ):
                                                raise ValueError("EvictToNeedsRepair candidate_tree has type/mode/chunked conflict")
                                            bb_e, ba_e, bt_e, bp_e = ab_bytes_ev.get(p_ev), qe_rev_ev["file_bytes"].get(p_ev), tip_rec_ev["file_bytes"].get(p_ev), cb_ev.get(p_ev)
                                            if bb_e is not None and ba_e is not None and bt_e is not None and bp_e is not None:
                                                if diff3_merge_nonoverlapping(bb_e, ba_e, bt_e) != bp_e:
                                                    raise ValueError("EvictToNeedsRepair candidate_tree disagrees with CleanAutoRestack3Way")
                                first_fs = settlements[(scope_repo, sids[0][1])]
                                if r_csdig != compute_scope_digest_for_tree(scope_repo, cand_tree_ev, cf_ev, cd_ev, first_fs["cspec"]):
                                    raise ValueError("EvictToNeedsRepair cand_scope_digest disagrees with candidate_tree")
                                bf_ev, bd_ev = (None, 1)
                                if base_tree_ev is not None:
                                    bf_ev, _, bd_ev, _ = verify_tree_closure(scope_repo, base_tree_ev, ord_idx, vis_q)
                                if any(
                                    check_satisfied_11(
                                        scope_repo, base_tree_ev, bf_ev, bd_ev, cand_tree_ev, cf_ev, cd_ev, r_chk, pchk_ev, rec_e, h_clock,
                                        min_assurance=br_pol_q[4], ord_i=ord_idx, vis_pks=vis_q,
                                    )
                                    for (rr_id, _), rec_e in receipts.items()
                                    if rr_id == scope_repo
                                ):
                                    raise ValueError("EvictToNeedsRepair vetoed by live CheckSatisfied receipt")
                        queue_entries.pop((scope_repo, qbranch, qchg), None)
                        auto_enq_blocked.add((scope_repo, qbranch, qchg))
                        c_ev = changes.get((scope_repo, qchg))
                        if c_ev is not None:
                            if _is_head_landed(c_ev):
                                c_ev["status"] = 5
                            elif c_ev["status"] != 7:
                                c_ev["status"] = 6
                else:
                    verify_caller_auth(
                        scope_repo, 16, actor, sponsor, idem_k, rhash, cauth, h_clock,
                        req_verb_bit=4, req_roles=ROLE_PERMS_QUEUE,
                        allow_writer_auto=(op[0] in (0, 2)), frame_node=h_node,
                    )
            elif tag == 17:
                if scope_repo is None or scope_repo not in repos:
                    raise ValueError("CommitLanding MUST be per-repo scoped (scope_repo != null)")
                lg_id, win, actor, lsponsor, idem_k, rhash, cauth = body
                decode_fixed_ulid(lg_id)
                prev_lg_ord = seen_landing_group_ord.get(lg_id)
                if prev_lg_ord is not None and prev_lg_ord != ord_idx:
                    raise ValueError("landing_group_id reused across distinct journal frames")
                seen_landing_group_ord[lg_id] = ord_idx
                lg_repos = seen_landing_group_repos.setdefault(lg_id, set())
                if scope_repo in lg_repos or len(lg_repos) >= 16:
                    raise ValueError("duplicate repo_id or > 16 repos in one landing_group_id")
                lg_repos.add(scope_repo)
                if lsponsor in revoked_principals and lsponsor != h_node:
                    raise ValueError("CommitLanding sponsor revoked")
                if len(win) != 12:
                    raise ValueError("RepoLandingWindow v0.25 must have 12 fields (including co_landed_consumers)")
                check_idem_and_req_hash(scope_repo, 17, body, actor, idem_k, rhash)
                (
                    w_repo, branch, exp_tip, b_pol_dig, c_pol_dig, items,
                    ev_rids, cons_rids, co_cons, pinned_land, pol_ovr, retract_rec,
                ) = win
                validate_segment_id(w_repo, "RepoLandingWindow.repo_id")
                validate_slash_id(branch, "RepoLandingWindow.branch")
                if (
                    w_repo != scope_repo or branch_tips.get((w_repo, branch)) != exp_tip
                    or not (isinstance(items, list) and 1 <= len(items) <= 64)
                    or not (isinstance(ev_rids, list) and len(ev_rids) <= 256)
                    or not (isinstance(cons_rids, list) and len(cons_rids) <= 256)
                    or not (isinstance(co_cons, list) and len(co_cons) <= 64)
                ):
                    raise ValueError("CommitLanding repo/expected_tip/window/receipt-list bounds mismatch")
                verify_pinned_packs(w_repo, pinned_land, max_count=512)

                ralg = repo_hash_algs[w_repo]
                bp_dig = bootstrap_policy_digest(ralg)
                vis_pks = set(pre_pack_keys.get(w_repo, set()))
                cur_live_pks = vis_pks

                if filter_repo is None or w_repo == filter_repo:
                    # Enforce Ring 0 MergeTrain permission (`WriterAutonomous` requires active QueueEntry) & cryptographic `CoLandGroupSpec` co-landing!
                    for it_q in items:
                        if not (isinstance(it_q, list) and len(it_q) == 9):
                            raise ValueError("LandedRevisionItem must have 9 fields")
                        validate_segment_id(it_q[0], "LandedRevisionItem.change_id")
                        q_rec_it = pre_frame_queue_entries.get((w_repo, branch, it_q[0]))
                        if cauth[0] == 2:
                            if q_rec_it is None or q_rec_it["expected_rev"] != it_q[2]:
                                raise ValueError("ERR_WRITER_AUTO_NOT_QUEUED: WriterAutonomous CommitLanding requires active QueueEntry with expected_rev == item.revision_id")
                            eq_c = q_rec_it.get("enqueued_by")
                            if eq_c is not None and (
                                eq_c["sponsor"] in revoked_principals
                                or bool(eq_c.get("actors", set()) & revoked_principals)
                                or bool(eq_c["keys"] & revoked_keys)
                                or bool(eq_c["tokens"] & revoked_tokens)
                                or bool(eq_c["issuers"] & revoked_issuers)
                                or not (effective_roles(w_repo, eq_c["sponsor"]) & ROLE_PERMS_QUEUE)
                            ):
                                raise ValueError("ERR_QUEUE_CALLER_REVOKED: QueueEntry authorizing WriterAutonomous CommitLanding was signed by a revoked principal/actor/key/token/issuer or caller lacking QueueManage role")
                        if q_rec_it is not None and q_rec_it["co_land_group"] is not None:
                            g_id, g_nonce, g_exp_repos, g_commit = q_rec_it["co_land_group"]
                            if g_id in landed_co_land_groups:
                                raise ValueError("ERR_COLAND_GROUP_ALREADY_LANDED: co_land_group already landed")
                            if filter_repo is None:
                                matched_g: list[tuple[str, str, str]] = []
                                for mk_lg in frame_landed_items_by_lg.get(lg_id, []):
                                    mq_rec = pre_frame_queue_entries.get(mk_lg)
                                    if mq_rec is not None and mq_rec["co_land_group"] is not None and mq_rec["co_land_group"][0] == g_id:
                                        matched_g.append(mk_lg)
                                if len(matched_g) != g_exp_repos or len({mr_g for mr_g, _, _ in matched_g}) != g_exp_repos:
                                    raise ValueError(f"ERR_INCOMPLETE_COLAND_GROUP: co_land_group requires {g_exp_repos} distinct repositories co-landing in one frame with matching landing_group_id")
                                m_tags: list[list] = []
                                for mk_lg in matched_g:
                                    p_spec = pre_frame_queue_entries[mk_lg]["co_land_group"]
                                    if p_spec[2] != g_exp_repos:
                                        raise ValueError("ERR_COLAND_GROUP_MISMATCH: partner expected_repos disagrees")
                                    m_tags.append(compute_coland_member_tag(p_spec[1], mk_lg[0], mk_lg[1], mk_lg[2], repo_hash_algs[mk_lg[0]]))
                                if compute_coland_group_commit(g_id, m_tags, ralg) != g_commit:
                                    raise ValueError("ERR_COLAND_GROUP_MISMATCH: co-landed partners disagree with cryptographic CoLandGroupSpec.group_commit")
                            else:
                                if withheld_count < g_exp_repos - 1:
                                    raise ValueError("ERR_INCOMPLETE_COLAND_GROUP: filtered frame lacks co-landed partner slots")
                            groups_landed_in_frame.add(g_id)

                    # Check ONLY the repository's primary branch (`repo_primary_branch[w_repo]`, first branch ever landed) when cutting a new branch (`PS-MUT-LAND-01`)!
                    protecting_pols: list[tuple[list, list]] = []  # [(pol_obj, br_pol_entry)]
                    repo_has_any_branch = w_repo in repo_primary_branch
                    if exp_tip is None and repo_has_any_branch:
                        prim_br = repo_primary_branch[w_repo]
                        prim_pdig = branch_policies.get((w_repo, prim_br))
                        if prim_pdig is not None and prim_pdig != bp_dig:
                            prim_raw = resolve_member(w_repo, prim_pdig, 13, ord_idx, cur_live_pks, allow_future_redaction=False)
                            assert prim_raw is not None
                            prim_pobj = cbor_decode(prim_raw)
                            prim_bmap = dict(prim_pobj[7].items)
                            if branch in prim_bmap:
                                protecting_pols.append((prim_pobj, prim_bmap[branch]))

                    # Determine initial base revision/tree/policy (supporting new branches cut from landed commits!)
                    first_base_rev = items[0][3]
                    need_root_ga_approval = False
                    if exp_tip is not None:
                        if first_base_rev != exp_tip:
                            raise ValueError("LandedRevisionItem[0].base_revision must equal expected_tip on existing branch")
                        r0_info = revisions[(w_repo, exp_tip[1])]
                        r0_tree = r0_info["tree_id"]
                        r0_flat = r0_info["flat_files"]
                        r0_dirs = r0_info["total_dirs"]
                        want_b_pol = branch_policies[(w_repo, branch)]
                        if b_pol_dig != want_b_pol:
                            raise ValueError("CommitLanding b_policy_digest disagrees with current branch policy")
                    else:
                        if first_base_rev is None:
                            if repo_has_any_branch:
                                if protecting_pols:
                                    raise ValueError("parentless new branch forbidden when an active repo policy protects the branch")
                                need_root_ga_approval = True
                            r0_tree, r0_flat, r0_dirs = None, {}, 1
                            if b_pol_dig is not None:
                                raise ValueError("root branch CommitLanding must have b_policy_digest == null")
                        else:
                            if first_base_rev[1] not in all_landed_in_repo.get(w_repo, set()):
                                raise ValueError("new branch fork base_revision must be an already-landed Revision in repo")
                            r0_info = revisions[(w_repo, first_base_rev[1])]
                            r0_tree = r0_info["tree_id"]
                            r0_flat = r0_info["flat_files"]
                            r0_dirs = r0_info["total_dirs"]
                            fork_pol_dig, _ = effective_policy_from_tree(w_repo, r0_flat, r0_info["file_bytes"], ord_idx, vis_pks)
                            if b_pol_dig not in (fork_pol_dig, None if fork_pol_dig == bp_dig else fork_pol_dig):
                                raise ValueError("forked new branch b_policy_digest disagrees with fork base tree policy")

                    has_real_b_pol = (b_pol_dig is not None and b_pol_dig != bp_dig)
                    if not has_real_b_pol:
                        b_pol = BOOTSTRAP_POLICY_OBJ
                        eff_b_dig = bp_dig
                    else:
                        bp_raw = resolve_member(w_repo, b_pol_dig, 13, ord_idx, vis_pks, allow_future_redaction=False)
                        assert bp_raw is not None
                        b_pol = cbor_decode(bp_raw)
                        validate_policy_config_bounds(b_pol)
                        eff_b_dig = b_pol_dig

                    rk_rev_info = revisions.get((w_repo, items[-1][2][1]))
                    if rk_rev_info is None:
                        raise ValueError("CommitLanding final revision unknown")
                    rk_live_flat, rk_live_bytes, rk_live_dirs, _ = verify_tree_closure(
                        w_repo, items[-1][4], ord_idx, cur_live_pks, allow_future_redaction=True,
                    )
                    tree_c_pol_dig, c_pol_opt = effective_policy_from_tree(
                        w_repo, rk_live_flat, rk_live_bytes, ord_idx, vis_pks, allow_future_redaction=False,
                    )
                    assert tree_c_pol_dig is not None and c_pol_opt is not None
                    c_pol = c_pol_opt
                    if c_pol_dig != tree_c_pol_dig:
                        raise ValueError("CommitLanding c_policy_digest disagrees with .wvn/policy.cbor in landed Tree")

                    b_checks_map = dict(b_pol[5].items)
                    c_checks_map = dict(c_pol[5].items)
                    c_regs_map = dict(c_pol[6].items)
                    b_branches_map = dict(b_pol[7].items)
                    c_branches_map = dict(c_pol[7].items)
                    if has_real_b_pol and exp_tip is not None and branch not in b_branches_map:
                        raise ValueError(f"ERR_UNCONFIGURED_BRANCH: branch {branch!r} missing from base PolicyConfig.branches")
                    if c_pol_dig != bp_dig and branch not in c_branches_map:
                        raise ValueError(f"ERR_UNCONFIGURED_BRANCH: branch {branch!r} missing from candidate PolicyConfig.branches")
                    b_br_pol = b_branches_map.get(branch, BOOTSTRAP_POLICY_OBJ[7].items[0][1])
                    c_br_pol = c_branches_map.get(branch, BOOTSTRAP_POLICY_OBJ[7].items[0][1])
                    enforce_b_approver = (exp_tip is not None) or (has_real_b_pol and branch in b_branches_map)

                    semantic_policy_changed = (c_pol != b_pol)
                    if semantic_policy_changed and len(items) != 1:
                        raise ValueError("policy-modifying CommitLanding must land solo (k == 1)")
                    needs_policy_owner = semantic_policy_changed and not is_monotone_single_policy_tightening(b_pol, c_pol)

                    verify_caller_auth(
                        w_repo, 17, actor, lsponsor, idem_k, rhash, cauth, h_clock,
                        req_verb_bit=(6 if retract_rec is not None else 5), req_roles=ROLE_PERMS_LAND,
                        allow_writer_auto=(
                            retract_rec is None and bool(c_br_pol[1])
                            and (not enforce_b_approver or bool(b_br_pol[1]))
                            and all(bool(p_br[1]) for _, p_br in protecting_pols)
                        ),
                        frame_node=h_node,
                    )

                    # Enforce persistent protection when cutting a new branch protected by primary branch (`PS-MUT-LAND-01`)!
                    for p_obj_pr, p_br_pr in protecting_pols:
                        if c_pol_dig == bp_dig or branch not in c_branches_map or c_branches_map[branch] != p_br_pr:
                            raise ValueError(f"ERR_BRANCH_PROTECTION_DOWNGRADE: new branch {branch!r} tree must carry primary branch's PolicyConfig.branches[{branch!r}] rules")
                        p_chks_pr = dict(p_obj_pr[5].items)
                        p_regs_pr = dict(p_obj_pr[6].items)
                        for cid_pr in list(p_br_pr[8]) + list(p_br_pr[9]):
                            if c_checks_map.get(cid_pr) != p_chks_pr.get(cid_pr):
                                raise ValueError(f"ERR_BRANCH_PROTECTION_DOWNGRADE: new branch {branch!r} altered protected check {cid_pr!r}")
                        for cf_pr in p_br_pr[10]:
                            if cf_pr != "ast:markdown_docs_only":
                                if c_regs_map.get(cf_pr) != p_regs_pr.get(cf_pr):
                                    raise ValueError(f"ERR_BRANCH_PROTECTION_DOWNGRADE: new branch {branch!r} altered protected regenerator {cf_pr!r}")
                                rg_cid_pr = p_regs_pr[cf_pr][1]
                                if c_checks_map.get(rg_cid_pr) != p_chks_pr.get(rg_cid_pr):
                                    raise ValueError(f"ERR_BRANCH_PROTECTION_DOWNGRADE: new branch {branch!r} altered regenerator check {rg_cid_pr!r}")
                        if not set(c_pol[1]).issubset(set(p_obj_pr[1])) or c_pol[2] < p_obj_pr[2]:
                            raise ValueError(f"ERR_BRANCH_PROTECTION_DOWNGRADE: new branch {branch!r} weakened policy_owners or min_break_glass_owners")

                    # Pre-validate RetractRecord by walking base_revision lineage backwards from exp_tip (works across branch fork points!)
                    retract_span: list[bytes] = []
                    retract_discard: list[bytes] = []
                    retract_is_full_rollback = False
                    if retract_rec is not None:
                        if len(items) != 1 or revisions[(w_repo, items[0][2][1])]["origin"] != 6:
                            raise ValueError("RetractRecord requires solo CommitLanding (k == 1) with RevisionOrigin::Revert (6)")
                        if not (isinstance(retract_rec, list) and len(retract_rec) == 4):
                            raise ValueError("RetractRecord must have 4 fields")
                        rev_t_id, ret_range, aff_scopes, bump_ep = retract_rec
                        dig_tuple(rev_t_id)
                        _req_bool(bump_ep, "RetractRecord.bump_repo_taint_epoch")
                        if (
                            exp_tip is None or not isinstance(ret_range, list) or not (1 <= len(ret_range) <= 65_536)
                            or not isinstance(aff_scopes, list) or len(aff_scopes) > 4_096
                        ):
                            raise ValueError("RetractRecord.retracted_tip_range bounds mismatch")
                        rev_chain_back: list[bytes] = []
                        cur_b: bytes | None = exp_tip[1]
                        found_t = False
                        seen_walk: set[bytes] = set()
                        while cur_b is not None and cur_b not in seen_walk:
                            seen_walk.add(cur_b)
                            rev_chain_back.append(cur_b)
                            if cur_b == rev_t_id[1]:
                                found_t = True
                                break
                            cur_rec_w = revisions.get((w_repo, cur_b))
                            if cur_rec_w is None:
                                break
                            br_w = cur_rec_w["base_rev"]
                            cur_b = br_w[1] if br_w is not None else None
                        if not found_t:
                            raise ValueError("RetractRecord.retracted_tip_range bounds/lineage mismatch")
                        retract_span = list(reversed(rev_chain_back))
                        is_full_enum = len(retract_span) <= 65_536 and [dig_tuple(d)[1] for d in ret_range] == retract_span
                        is_two_endpoint = (
                            len(retract_span) > 65_536 and ret_range == [rev_t_id, exp_tip] and aff_scopes == [] and bump_ep is True
                        )
                        if not (is_full_enum or is_two_endpoint):
                            raise ValueError("RetractRecord.retracted_tip_range must be full contiguous lineage suffix [revert_rev_id .. expected_tip] (or two-endpoint overflow > 65,536)")
                        retract_discard = retract_span
                        # Verify Revert tree is one of the 3 exact, zero-heuristic forms (`v0.32`):
                        # Shape 1: full-suffix rollback (`cand.tree == pre_bad.tree`);
                        # Shape 2: exact clean inverse 3-way merge (`CleanAutoRestack3Way`) or exact per-path rollback to `pre_bad[p]`
                        #          (skipping byte comparison solely on paths redacted STRICTLY AFTER `ord_idx`);
                        # Shape 3: pure fix-forward retraction (`expected_tip != revert_rev_id` and `cand.tree == expected_tip.tree`).
                        rev_t_rec = revisions[(w_repo, rev_t_id[1])]
                        pre_bad_rec = revisions[(w_repo, rev_t_rec["base_rev"][1])] if rev_t_rec["base_rev"] is not None else None
                        pre_bad_flat = pre_bad_rec["flat_files"] if pre_bad_rec is not None else {}
                        pre_bad_bytes = pre_bad_rec["file_bytes"] if pre_bad_rec is not None else {}
                        bad_flat = rev_t_rec["flat_files"]
                        bad_bytes = rev_t_rec["file_bytes"]
                        exp_tip_rec = revisions[(w_repo, exp_tip[1])]
                        exp_tip_flat = exp_tip_rec["flat_files"]
                        exp_tip_bytes = exp_tip_rec["file_bytes"]
                        live_red_ret = live_redacted_by_repo.get(w_repo, set())
                        shape1_ok = (rk_live_flat == pre_bad_flat)
                        shape3_ok = (exp_tip != rev_t_id) and (rk_live_flat == exp_tip_flat)
                        shape2_ok = True
                        bad_touched = {p_bt for p_bt in (set(pre_bad_flat) | set(bad_flat)) if pre_bad_flat.get(p_bt) != bad_flat.get(p_bt)}
                        if not bad_touched:
                            shape2_ok = False
                        else:
                            for p_s2 in (set(pre_bad_flat) | set(bad_flat) | set(exp_tip_flat) | set(rk_live_flat)):
                                if p_s2 not in bad_touched:
                                    if rk_live_flat.get(p_s2) != exp_tip_flat.get(p_s2):
                                        shape2_ok = False
                                        break
                                else:
                                    vb_r, va_r, vt_r, vp_r = bad_flat.get(p_s2), pre_bad_flat.get(p_s2), exp_tip_flat.get(p_s2), rk_live_flat.get(p_s2)
                                    if vt_r == vb_r:
                                        if vp_r != va_r:
                                            shape2_ok = False
                                            break
                                    elif vt_r == va_r:
                                        if vp_r != va_r:
                                            shape2_ok = False
                                            break
                                    elif (
                                        vb_r is not None and va_r is not None and vt_r is not None and vp_r is not None
                                        and vb_r[0] == 0 and va_r[0] == 0 and vt_r[0] == 0 and vp_r[0] == 0
                                        and not (vb_r[1][2] or va_r[1][2] or vt_r[1][2] or vp_r[1][2])
                                        and vb_r[1][3] == va_r[1][3] == vt_r[1][3] == vp_r[1][3]
                                    ):
                                        # If any input blob was already redacted AT OR BEFORE this revert, cannot verify 3-way merge
                                        if any(x[1][0][1] in live_red_ret for x in (vb_r, va_r, vt_r, vp_r)):
                                            shape2_ok = False
                                            break
                                        bb_r, ba_r, bt_r, bp_r = bad_bytes.get(p_s2), pre_bad_bytes.get(p_s2), exp_tip_bytes.get(p_s2), rk_live_bytes.get(p_s2)
                                        if bb_r is None or ba_r is None or bt_r is None or bp_r is None:
                                            # All 4 blobs were unredacted at `ord_idx`; missing bytes were erased STRICTLY AFTER this revert (`RedactContent` r > ord_idx)
                                            continue
                                        inv_m = diff3_merge_nonoverlapping(bb_r, ba_r, bt_r)
                                        if inv_m is None or bp_r != inv_m:
                                            shape2_ok = False
                                            break
                                    else:
                                        shape2_ok = False
                                        break
                        retract_is_full_rollback = shape1_ok and not shape3_ok
                        if not (shape1_ok or shape2_ok or shape3_ok):
                            raise ValueError("RetractRecord false revert: candidate tree is neither full rollback, exact clean inverse merge, nor pure fix-forward retraction")
                        if bump_ep:
                            if aff_scopes != []:
                                raise ValueError("RetractRecord with bump_repo_taint_epoch=true must have empty affected_scope_digests (RetractEpoch.covers)")
                        else:
                            aff_list_b = [dig_tuple(d)[1] for d in aff_scopes]
                            if len(aff_list_b) != len(set(aff_list_b)):
                                raise ValueError("RetractRecord.affected_scope_digests contains duplicate ScopeDigests (RetractEpoch.covers)")
                            aff_set = set(aff_list_b)
                            pre_bad_tree = pre_bad_rec["tree_id"] if pre_bad_rec is not None else None
                            pre_bad_dirs = pre_bad_rec["total_dirs"] if pre_bad_rec is not None else 1
                            cur_vis_ret = set(vis_pks) | {pm[0] for pm in pinned_land}
                            exact_affected: set[bytes] = set()
                            for sp_rev_b in retract_span:
                                sp_rec = revisions[(w_repo, sp_rev_b)]
                                for pce_ret in dict(c_pol[5].items).values():
                                    cs_raw_ret = resolve_member(w_repo, pce_ret[0], 11, ord_idx, cur_vis_ret, allow_future_redaction=False)
                                    if cs_raw_ret is not None:
                                        cs_obj_ret = cbor_decode(cs_raw_ret)
                                        validate_check_spec_obj(cs_obj_ret)
                                        sd_tip = compute_scope_digest_for_tree(w_repo, sp_rec["tree_id"], sp_rec["flat_files"], sp_rec["total_dirs"], cs_obj_ret)
                                        sd_pre = (
                                            compute_scope_digest_for_tree(w_repo, pre_bad_tree, pre_bad_flat, pre_bad_dirs, cs_obj_ret)
                                            if pre_bad_tree is not None else None
                                        )
                                        if sd_tip != sd_pre:
                                            exact_affected.add(sd_tip[1])
                            if aff_set != exact_affected:
                                raise ValueError("RetractRecord with bump_repo_taint_epoch=false must list exact affected_scope_digests (RetractEpoch.covers)")

                    waived_base: set[str] = set()
                    waived_cons: set[tuple[str, str, str]] = set()
                    if pol_ovr is not None:
                        if not (isinstance(pol_ovr, list) and len(pol_ovr) == 4):
                            raise ValueError("PolicyOverrideRecord v0.28 must have 4 fields [waived_checks, waived_consumers, votes, reason]")
                        w_list, wc_list, votes, ovr_reason = pol_ovr
                        if not (
                            isinstance(w_list, list) and isinstance(wc_list, list)
                            and 1 <= (len(w_list) + len(wc_list)) <= 128
                            and isinstance(votes, list) and 1 <= len(votes) <= 64
                            and isinstance(ovr_reason, str) and 1 <= len(ovr_reason.encode("utf-8")) <= 4096
                        ):
                            raise ValueError("PolicyOverrideRecord bounds violation")
                        for wb_c in w_list:
                            validate_scoped_id(wb_c, "waived_checks")
                            waived_base.add(wb_c)
                        for wc_item in wc_list:
                            if not (isinstance(wc_item, list) and len(wc_item) == 3):
                                raise ValueError("waived_consumers item must be [downstream_repo, downstream_branch, check_id]")
                            validate_segment_id(wc_item[0], "waived_consumers.downstream_repo")
                            validate_slash_id(wc_item[1], "waived_consumers.downstream_branch")
                            validate_scoped_id(wc_item[2], "waived_consumers.check_id")
                            waived_cons.add((wc_item[0], wc_item[1], wc_item[2]))
                        pol_owner_roles = set(b_pol[1])
                        min_bg = max(1, int(b_pol[2]))
                        for p_obj_pr, _ in protecting_pols:
                            pol_owner_roles &= set(p_obj_pr[1])
                            min_bg = max(min_bg, int(p_obj_pr[2]))
                        any_human_owner = any(
                            principal_kind.get(pid) == 0 and pid not in revoked_principals
                            and bool(effective_roles(w_repo, pid) & pol_owner_roles)
                            for pid in principal_kind
                        )
                        bg_sponsors: set[str] = set()
                        for vcmd in votes:
                            vsp, vc = check_admin_cmd(vcmd, 17, h_ep, h_clock, w_repo, allow_repo_admin=w_repo, record_idem=False)
                            if not _cbor_eq(vc, [w_repo, branch, exp_tip, eff_b_dig, c_pol_dig, items[-1][2], w_list, wc_list, ovr_reason]):
                                raise ValueError("PolicyOverride vote payload mismatch")
                            if not (effective_roles(w_repo, vsp) & pol_owner_roles):
                                raise ValueError("PolicyOverride voter is not in R_0.policy.policy_owners")
                            if any_human_owner and principal_kind.get(vsp) != 0:
                                raise ValueError("PolicyOverride requires Human sponsor when any Human holds policy_owners")
                            bg_sponsors.add(vsp)
                        if len(bg_sponsors) < min_bg:
                            raise ValueError("PolicyOverride quorum < min_break_glass_owners")

                    prev_tree_id = r0_tree
                    prev_flat = r0_flat
                    prev_bytes: dict[str, bytes | None] = (
                        revisions[(w_repo, first_base_rev[1])]["file_bytes"] if first_base_rev is not None else {}
                    )
                    prev_dirs = r0_dirs
                    prev_rev_id = first_base_rev

                    ev_recs = []
                    for er in ev_rids:
                        if (w_repo, er[1]) not in receipts:
                            raise ValueError("CommitLanding evidence_receipt_id unknown")
                        ev_recs.append(receipts[(w_repo, er[1])])

                    driver_paths: set[str] = set()
                    for r_e in ev_recs:
                        for dp_k, _ in r_e["cspec"][7].items:
                            driver_paths.add(dp_k)

                    live_red_land = live_redacted_by_repo.get(w_repo, set())
                    already_landed_chgs = {
                        revisions[(w_repo, rb_l)]["change_id"]
                        for rb_l in dep_landed_on_branch.get((w_repo, branch), set())
                        if (w_repo, rb_l) in revisions
                    }
                    for idx_it, it in enumerate(items):
                        chg_id, s_app, rev_id, base_rev, tree_id, proj_tree, intent_id, landed_ms, is_tip = it
                        _req_int(landed_ms, 1, h_clock, "LandedRevisionItem.landed_at_ms")
                        _req_bool(is_tip, "LandedRevisionItem.is_batch_tip")
                        if intent_id is None or is_tip != (idx_it == len(items) - 1):
                            raise ValueError("LandedRevisionItem intent/timestamp/is_batch_tip invalid")
                        if base_rev != prev_rev_id:
                            raise ValueError("LandedRevisionItem base_revision chain mismatch")
                        q_dep_rec = queue_entries.get((w_repo, branch, chg_id))
                        if q_dep_rec is not None and q_dep_rec["depends_on"] is not None:
                            if q_dep_rec["depends_on"] not in already_landed_chgs:
                                raise ValueError(f"CommitLanding violates queued depends_on_change: {chg_id!r} landed before {q_dep_rec['depends_on']!r}")
                        chg_rec = changes.get((w_repo, chg_id))
                        if chg_rec is None or chg_rec.get("heads") != [rev_id]:
                            raise ValueError("CommitLanding requires single current Change head == revision_id")
                        rev_info = revisions.get((w_repo, rev_id[1]))
                        if (
                            rev_info is None or rev_info["change_id"] != chg_id
                            or rev_info["base_rev"] != base_rev
                            or rev_info["tree_id"] != tree_id or rev_info["intent_id"] != intent_id
                            or rev_info["has_conflicts"] or landed_ms < rev_info["created_at_ms"]
                        ):
                            raise ValueError("CommitLanding revision missing, base_revision mismatch, timestamp < created_at_ms, or has_conflicts")

                        # Re-verify item tree closure against current live packs (rejects landing any file redacted since submit via live_redacted_by_repo!)
                        cand_flat, cand_bytes, cand_dirs, _ = verify_tree_closure(
                            w_repo, tree_id, ord_idx, cur_live_pks, allow_future_redaction=True,
                        )
                        effective_policy_from_tree(w_repo, cand_flat, cand_bytes, ord_idx, vis_pks, allow_future_redaction=False)

                        ainfo = verify_signed_approval_obj(s_app, w_repo, chg_id, branch, h_clock, is_landing=True)
                        if not _is_same_change_ancestor(w_repo, chg_id, ainfo["approved_rev"][1], rev_id[1]):
                            raise ValueError("ApprovalRecord.approved_rev is not an ancestor of landed revision_id on Change")
                        asponsor = ainfo["approver_sponsor"]
                        approver_rset = effective_roles(w_repo, asponsor)
                        if need_root_ga_approval and 0 not in approver_rset:
                            raise ValueError("parentless new branch in non-empty repository requires GlobalAdmin approval")
                        active_br_pols = [c_br_pol] + ([b_br_pol] if enforce_b_approver else []) + [p_br for _, p_br in protecting_pols]
                        for br_p_chk in active_br_pols:
                            if not (approver_rset & set(br_p_chk[5])):
                                raise ValueError("CommitLanding approver lacks branch approver_roles")
                            if br_p_chk[6] and ainfo["approver_sponsor_kind"] != 0:
                                raise ValueError("branch require_human_sponsor violated")
                            if br_p_chk[7] and asponsor in chg_rec["all_sponsors"]:
                                raise ValueError("branch independent_sponsor_approval violated across cumulative Change sponsors")
                        if needs_policy_owner and not (approver_rset & set(b_pol[1])):
                            raise ValueError("PolicyCut requires approval from R_0.policy.policy_owners")
                        if protecting_pols and (c_pol_dig == bp_dig or branch not in c_branches_map):
                            if not all(bool(approver_rset & set(p_obj_pr[1])) for p_obj_pr, _ in protecting_pols):
                                raise ValueError(f"new branch {branch!r} protected by active repo policy cannot drop protection without policy_owners approval")

                        if proj_tree is None:
                            if ainfo["approved_rev"] != rev_id or ainfo["approved_tree"] != tree_id:
                                raise ValueError("SignedApproval covers a different Revision/Tree (code swapped after approval!)")
                        else:
                            proj_flat, proj_bytes, proj_dirs_cnt, proj_conf = verify_tree_closure(
                                w_repo, proj_tree, ord_idx, vis_pks, allow_future_redaction=True, allow_already_redacted=True,
                            )
                            if proj_conf:
                                raise ValueError("projected_tree cannot contain conflicts")
                            app_rev_rec = revisions[(w_repo, ainfo["approved_rev"][1])]
                            app_flat = app_rev_rec["flat_files"]
                            app_bytes = app_rev_rec["file_bytes"]
                            ab_flat: dict[str, tuple[int, Any]] = {}
                            ab_bytes: dict[str, bytes | None] = {}
                            if app_rev_rec["base_rev"] is not None:
                                ab_rec = revisions[(w_repo, app_rev_rec["base_rev"][1])]
                                ab_flat = ab_rec["flat_files"]
                                ab_bytes = ab_rec["file_bytes"]
                            all_3w = set(ab_flat) | set(app_flat) | set(prev_flat) | set(proj_flat)
                            for p3 in all_3w:
                                vb, va, vt, vp = ab_flat.get(p3), app_flat.get(p3), prev_flat.get(p3), proj_flat.get(p3)
                                if vt == vb:
                                    if vp != va:
                                        raise ValueError(f"3-way projection altered path {p3!r} untouched by target base")
                                elif va == vb:
                                    if vp != vt:
                                        raise ValueError(f"3-way projection altered target path {p3!r} untouched by approved change")
                                elif va == vt:
                                    if vp != va:
                                        raise ValueError(f"3-way projection dropped agreed change on {p3!r}")
                                else:
                                    if (
                                        vb is None or va is None or vt is None or vp is None
                                        or vb[0] != 0 or va[0] != 0 or vt[0] != 0 or vp[0] != 0
                                        or vb[1][2] or va[1][2] or vt[1][2] or vp[1][2]
                                        or not (vb[1][3] == va[1][3] == vt[1][3] == vp[1][3])
                                        or any(ent_m[1][0][1] in live_red_land for ent_m in (vb, va, vt, vp))
                                    ):
                                        raise ValueError(f"3-way projection on {p3!r} has non-mergable type/mode/chunked conflict or pre-landing redacted input")
                                    bb_r, ba_r, bt_r, bp_r = ab_bytes.get(p3), app_bytes.get(p3), prev_bytes.get(p3), proj_bytes.get(p3)
                                    if bb_r is not None and ba_r is not None and bt_r is not None and bp_r is not None:
                                        want_merged = diff3_merge_nonoverlapping(bb_r, ba_r, bt_r)
                                        if want_merged is None or bp_r != want_merged:
                                            raise ValueError(f"3-way projection on {p3!r} differs from repeatable CleanAutoRestack3Way merge")

                            cf_allow = set(c_br_pol[10])
                            if enforce_b_approver and semantic_policy_changed:
                                cf_allow &= set(b_br_pol[10])
                            diff_paths = {p for p in (set(proj_flat) | set(cand_flat)) if proj_flat.get(p) != cand_flat.get(p)}
                            manifests_unchanged = all(
                                not (mp == "Cargo.toml" or mp.endswith("/Cargo.toml") or mp == "package.json" or mp.endswith("/package.json"))
                                for mp in diff_paths
                            )
                            stable_manifests = {
                                mp for mp, ment in proj_flat.items()
                                if (mp == "Cargo.toml" or mp.endswith("/Cargo.toml") or mp == "package.json" or mp.endswith("/package.json"))
                                and ment[0] == 0 and not ment[1][3] and cand_flat.get(mp) == ment
                            }
                            repo_irrev_keys = {ik[3] for ik in irreversible_states if ik[0] == w_repo}
                            dispatched_ext_ops = {
                                ext_b
                                for (er, ext_b), atts_e in external_op_attempts.items()
                                if er == w_repo and any(
                                    dispatched_jobs.get((er, pk_e, pjk_e, patt_e), {}).get("terminal_kind") != 3
                                    for (pk_e, pjk_e, patt_e) in atts_e
                                )
                            }
                            linked_ext_ops = linked_external_ops_by_repo.get(w_repo, set())
                            if not dispatched_ext_ops.issubset(linked_ext_ops):
                                raise ValueError("ERR_TIER3_UNLINKED_EXTERNAL_EFFECT: unlinked ExternalEffect operation blocks carry-forward")
                            for dp in diff_paths:
                                if _is_tier3_irreversible_path(dp, repo_irrev_keys):
                                    raise ValueError(f"ERR_TIER3_CARRY_FORWARD_FORBIDDEN: irreversible/migration path {dp!r}")
                                ok_cf = False
                                if "ast:markdown_docs_only" in cf_allow and _is_prose_guard_path(dp, driver_paths):
                                    pb_md = proj_bytes.get(dp)
                                    cb_md = cand_bytes.get(dp)
                                    p_ent = proj_flat.get(dp)
                                    c_ent = cand_flat.get(dp)
                                    if (
                                        c_ent is not None and c_ent[0] == 0 and not c_ent[1][3]
                                        and c_ent[1][0][1] not in live_red_land
                                        and (p_ent is None or (p_ent[0] == 0 and not p_ent[1][3] and p_ent[1][0][1] not in live_red_land))
                                    ):
                                        if p_ent is None:
                                            if cb_md is None or extract_markdown_code_fences(cb_md) == []:
                                                ok_cf = True
                                        elif pb_md is not None and cb_md is not None:
                                            if extract_markdown_code_fences(pb_md) == extract_markdown_code_fences(cb_md):
                                                ok_cf = True
                                        else:
                                            # One or both .md versions were redacted AFTER this landing (`ord > ord_idx`)
                                            ok_cf = True
                                for reg_id, reg_ent in c_regs_map.items():
                                    if reg_id in cf_allow and manifests_unchanged and any(seg_glob_match(gp, dp) for gp in reg_ent[2]):
                                        r_tier, r_chk_id, _, r_lfmt = reg_ent
                                        p_ent_r = proj_flat.get(dp)
                                        c_ent_r = cand_flat.get(dp)
                                        if (
                                            c_ent_r is not None and c_ent_r[0] == 0 and not c_ent_r[1][3]
                                            and (p_ent_r is None or (p_ent_r[0] == 0 and not p_ent_r[1][3]))
                                            and r_chk_id in c_checks_map and c_checks_map[r_chk_id][2] == 1
                                        ):
                                            for er in ev_recs:
                                                art_map = dict(er["payload"][18].items)
                                                art_d = art_map.get(dp)
                                                if not (
                                                    er.get("job_kind") == 1
                                                    and er["payload"][8] == proj_tree
                                                    and art_d is not None and art_d[0] == 0
                                                    and art_d[1][0] == c_ent_r[1][0] and art_d[1][3] == c_ent_r[1][4]
                                                    and check_satisfied_11(w_repo, prev_tree_id, prev_flat, prev_dirs, proj_tree, proj_flat, proj_dirs_cnt, r_chk_id, c_checks_map[r_chk_id], er, h_clock, min_assurance=1, ord_i=ord_idx, vis_pks=cur_live_pks)
                                                ):
                                                    continue
                                                if r_tier == 2:
                                                    # Reject if any of the 4 lockfiles was ALREADY redacted BEFORE CommitLanding!
                                                    if any(
                                                        lent is not None and lent[0] == 0 and lent[1][0][1] in live_red_land
                                                        for lent in (ab_flat.get(dp), app_flat.get(dp), prev_flat.get(dp), cand_flat.get(dp))
                                                    ):
                                                        continue
                                                    w_prefix = f"__wvn_lockgraph/{dp}/"
                                                    w_keys = [f"{w_prefix}{sfx}" for sfx in ("prior", "approved", "base", "cand")]
                                                    if not all(wk in art_map for wk in w_keys):
                                                        continue
                                                    if any(art_map[wk][0] != 0 or art_map[wk][1][0][1] in live_red_land for wk in w_keys):
                                                        continue
                                                    w_blobs: list[bytes] = []
                                                    any_future_red_w = False
                                                    for wk in w_keys:
                                                        wd = art_map[wk]
                                                        _, w_raw = verify_blob_closure(w_repo, wd[1][0], wd[1][1], wd[1][2], wd[1][3], ord_idx, vis_pks, allow_future_redaction=True)
                                                        if w_raw is None:
                                                            any_future_red_w = True
                                                        else:
                                                            w_blobs.append(w_raw)
                                                    expected_lf_bids = [
                                                        None if lent is None else (lent[1][0] if lent[0] == 0 else None)
                                                        for lent in (ab_flat.get(dp), app_flat.get(dp), prev_flat.get(dp), cand_flat.get(dp))
                                                    ]
                                                    if not any_future_red_w and not verify_tier2_lockfile_union(
                                                        r_lfmt, ab_bytes.get(dp), app_bytes.get(dp), prev_bytes.get(dp), cand_bytes.get(dp),
                                                        lock_path=dp, ab_tree_bytes=ab_bytes, app_tree_bytes=app_bytes,
                                                        target_tree_bytes=prev_bytes, cand_tree_bytes=cand_bytes,
                                                        stable_manifest_paths=stable_manifests, cbor_witnesses=w_blobs,
                                                        expected_lockfile_blob_ids=expected_lf_bids,
                                                    ):
                                                        continue
                                                ok_cf = True
                                                break
                                if not ok_cf:
                                    raise ValueError(f"unapproved post-approval edit on {dp!r} outside carry_forward")

                        prev_rev_id = rev_id
                        prev_tree_id = tree_id
                        prev_flat = cand_flat
                        prev_bytes = cand_bytes
                        prev_dirs = cand_dirs
                        chg_rec["status"] = 5
                        chg_rec["landed_revs"].add(rev_id[1])
                        chg_rec["last_landed_ms"] = h_clock
                        queue_entries.pop((w_repo, branch, chg_id), None)
                        auto_enq_blocked.discard((w_repo, branch, chg_id))
                        constrained_auto_enq_blocked.discard((w_repo, branch, chg_id))
                        already_landed_chgs.add(chg_id)
                        landed_chgs_on_branch.setdefault((w_repo, branch), set()).add(chg_id)
                        landed_on_branch.setdefault((w_repo, branch), set()).add(rev_id[1])
                        dep_landed_on_branch.setdefault((w_repo, branch), set()).add(rev_id[1])
                        landed_seq_on_branch.setdefault((w_repo, branch), []).append(rev_id[1])
                        all_landed_in_repo.setdefault(w_repo, set()).add(rev_id[1])

                    rk_rev = items[-1][2]
                    rk_tree = items[-1][4]
                    for b_chk in b_br_pol[9]:
                        if b_chk not in waived_base:
                            if b_chk not in b_checks_map or not any(
                                check_satisfied_11(w_repo, r0_tree, r0_flat, r0_dirs, rk_tree, rk_live_flat, rk_live_dirs, b_chk, b_checks_map[b_chk], er, h_clock, min_assurance=b_br_pol[4], ord_i=ord_idx, vis_pks=cur_live_pks)
                                for er in ev_recs
                            ):
                                raise ValueError(f"unsatisfied R_0.policy base landing_check {b_chk!r}")
                    for p_obj_pr, p_br_pr in protecting_pols:
                        pr_chks_map = dict(p_obj_pr[5].items)
                        for p_chk in p_br_pr[9]:
                            if p_chk not in waived_base:
                                if p_chk not in pr_chks_map or not any(
                                    check_satisfied_11(w_repo, r0_tree, r0_flat, r0_dirs, rk_tree, rk_live_flat, rk_live_dirs, p_chk, pr_chks_map[p_chk], er, h_clock, min_assurance=p_br_pr[4], ord_i=ord_idx, vis_pks=cur_live_pks)
                                    for er in ev_recs
                                ):
                                    raise ValueError(f"unsatisfied active repo policy check {p_chk!r} protecting new branch {branch!r}")
                    for c_chk in list(c_br_pol[8]) + list(c_br_pol[9]):
                        if c_chk not in c_checks_map or not any(
                            check_satisfied_11(w_repo, r0_tree, r0_flat, r0_dirs, rk_tree, rk_live_flat, rk_live_dirs, c_chk, c_checks_map[c_chk], er, h_clock, min_assurance=c_br_pol[4], ord_i=ord_idx, vis_pks=cur_live_pks)
                            for er in ev_recs
                        ):
                            raise ValueError(f"unsatisfied R_k.policy check {c_chk!r}")

                    # Verify Required (mode == 0) cross-repo consumers from c_pol.consumers (`PS-MUT-LAND-01`: runner-verifiable bind_nonce, qualified waived_consumers!)
                    declared_consumers = {(cr[0], cr[1]) for cr in (list(b_pol[9]) + list(c_pol[9]))}
                    for cr in cons_rids:
                        if not (isinstance(cr, list) and len(cr) == 4 and isinstance(cr[3], bytes) and len(cr[3]) == 32):
                            raise ValueError("consumer_receipt_ids entry must be [downstream_repo, downstream_branch, receipt_id, bind_nonce(32B)]")
                        dig_tuple(cr[2])
                        if (cr[0], cr[1]) not in declared_consumers:
                            raise ValueError(f"undeclared foreign consumer_receipt_ids target {(cr[0], cr[1])}")
                    co_cons_set: set[tuple[str, str]] = set()
                    for cc_pair in co_cons:
                        ct = (cc_pair[0], cc_pair[1])
                        if ct not in declared_consumers or ct in co_cons_set:
                            raise ValueError(f"undeclared or duplicate co_landed_consumers target {ct}")
                        co_cons_set.add(ct)
                    co_map_lg = frame_landed_by_lg.get(lg_id, {})
                    actual_co_landed = {
                        ct for ct in co_map_lg.keys()
                        if ct != (w_repo, branch) and ct in declared_consumers
                    }
                    if filter_repo is None:
                        if co_cons_set != actual_co_landed:
                            raise ValueError("co_landed_consumers disagrees with co-framed CommitLanding entries")
                        # Also validate any extra/retired consumer_receipt_ids supplied are genuine logged upstream-bound receipts
                        for cr_repo, cr_branch, cr_rid, cr_nonce in cons_rids:
                            cr_rec = receipts.get((cr_repo, cr_rid[1]))
                            if cr_rec is None:
                                raise ValueError(f"unknown consumer_receipt_id for {cr_repo}:{cr_branch}")
                            cr_alg = repo_hash_algs[cr_repo]
                            want_up_c = compute_upstream_bind_commit(w_repo, branch, rk_rev, rk_tree, cr_nonce, cr_alg)
                            if cr_rec["payload"][22] != want_up_c:
                                raise ValueError(f"consumer_receipt_id for {cr_repo}:{cr_branch} lacks matching UpstreamBindCommit")
                    else:
                        if len(co_cons_set) > withheld_count:
                            raise ValueError("co_landed_consumers exceeds withheld sibling slots in filtered frame")

                    for d_repo, d_branch, d_chks, d_mode in list(c_pol[9]):
                        if d_mode == 0:
                            unwaived_d_chks = [dc for dc in d_chks if (d_repo, d_branch, dc) not in waived_cons]
                            if not unwaived_d_chks:
                                continue
                            matching_cr_items = [(cr_rid, cr_nonce) for cr_repo, cr_branch, cr_rid, cr_nonce in cons_rids if cr_repo == d_repo and cr_branch == d_branch]
                            if filter_repo is not None:
                                if len({dig_tuple(x[0]) for x in matching_cr_items}) < len(set(unwaived_d_chks)):
                                    raise ValueError(f"unsatisfied Required consumer checks for {d_repo}:{d_branch} in filtered bundle")
                            else:
                                d_alg = repo_hash_algs[d_repo]
                                d_vis = set(pre_pack_keys.get(d_repo, set()))
                                if (d_repo, d_branch) in co_cons_set:
                                    d_co_win = co_map_lg[(d_repo, d_branch)]
                                    d_target_tree = d_co_win[5][-1][4]
                                    d_pol_d = d_co_win[4]
                                    d_base_rev = d_co_win[2]
                                else:
                                    d_tip_rev = branch_tips.get((d_repo, d_branch))
                                    if d_tip_rev is None:
                                        raise ValueError(f"Required consumer {d_repo}:{d_branch} has no landed BranchTip")
                                    d_target_tree = revisions[(d_repo, d_tip_rev[1])]["tree_id"]
                                    d_pol_d = branch_policies[(d_repo, d_branch)]
                                    d_base_rev = revisions[(d_repo, d_tip_rev[1])]["base_rev"]
                                d_bp_dig = bootstrap_policy_digest(d_alg)
                                d_pol_obj = BOOTSTRAP_POLICY_OBJ if (d_pol_d is None or d_pol_d == d_bp_dig) else cbor_decode(
                                    resolve_member(d_repo, d_pol_d, 13, ord_idx, d_vis, allow_future_redaction=False)  # type: ignore[arg-type]
                                )
                                d_pchecks = dict(d_pol_obj[5].items)
                                d_bmap = dict(d_pol_obj[7].items)
                                d_min_assur = d_bmap[d_branch][4] if d_branch in d_bmap else 0
                                d_flat, _, d_dirs, _ = verify_tree_closure(d_repo, d_target_tree, ord_idx, d_vis)
                                db_tree, db_flat, db_dirs = (None, None, 1)
                                if d_base_rev is not None and (d_repo, d_base_rev[1]) in revisions:
                                    db_inf = revisions[(d_repo, d_base_rev[1])]
                                    db_tree, db_flat, db_dirs = db_inf["tree_id"], db_inf["flat_files"], db_inf["total_dirs"]
                                for d_chk in unwaived_d_chks:
                                    if d_chk not in d_pchecks:
                                        raise ValueError(f"Required consumer check {d_chk!r} missing from {d_repo} PolicyConfig")
                                    if not any(
                                        (d_repo, cr_rid[1]) in receipts and check_satisfied_11(
                                            d_repo, db_tree, db_flat, db_dirs, d_target_tree, d_flat, d_dirs,
                                            d_chk, d_pchecks[d_chk], receipts[(d_repo, cr_rid[1])], h_clock,
                                            expected_upstream_binding=compute_upstream_bind_commit(w_repo, branch, rk_rev, rk_tree, cr_nonce, d_alg),
                                            min_assurance=d_min_assur,
                                            ord_i=ord_idx,
                                            vis_pks=d_vis,
                                        )
                                        for cr_rid, cr_nonce in matching_cr_items
                                    ):
                                        raise ValueError(f"unsatisfied Required consumer check {d_repo}:{d_chk} bound to upstream {rk_rev[1].hex()[:8]}")

                    if retract_rec is not None:
                        ret_rev_d, _, aff_scopes, bump_ep = retract_rec
                        for rb in retract_discard:
                            landed_on_branch.get((w_repo, branch), set()).discard(rb)
                        if retract_is_full_rollback:
                            for rb in retract_discard:
                                dep_landed_on_branch.get((w_repo, branch), set()).discard(rb)
                        else:
                            dep_landed_on_branch.get((w_repo, branch), set()).discard(ret_rev_d[1])
                        if bump_ep:
                            repo_taint_epoch[w_repo] = repo_taint_epoch.get(w_repo, 0) + 1
                        else:
                            for sc_d in aff_scopes:
                                scope_taint_gen[(w_repo, sc_d[1])] = scope_taint_gen.get((w_repo, sc_d[1]), 0) + 1
                else:
                    verify_caller_auth(
                        w_repo, 17, actor, lsponsor, idem_k, rhash, cauth, h_clock,
                        req_verb_bit=(6 if retract_rec is not None else 5), req_roles=ROLE_PERMS_LAND,
                        allow_writer_auto=(retract_rec is None),
                        frame_node=h_node,
                    )

                repo_primary_branch.setdefault(w_repo, branch)
                branch_tips[(w_repo, branch)] = items[-1][2]
                branch_policies[(w_repo, branch)] = c_pol_dig
            elif tag == 18:
                if not (isinstance(body, list) and len(body) == 2 and _is_int(body[0]) and body[0] in (0, 1) and isinstance(body[1], list)):
                    raise ValueError("ReleaseLifecycle must be [0, PublishRelease] | [1, PromoteOrFailRelease]")
                if scope_repo is None or scope_repo not in repos:
                    raise ValueError("ReleaseLifecycle invalid repo")
                ralg = repo_hash_algs[scope_repo]
                bp_dig = bootstrap_policy_digest(ralg)
                if body[0] == 0:
                    if len(body[1]) != 7:
                        raise ValueError("PublishRelease must have 7 fields")
                    bundle, pinned_rel, actor, rsponsor, idem_k, rhash, cauth = body[1]
                    check_idem_and_req_hash(scope_repo, 18, body, actor, idem_k, rhash)
                    tinfo_18 = verify_caller_auth(scope_repo, 18, actor, rsponsor, idem_k, rhash, cauth, h_clock, req_verb_bit=9, req_roles=ROLE_PERMS_RELEASE_AND_SEQ)
                    verify_pinned_packs(scope_repo, pinned_rel, max_count=512)
                    if not (isinstance(bundle, list) and len(bundle) == 13):
                        raise ValueError("ReleaseBundle must have 13 fields")
                    (
                        bv, brepo, rel_id, track, brev_id, btree_id, bpol_dig,
                        build_rid, befp, vmeta_m, bprov, barts, req_rel_chks,
                    ) = bundle
                    _req_int(bv, 1, 1, "ReleaseBundle.version")
                    decode_fixed_ulid(rel_id)
                    validate_segment_id(brepo, "ReleaseBundle.repo_id")
                    validate_segment_id(track, "ReleaseBundle.track")
                    dig_tuple(brev_id)
                    dig_tuple(btree_id)
                    dig_tuple(bpol_dig)
                    dig_tuple(build_rid)
                    dig_tuple(befp)
                    validate_provenance_record(
                        bprov,
                        want_actor=actor,
                        want_sponsor=rsponsor,
                        want_sponsor_kind=principal_kind.get(rsponsor),
                        want_thread=tinfo_18["thread_id"] if tinfo_18 is not None else None,
                    )
                    if not isinstance(vmeta_m, CborMap) or not isinstance(barts, CborMap) or not (isinstance(req_rel_chks, list) and len(req_rel_chks) <= 128):
                        raise ValueError("ReleaseBundle maps/required_release_checks invalid")
                    for vmk, vmv in vmeta_m.items:
                        validate_segment_id(vmk, "ReleaseBundle.version_meta key")
                        _req_utf8(vmv, 0, 4096, "ReleaseBundle.version_meta value")
                    for ak_p, ak_d in barts.items:
                        validate_repo_path(ak_p)
                        validate_artifact_descriptor(ak_d)
                    for rc_18 in req_rel_chks:
                        validate_scoped_id(rc_18, "ReleaseBundle.required_release_checks")
                    if brepo != scope_repo or rsponsor in revoked_principals or rel_id in seen_release_ids or (scope_repo, rel_id) in releases:
                        raise ValueError("PublishRelease invalid header/sponsor or duplicate release_id")
                    seen_release_ids.add(rel_id)
                    if filter_repo is None or scope_repo == filter_repo:
                        vis_pks = set(pre_pack_keys.get(scope_repo, set()))
                        rev_r = revisions.get((scope_repo, brev_id[1]))
                        if rev_r is None or rev_r["tree_id"] != btree_id:
                            raise ValueError("PublishRelease revision unknown or tree_id mismatch")
                        tree_pol_dig, pol_obj = effective_policy_from_tree(scope_repo, rev_r["flat_files"], rev_r["file_bytes"], ord_idx, vis_pks)
                        if bpol_dig != tree_pol_dig:
                            raise ValueError("ReleaseBundle.policy_digest disagrees with released Tree policy")
                        tracks_map = dict(pol_obj[8].items)
                        pchecks_map = dict(pol_obj[5].items)
                        if track not in tracks_map:
                            raise ValueError("PublishRelease unknown release track in PolicyConfig")
                        src_branches, want_build_chk, pol_rel_chks, _ = tracks_map[track]
                        if list(req_rel_chks) != list(pol_rel_chks):
                            raise ValueError("ReleaseBundle.required_release_checks disagrees with PolicyConfig track")
                        if not any(brev_id[1] in landed_on_branch.get((scope_repo, sb), set()) for sb in src_branches):
                            raise ValueError("PublishRelease revision_id is not landed on track.source_branches")
                        brec = receipts.get((scope_repo, build_rid[1]))
                        if brec is None:
                            raise ValueError("PublishRelease build_receipt_id unknown")
                        if want_build_chk not in pchecks_map or not check_satisfied_11(
                            scope_repo, None, None, 1, btree_id, rev_r["flat_files"], rev_r["total_dirs"],
                            want_build_chk, pchecks_map[want_build_chk], brec, h_clock,
                            ord_i=ord_idx, vis_pks=vis_pks,
                        ):
                            raise ValueError("PublishRelease build_receipt_id fails CheckSatisfied for track.build_check_id")
                        if brec["payload"][8] != btree_id or brec["payload"][13] != befp:
                            raise ValueError("PublishRelease tree_id/env_fingerprint disagrees with build receipt")
                        built_arts = dict(brec["payload"][18].items)
                        for ak_name, ak_desc in barts.items:
                            if built_arts.get(ak_name) != ak_desc:
                                raise ValueError(f"PublishRelease artifact {ak_name!r} was NOT produced by build_receipt_id")
                    releases[(scope_repo, rel_id)] = {
                        "status": 1 if not req_rel_chks else 0,
                        "tree_id": btree_id,
                        "rev_id": brev_id,
                        "policy_digest": bpol_dig,
                        "required_checks": list(req_rel_chks),
                    }
                else:
                    if len(body[1]) != 3:
                        raise ValueError("PromoteOrFailRelease must have 3 fields")
                    rel_id, new_st, evs = body[1]
                    _req_int(new_st, 1, 2, "PromoteOrFailRelease.new_status")
                    if not (isinstance(evs, list) and len(evs) <= 128):
                        raise ValueError("PromoteOrFailRelease evidence_ids invalid")
                    rinfo = releases.get((scope_repo, rel_id))
                    if rinfo is None or rinfo["status"] != 0:
                        raise ValueError("PromoteOrFailRelease unknown/non-pending release")
                    req_chks = rinfo["required_checks"]
                    if filter_repo is None or scope_repo == filter_repo:
                        vis_pks = set(pre_pack_keys.get(scope_repo, set()))
                        bpol_dig = rinfo["policy_digest"]
                        pol_obj = BOOTSTRAP_POLICY_OBJ if bpol_dig == bp_dig else cbor_decode(
                            resolve_member(scope_repo, bpol_dig, 13, ord_idx, vis_pks, allow_future_redaction=False)  # type: ignore[arg-type]
                        )
                        pchecks_map = dict(pol_obj[5].items)
                        rev_r = revisions[(scope_repo, rinfo["rev_id"][1])]
                        if new_st == 1:
                            if len(evs) != len(req_chks):
                                raise ValueError("PromoteOrFailRelease(Verified) evidence_ids count != required_release_checks")
                            for want_chk, ev_dig in zip(req_chks, evs):
                                erec = receipts.get((scope_repo, ev_dig[1]))
                                if erec is None or want_chk not in pchecks_map:
                                    raise ValueError("PromoteOrFailRelease missing receipt or PolicyCheckEntry")
                                if not check_satisfied_11(
                                    scope_repo, None, None, 1, rinfo["tree_id"], rev_r["flat_files"], rev_r["total_dirs"],
                                    want_chk, pchecks_map[want_chk], erec, h_clock,
                                    ord_i=ord_idx, vis_pks=vis_pks,
                                ):
                                    raise ValueError(f"PromoteOrFailRelease receipt fails CheckSatisfied for {want_chk!r}")
                        else:
                            if not evs:
                                raise ValueError("PromoteOrFailRelease(FailedChecks) requires >= 1 failing SettlementId")
                            for ev_dig in evs:
                                fset = settlements.get((scope_repo, ev_dig[1]))
                                if fset is None or fset["payload"][3][0] != 1 or fset["payload"][1][2] not in req_chks:
                                    raise ValueError("PromoteOrFailRelease(FailedChecks) invalid failing settlement")
                                fchk = fset["payload"][1][2]
                                if fchk not in pchecks_map:
                                    raise ValueError("PromoteOrFailRelease(FailedChecks) check missing from PolicyConfig")
                                want_cspec_d, want_plat, want_assur, _, _, _, _ = pchecks_map[fchk]
                                fpay = fset["payload"][3][1]
                                frun = fset["runner_id"]
                                frk = fset["signer_key"]
                                want_rel_sdig = compute_scope_digest_for_tree(
                                    scope_repo, rinfo["tree_id"], rev_r["flat_files"], rev_r["total_dirs"], fset["cspec"],
                                )
                                if (
                                    frun in revoked_runners or frk in revoked_keys
                                    or scope_repo not in runner_repos.get(frun, set())
                                    or runner_info.get(frun) != (want_plat, want_assur)
                                    or fpay[1] != rinfo["tree_id"] or fpay[2] is not None
                                    or fpay[3] != want_cspec_d or fpay[4] != want_rel_sdig or fpay[9] != 0
                                ):
                                    raise ValueError("PromoteOrFailRelease(FailedChecks) settlement tree/spec/scope/runner mismatch")
                    rinfo["status"] = new_st
            elif tag == 19:
                if scope_repo is None or scope_repo not in repos or not (isinstance(body, list) and len(body) == 2 and _is_int(body[0]) and body[0] in (0, 1) and isinstance(body[1], list)):
                    raise ValueError("SequenceOrEffect invalid repo or sub-tag")
                if body[0] == 0:
                    if len(body[1]) != 7:
                        raise ValueError("IssueSequence must have 7 fields")
                    sname, val, actor, sponsor, idem_k, rhash, cauth = body[1]
                    validate_slash_id(sname, "IssueSequence.seq_name")
                    _req_int(val, 1, M_SQL_MAX - 1, "IssueSequence.issued_value")
                    check_idem_and_req_hash(scope_repo, 19, body, actor, idem_k, rhash)
                    verify_caller_auth(scope_repo, 19, actor, sponsor, idem_k, rhash, cauth, h_clock, req_verb_bit=8, req_roles=ROLE_PERMS_RELEASE_AND_SEQ)
                    prev_v = sequences.get((scope_repo, sname), 0)
                    if val != prev_v + 1:
                        raise ValueError(f"IssueSequence non-consecutive value {val} after {prev_v}")
                    sequences[(scope_repo, sname)] = val
                else:
                    if len(body[1]) != 9:
                        raise ValueError("RecordIrreversibleEffect must have 9 fields")
                    ikey, edig, rel_19, ext_op_19, actor, sponsor, idem_k, rhash, cauth = body[1]
                    if not (isinstance(ikey, list) and len(ikey) == 4 and ikey[0] == scope_repo and _is_int(ikey[2]) and 0 <= ikey[2] <= 4):
                        raise ValueError("RecordIrreversibleEffect IrreversibleStateKey.repo_id/domain invalid")
                    validate_segment_id(ikey[0], "IrreversibleStateKey.repo_id")
                    if ikey[1] is not None:
                        validate_segment_id(ikey[1], "IrreversibleStateKey.scope_target")
                    validate_slash_id(ikey[3], "IrreversibleStateKey.state_key")
                    dig_tuple(edig)
                    if rel_19 is not None:
                        decode_fixed_ulid(rel_19)
                        if (scope_repo, rel_19) not in releases:
                            raise ValueError("RecordIrreversibleEffect references unknown release_id")
                    if ext_op_19 is not None:
                        if dig_tuple(ext_op_19)[0] != repo_hash_algs[scope_repo]:
                            raise ValueError("RecordIrreversibleEffect external_op_id HashAlg mismatch")
                    check_idem_and_req_hash(scope_repo, 19, body, actor, idem_k, rhash)
                    verify_caller_auth(scope_repo, 19, actor, sponsor, idem_k, rhash, cauth, h_clock, req_verb_bit=9, req_roles=ROLE_PERMS_RELEASE_AND_SEQ)
                    if sponsor in revoked_principals or tuple(ikey) in irreversible_states:
                        raise ValueError("duplicate IrreversibleStateKey or revoked sponsor")
                    irreversible_states[tuple(ikey)] = edig
                    if ext_op_19 is not None:
                        linked_external_ops_by_repo.setdefault(scope_repo, set()).add(dig_tuple(ext_op_19)[1])
            elif tag == 20:
                if scope_repo is None or scope_repo not in repos or not (isinstance(body, list) and len(body) == 5):
                    raise ValueError("RedactContent requires valid scope_repo and 5 fields")
                t_mids, rep_packs, ret_refs, rcode, votes = body
                _req_int(rcode, 0, 3, "RedactContent.reason_code")
                if not (isinstance(t_mids, list) and 1 <= len(t_mids) <= 256) or not (isinstance(rep_packs, list) and 1 <= len(rep_packs) <= 64) or not (isinstance(ret_refs, list) and 1 <= len(ret_refs) <= 256) or not (isinstance(votes, list) and 1 <= len(votes) <= 64):
                    raise ValueError("RedactContent bounds violation")
                need = max(1, min(2, len(live_global_admins())))
                voters = set()
                for vcmd in votes:
                    vsp, vc = check_admin_cmd(vcmd, 20, h_ep, h_clock, scope_repo, record_idem=True)
                    if not _cbor_eq(vc, [scope_repo, t_mids, rep_packs, ret_refs, rcode]):
                        raise ValueError("RedactContent vote payload mismatch")
                    voters.add(vsp)
                if len(voters) < need:
                    raise ValueError("RedactContent quorum not met")
                ret_msets: list[set[tuple[bytes, int]]] = []
                for rr in ret_refs:
                    rr_repo, rk, rr_pkind, rr_palg, rr_wdig = validate_retired_pack_ref(rr)
                    if rr_repo != scope_repo or rk not in active_packs[scope_repo]:
                        raise ValueError(f"RedactContent retiring non-active pack {rk}")
                    apm = active_packs[scope_repo][rk]
                    # MUST match widx_digest committed in CatalogedPackMeta when pack rk was originally uploaded (`PS-MUT-GC-01`)!
                    if (rr_pkind, rr_palg, rr_wdig) != (apm[4], apm[5], apm[3]):
                        raise ValueError("RedactContent RetiredPackRef widx_digest disagrees with cataloged pack metadata")
                    if (filter_repo is None or scope_repo == filter_repo) and rk in retired_stamps_by_key:
                        st_mset = retired_stamps_by_key[rk][5]
                        if len(st_mset) != apm[7]:
                            raise ValueError("RedactContent RetiredWidx entry_count mismatch")
                        ret_msets.append(st_mset)
                for pm in rep_packs:
                    parsed = register_added_pack(scope_repo, pm, h_ep, ord_idx)
                    active_packs[scope_repo][pm[0]] = pm
                    if filter_repo is None or scope_repo == filter_repo:
                        red_bytes_set = {m[1] for m in t_mids}
                        for mid, _ in parsed:
                            if mid in red_bytes_set:
                                raise ValueError("replacement pack still contains redacted target")
                for rr in ret_refs:
                    active_packs[scope_repo].pop(rr[1], None)
                if filter_repo is None or scope_repo == filter_repo:
                    cur_active_keys = set(active_packs[scope_repo].keys())
                    # Verify every RetiredWidx (kind=16) is present in cur_active_keys (or later retired pack)
                    for rr in ret_refs:
                        w_mid = rr[4][1]
                        if not any(
                            (pk in parsed_surviving_packs and (w_mid, 16) in parsed_surviving_packs[pk])
                            or (pk in retired_stamps_by_key and retired_stamps_by_key[pk][0] > ord_idx and (w_mid, 16) in retired_stamps_by_key[pk][5])
                            for pk in cur_active_keys
                        ):
                            raise ValueError("RedactContent failed to persist RetiredWidx (kind=16) in active TreePack")
                    red_bytes_set = {m[1] for m in t_mids}
                    all_retired_members = set().union(*ret_msets) if ret_msets else set()
                    ralg = repo_hash_algs[scope_repo]
                    for tm in t_mids:
                        if dig_tuple(tm)[0] != ralg:
                            raise ValueError("RedactContent target HashAlg mismatch")
                        hit_any = False
                        for (m_r, k_r) in all_retired_members:
                            if m_r == tm[1]:
                                hit_any = True
                                if k_r not in REDACTABLE_KINDS:
                                    raise ValueError(f"RedactContent forbidden on non-DataPack kind {k_r}")
                        if not hit_any:
                            raise ValueError("RedactContent target absent from retired packs")
                        # Cannot redact `.wvn/policy.cbor` of any landed revision!
                        for b_rev in all_landed_in_repo.get(scope_repo, set()):
                            p_ent = revisions[(scope_repo, b_rev)]["flat_files"].get(".wvn/policy.cbor")
                            if p_ent is not None and p_ent[0] == 0 and p_ent[1][0][1] == tm[1]:
                                raise ValueError("RedactContent forbidden on landed .wvn/policy.cbor")
                        for pk in cur_active_keys:
                            pmap_s = parsed_surviving_packs.get(pk)
                            if pmap_s is not None:
                                for (m_s, k_s) in pmap_s:
                                    if m_s == tm[1]:
                                        if k_s not in REDACTABLE_KINDS:
                                            raise ValueError(f"RedactContent forbidden on protected kind {k_s}")
                                        raise ValueError("redacted target still physically present in surviving pack")
                            elif pk in retired_stamps_by_key and retired_stamps_by_key[pk][0] > ord_idx:
                                for (m_s, k_s) in retired_stamps_by_key[pk][5]:
                                    if m_s == tm[1]:
                                        if k_s not in REDACTABLE_KINDS:
                                            raise ValueError(f"RedactContent forbidden on protected kind {k_s}")
                                        raise ValueError("redacted target still physically present in surviving pack")
                        if (
                            (scope_repo, tm[1]) in revisions
                            or (scope_repo, tm[1]) in settlements
                            or (scope_repo, tm[1]) in receipts
                        ):
                            raise ValueError("RedactContent forbidden on RevisionHeader, Settlement, or Receipt")
                    for (m_r, k_r) in all_retired_members:
                        if m_r in red_bytes_set:
                            continue
                        if not any(
                            (pk in parsed_surviving_packs and (m_r, k_r) in parsed_surviving_packs[pk])
                            or (pk in retired_stamps_by_key and retired_stamps_by_key[pk][0] > ord_idx and (m_r, k_r) in retired_stamps_by_key[pk][5])
                            for pk in cur_active_keys
                        ):
                            raise ValueError("RedactContent dropped non-redacted member from active closure")
                rset = live_redacted_by_repo.setdefault(scope_repo, set())
                for m in t_mids:
                    rset.add(m[1])
                    redacted_log.append([scope_repo, m, ord_idx])
                repo_taint_epoch[scope_repo] = repo_taint_epoch.get(scope_repo, 0) + 1
            elif tag == 21:
                if not (isinstance(body, list) and len(body) == 8):
                    raise ValueError("ModuleEvent v0.26 must have 8 fields (including idem_key)")
                m_ns, m_ver, m_key, m_pay, m_added, m_retired_refs, m_idem, m_auth = body
                validate_segment_id(m_ns, "ModuleEvent.module_ns")
                _req_int(m_ver, 0, 65_535, "ModuleEvent.schema_ver")
                validate_slash_id(m_key, "ModuleEvent.event_key")
                _req_bytes(m_pay, 0, 65_536, "ModuleEvent.payload_cbor")
                _req_utf8(m_idem, 1, 256, "ModuleEvent.idem_key")
                if not isinstance(m_added, list) or len(m_added) > 128 or not isinstance(m_retired_refs, list) or len(m_retired_refs) > 256:
                    raise ValueError("ModuleEvent pack/retirement bounds violation")
                if scope_repo is None and (m_added or m_retired_refs or m_auth is not None):
                    raise ValueError("global ModuleEvent cannot attach/retire repository packs or carry repo token auth")
                if m_pay != b"":
                    cbor_decode(m_pay)
                if m_auth is not None:
                    assert scope_repo is not None
                    if not (isinstance(m_auth, list) and len(m_auth) == 3):
                        raise ValueError("ModuleEvent.auth must be [token_chain, opened_path_rules, sig]")
                    tchain, opened_rules, msig = m_auth
                    iss_map = {k: (iid, keys[k]) for k in set().union(*(issuer_keys.values())) for iid, ks in issuer_keys.items() if k in ks}
                    tinfo = verify_token_chain_2050(
                        tchain, opened_rules, scope_repo, repo_seeds, repo_hash_algs[scope_repo],
                        iss_map, revoked_keys, revoked_issuers, revoked_principals, revoked_tokens,
                        h_clock, work_dir, required_verb_bit=10,
                        seen_presented_tokens=seen_presented_tokens,
                        principal_kind=principal_kind, principal_sponsor=principal_sponsor,
                        reserved_entity_ids=_reserved_entity_ids_now(),
                    )
                    if not (effective_roles(scope_repo, tinfo["sponsor_id"]) & ROLE_PERMS_MODULE):
                        raise ValueError("ModuleEvent token sponsor lacks role on repository")
                    if tinfo["holder_pair"] is None:
                        raise ValueError("authenticated ModuleEvent leaf token missing holder_key")
                    mod_preimage = cbor_encode([1, scope_repo, m_ns, m_ver, m_key, m_pay, m_added, m_retired_refs, m_idem])
                    pqc_verify(tinfo["holder_pair"][1], b"wvn-mod-auth-v1\x00", mod_preimage, msig, work_dir)
                    mod_ik = (scope_repo, tinfo["actor_id"], m_idem)
                    if mod_ik in idem_table:
                        raise ValueError(f"duplicate ModuleEvent idempotency key: {mod_ik}")
                    idem_table[mod_ik] = dig_tuple(domain_digest(b"wvn-req-v1\x00", mod_preimage, repo_hash_algs[scope_repo]))
                elif m_ns == "sys.packs":
                    if m_ver != 1 or m_pay != b"":
                        raise ValueError("sys.packs ConsolidatePacks requires schema_ver == 1 and empty payload_cbor")
                    mod_ik = (scope_repo, h_node, m_idem)
                    if mod_ik in idem_table:
                        raise ValueError(f"duplicate ConsolidatePacks idempotency key: {mod_ik}")
                    idem_table[mod_ik] = dig_tuple(domain_digest(b"wvn-req-v1\x00", cbor_encode([1, scope_repo, m_ns, m_key, m_idem]), 1))
                else:
                    raise ValueError("non-sys.packs ModuleEvent requires authenticated token signature")
                if scope_repo is not None:
                    ret_msets_21: list[set[tuple[bytes, int]]] = []
                    for rr in m_retired_refs:
                        rr_repo, rk, rr_pkind, rr_palg, rr_wdig = validate_retired_pack_ref(rr)
                        if m_ns != "sys.packs" or rr_repo != scope_repo or rk not in active_packs[scope_repo]:
                            raise ValueError("only sys.packs ConsolidatePacks may retire active packs")
                        apm = active_packs[scope_repo][rk]
                        if (rr_pkind, rr_palg, rr_wdig) != (apm[4], apm[5], apm[3]):
                            raise ValueError("ConsolidatePacks RetiredPackRef widx_digest disagrees with cataloged pack metadata")
                        if (filter_repo is None or scope_repo == filter_repo) and rk in retired_stamps_by_key:
                            st_mset = retired_stamps_by_key[rk][5]
                            if len(st_mset) != apm[7]:
                                raise ValueError("ConsolidatePacks RetiredWidx entry_count mismatch")
                            ret_msets_21.append(st_mset)
                    for pm in m_added:
                        register_added_pack(scope_repo, pm, h_ep, ord_idx)
                        active_packs[scope_repo][pm[0]] = pm
                    for rr in m_retired_refs:
                        active_packs[scope_repo].pop(rr[1], None)
                    if (filter_repo is None or scope_repo == filter_repo) and m_retired_refs:
                        cur_active_keys = set(active_packs[scope_repo].keys())
                        for rr in m_retired_refs:
                            w_mid = rr[4][1]
                            if not any(
                                (pk in parsed_surviving_packs and (w_mid, 16) in parsed_surviving_packs[pk])
                                or (pk in retired_stamps_by_key and retired_stamps_by_key[pk][0] > ord_idx and (w_mid, 16) in retired_stamps_by_key[pk][5])
                                for pk in cur_active_keys
                            ):
                                raise ValueError("ConsolidatePacks failed to persist RetiredWidx (kind=16) in active TreePack")
                        red_now = live_redacted_by_repo.get(scope_repo, set())
                        for (m_r, k_r) in set().union(*ret_msets_21):
                            if m_r in red_now:
                                continue
                            if not any(
                                (pk in parsed_surviving_packs and (m_r, k_r) in parsed_surviving_packs[pk])
                                or (pk in retired_stamps_by_key and retired_stamps_by_key[pk][0] > ord_idx and (m_r, k_r) in retired_stamps_by_key[pk][5])
                                for pk in cur_active_keys
                            ):
                                raise ValueError("ConsolidatePacks dropped live non-redacted member")

        for lg_done in groups_landed_in_frame:
            landed_co_land_groups.add(lg_done)
        if not live_global_admins():
            raise ValueError("frame left 0 live GlobalAdmins")
        tot_active_p = sum(len(pm) for pm in active_packs.values())
        if (
            tot_active_p > MAX_BUNDLE_META_CAPACITY
            or len(redacted_log) > MAX_BUNDLE_META_CAPACITY
            or len(retired_refs_log) > MAX_BUNDLE_META_CAPACITY
        ):
            raise ValueError("ERR_BUNDLE_META_CAPACITY_EXCEEDED: BundleMetaPage column exceeds 2^32 rows")
        if filter_repo is None:
            # Pre-append all-filter greedy BundleMetaPage preflight (`InventoryPlan.allScopes` / `InventoryCut.admitted`):
            all_pm_now = sorted([pm for pmap in active_packs.values() for pm in pmap.values()], key=lambda pm: pm[0])
            full_sig = (len(all_pm_now), len(redacted_log), len(retired_refs_log))
            if cached_bundle_plan_counts.get(("full",)) != full_sig or any(e_s[1] in (10, 14, 20, 21) for e_s in disclosed_entries):
                plan_greedy_bundle_meta_pages(all_pm_now, redacted_log, retired_refs_log)
                cached_bundle_plan_counts[("full",)] = full_sig
            for r_chk in sorted(repos):
                r_pm = [pm for pm in active_packs.get(r_chk, {}).values()]
                r_red = [rd for rd in redacted_log if rd[0] == r_chk]
                r_rrf = [rf for rf in retired_refs_log if rf[0] == r_chk]
                r_sig = (len(r_pm), len(r_red), len(r_rrf))
                if cached_bundle_plan_counts.get(("repo", r_chk)) != r_sig or any(e_s[0] == r_chk and e_s[1] in (10, 14, 20, 21) for e_s in disclosed_entries):
                    r_pm.sort(key=lambda pm: pm[0])
                    plan_greedy_bundle_meta_pages(r_pm, r_red, r_rrf)
                    cached_bundle_plan_counts[("repo", r_chk)] = r_sig
        prev_big_jump = dt > MAX_CONSECUTIVE_UNSIGNED_JUMP_MS
        prev_withheld_count = withheld_count
        frame_digests.append(fdig)
        prev_fdig = fdig
        prev_clock = h_clock

    if expected_tip_digest is not None and prev_fdig != expected_tip_digest:
        raise ValueError("store tip_frame_digest mismatch (possible raw-store tail truncation!)")

    expected_surviving_keys: set[str] = set()
    expected_active_pmetas: list[list] = []
    for r, pmap in active_packs.items():
        if filter_repo is None or r == filter_repo:
            expected_surviving_keys |= set(pmap.keys())
            expected_active_pmetas.extend(pmap.values())
    expected_active_pmetas.sort(key=lambda pm: pm[0])
    if exact_pack_set:
        if set(pack_bytes_by_key.keys()) != expected_surviving_keys:
            raise ValueError("physical surviving pack set disagrees with folded active_packs(L)")
    else:
        if not expected_surviving_keys.issubset(set(pack_bytes_by_key.keys())):
            raise ValueError("active pack missing from on-disk PackStore directory")

    return {
        "journal_len": len(filtered_frames),
        "tip_frame_digest": prev_fdig,
        "branch_tips": branch_tips,
        "changes": {k: {"status": v["status"], "heads": list(v["heads"])} for k, v in changes.items()},
        "releases": {k: v["status"] for k, v in releases.items()},
        "active_pack_metas": expected_active_pmetas,
        "redacted": redacted_log,
        "retired_refs": retired_refs_log,
        "keys": keys,
        "principal_keys": principal_keys,
        "roles": roles,
        "revoked_keys": revoked_keys,
        "revoked_principals": revoked_principals,
    }


# ============================================================================
# 8. Streamed `WVNBNDL1` PortableBundle Codec & Standalone CLI Readers
# ============================================================================

BUNDLE_MAGIC = b"WVNBNDL1"


def _cbor_uint_hdr_len(n: int) -> int:
    if n < 24:
        return 1
    if n < 256:
        return 2
    if n < 65_536:
        return 3
    if n < (1 << 32):
        return 5
    return 9


def plan_greedy_bundle_meta_pages(
    pmetas_sorted: list[list],
    reds_ordered: list[list],
    rrefs_ordered: list[list],
) -> list[bytes]:
    """Exact greedy column-order BundleMetaPage partition (`InventoryPlan.measured`, `<= 16 MiB`, `1..65,536` pages)."""
    np, nr, nrf = len(pmetas_sorted), len(reds_ordered), len(rrefs_ordered)
    if np == 0 and nr == 0 and nrf == 0:
        return [cbor_encode([1, 0, [], [], []])]
    enc_p = [cbor_encode(x) for x in pmetas_sorted]
    enc_r = [cbor_encode(x) for x in reds_ordered]
    enc_rf = [cbor_encode(x) for x in rrefs_ordered]
    ps_p = [0]
    for b in enc_p:
        ps_p.append(ps_p[-1] + len(b))
    ps_r = [0]
    for b in enc_r:
        ps_r.append(ps_r[-1] + len(b))
    ps_rf = [0]
    for b in enc_rf:
        ps_rf.append(ps_rf[-1] + len(b))

    def _page_len(pidx: int, ip: int, kp: int, ir: int, kr: int, irf: int, krf: int) -> int:
        return (
            2
            + _cbor_uint_hdr_len(pidx)
            + _cbor_uint_hdr_len(kp) + (ps_p[ip + kp] - ps_p[ip])
            + _cbor_uint_hdr_len(kr) + (ps_r[ir + kr] - ps_r[ir])
            + _cbor_uint_hdr_len(krf) + (ps_rf[irf + krf] - ps_rf[irf])
        )

    def _max_take(total_rem: int, fit_fn: Any) -> int:
        hi_lim = min(MAX_BUNDLE_META_PAGE_ROWS, total_rem)
        if hi_lim == 0 or fit_fn(hi_lim):
            return hi_lim
        lo_b, hi_b = 0, hi_lim
        while lo_b < hi_b:
            mid = (lo_b + hi_b + 1) // 2
            if fit_fn(mid):
                lo_b = mid
            else:
                hi_b = mid - 1
        return lo_b

    pages: list[bytes] = []
    ip = ir = irf = 0
    pidx = 0
    while ip < np or ir < nr or irf < nrf:
        if pidx >= 65_536:
            raise ValueError("ERR_BUNDLE_META_CAPACITY_EXCEEDED: inventory exceeds 65,536 BundleMetaPages")
        kp = _max_take(np - ip, lambda k: _page_len(pidx, ip, k, ir, 0, irf, 0) <= MAX_BUNDLE_META_PAGE_BYTES)
        kr = _max_take(nr - ir, lambda k: _page_len(pidx, ip, kp, ir, k, irf, 0) <= MAX_BUNDLE_META_PAGE_BYTES)
        krf = _max_take(nrf - irf, lambda k: _page_len(pidx, ip, kp, ir, kr, irf, k) <= MAX_BUNDLE_META_PAGE_BYTES)
        if kp == 0 and kr == 0 and krf == 0:
            raise ValueError("ERR_BUNDLE_META_CAPACITY_EXCEEDED: row exceeds 16 MiB BundleMetaPage cap")
        pc = cbor_encode([1, pidx, pmetas_sorted[ip : ip + kp], reds_ordered[ir : ir + kr], rrefs_ordered[irf : irf + krf]])
        assert len(pc) <= MAX_BUNDLE_META_PAGE_BYTES
        pages.append(pc)
        ip += kp
        ir += kr
        irf += krf
        pidx += 1
    return pages


def export_portable_bundle(
    frames: list[dict[str, Any]],
    active_pack_metas: list[list],
    pack_bytes: dict[str, bytes],
    redacted: list[list],
    filter_repo: str | None,
    signer: PqcKeypair,
    work_dir: Path,
    retired_refs: list[list] | None = None,
) -> tuple[list, list[bytes], list[list], dict[str, bytes]]:
    all_rrefs = list(retired_refs or [])
    if filter_repo is not None:
        pmetas = [pm for pm in active_pack_metas if pm[1] == filter_repo]
        reds = [r for r in redacted if r[0] == filter_repo]
        rrefs = [rr for rr in all_rrefs if rr[0] == filter_repo]
    else:
        pmetas = list(active_pack_metas)
        reds = list(redacted)
        rrefs = all_rrefs
    pmetas.sort(key=lambda pm: pm[0])
    pbytes = {pm[0]: pack_bytes[pm[0]] for pm in pmetas}
    pages_cbor = plan_greedy_bundle_meta_pages(pmetas, reds, rrefs)
    page_digs = [domain_digest(b"wvn-bundle-page-v1\x00", pc, 1) for pc in pages_cbor]
    manifest_cbor = cbor_encode([
        1, encode_fixed_ulid(1, 9001), filter_repo, frames[-1]["hdr"][5],
        len(frames), frames[-1]["fdig"], len(pmetas), len(reds), len(rrefs), page_digs,
    ])
    signed_manifest = [manifest_cbor, signer.key_id, signer.sign(b"wvn-bundle-v1\x00", manifest_cbor, work_dir)]
    filtered_frames = []
    for f in frames:
        slots = [
            [0, e] if (filter_repo is None or e[0] in (None, filter_repo))
            else [1, [f["scope_tags"][i], f["body_digests"][i]]]
            for i, e in enumerate(f["entries"])
        ]
        f_obj = [f["hdr_cbor"], f["writer_key_id"], f["writer_sig"], slots]
        if len(cbor_encode(f_obj)) > MAX_JOURNAL_FRAME_BYTES:
            raise ValueError("ERR_JOURNAL_FRAME_TOO_LARGE: filtered SignedJournalFrame exceeds 16 MiB cap")
        filtered_frames.append(f_obj)
    return signed_manifest, pages_cbor, filtered_frames, pbytes


def serialize_portable_bundle_stream(
    signed_manifest: list,
    meta_pages: list[bytes],
    filtered_frames: list[list],
    pack_bytes: dict[str, bytes],
) -> bytes:
    out = bytearray(BUNDLE_MAGIC)
    sm_cbor = cbor_encode(signed_manifest)
    out.extend(struct.pack(">I", len(sm_cbor)))
    out.extend(sm_cbor)
    for pg in meta_pages:
        if len(pg) > MAX_BUNDLE_META_PAGE_BYTES:
            raise ValueError("BundleMetaPage exceeds 20 MiB cap")
        out.extend(struct.pack(">I", len(pg)))
        out.extend(pg)
    for fr in filtered_frames:
        fcbor = cbor_encode(fr)
        if len(fcbor) > MAX_JOURNAL_FRAME_BYTES:
            raise ValueError("ERR_JOURNAL_FRAME_TOO_LARGE: filtered SignedJournalFrame exceeds 16 MiB cap")
        out.extend(struct.pack(">I", len(fcbor)))
        out.extend(fcbor)
    for pkey in sorted(pack_bytes.keys()):
        kb = pkey.encode("utf-8")
        pb = pack_bytes[pkey]
        out.extend(struct.pack(">I", len(kb)))
        out.extend(kb)
        out.extend(struct.pack(">Q", len(pb)))
        out.extend(pb)
    return bytes(out)


def parse_portable_bundle_stream(raw: bytes) -> tuple[list, list[bytes], list[list], dict[str, bytes]]:
    if len(raw) < 12 or raw[:8] != BUNDLE_MAGIC:
        raise ValueError("invalid WVNBNDL1 magic")
    pos = 8

    def read_u32_chunk() -> bytes:
        nonlocal pos
        if pos + 4 > len(raw):
            raise ValueError("truncated WVNBNDL1 u32 length")
        n = struct.unpack(">I", raw[pos : pos + 4])[0]
        pos += 4
        if pos + n > len(raw):
            raise ValueError("truncated WVNBNDL1 chunk")
        b = raw[pos : pos + n]
        pos += n
        return b

    sm = cbor_decode(read_u32_chunk())
    man = cbor_decode(sm[0])
    page_cnt = len(man[9])
    jlen = man[4]
    tot_packs = man[6]
    pages = [read_u32_chunk() for _ in range(page_cnt)]
    frames = [cbor_decode(read_u32_chunk()) for _ in range(jlen)]
    packs: dict[str, bytes] = {}
    for _ in range(tot_packs):
        pkey = read_u32_chunk().decode("utf-8")
        if pos + 8 > len(raw):
            raise ValueError("truncated WVNBNDL1 pack length")
        plen = struct.unpack(">Q", raw[pos : pos + 8])[0]
        pos += 8
        if pos + plen > len(raw) or pkey in packs:
            raise ValueError("truncated or duplicate WVNBNDL1 pack")
        packs[pkey] = raw[pos : pos + plen]
        pos += plen
    if pos != len(raw):
        raise ValueError("trailing bytes after WVNBNDL1 stream")
    return sm, pages, frames, packs


def verify_portable_bundle_2050(
    genesis_anchor: list,
    signed_manifest: list,
    meta_pages: list[bytes],
    filtered_frames: list[list],
    pack_bytes: dict[str, bytes],
    work_dir: Path,
) -> dict[str, Any]:
    man_cbor, signer_kid, sig = signed_manifest
    man = cbor_decode(man_cbor)
    if not (isinstance(man, list) and len(man) == 10):
        raise ValueError("PortableBundleManifest must have 10 fields")
    mv, bid, filter_repo, exported_at_ms, jlen, tip_dig, total_packs, total_reds, total_rrefs, page_digs = man
    decode_fixed_ulid(bid)
    _req_int(mv, 1, 1, "PortableBundleManifest.version")
    _req_int(exported_at_ms, 0, M_SQL_MAX - 1, "PortableBundleManifest.exported_at_ms")
    _req_int(jlen, 1, MAX_ORDINAL_EXCLUSIVE, "PortableBundleManifest.journal_len")
    _req_int(total_packs, 0, MAX_BUNDLE_META_CAPACITY, "PortableBundleManifest.total_packs")
    _req_int(total_reds, 0, MAX_BUNDLE_META_CAPACITY, "PortableBundleManifest.total_redactions")
    _req_int(total_rrefs, 0, MAX_BUNDLE_META_CAPACITY, "PortableBundleManifest.total_retired_refs")
    if jlen != len(filtered_frames) or not isinstance(page_digs, list) or len(page_digs) != len(meta_pages):
        raise ValueError("PortableBundleManifest length mismatch")
    all_pmetas = []
    all_reds = []
    all_rrefs = []
    for idx, pcbor in enumerate(meta_pages):
        if len(pcbor) > MAX_BUNDLE_META_PAGE_BYTES:
            raise ValueError("BundleMetaPage exceeds 16 MiB cap")
        palg = dig_tuple(page_digs[idx])[0]
        if domain_digest(b"wvn-bundle-page-v1\x00", pcbor, palg) != page_digs[idx]:
            raise ValueError("BundleMetaPage digest mismatch")
        pg = cbor_decode(pcbor)
        if (
            not isinstance(pg, list) or len(pg) != 5
            or not _is_int(pg[0]) or pg[0] != 1 or not _is_int(pg[1]) or pg[1] != idx
            or not isinstance(pg[2], list) or len(pg[2]) > MAX_BUNDLE_META_PAGE_ROWS
            or not isinstance(pg[3], list) or len(pg[3]) > MAX_BUNDLE_META_PAGE_ROWS
            or not isinstance(pg[4], list) or len(pg[4]) > MAX_BUNDLE_META_PAGE_ROWS
        ):
            raise ValueError("BundleMetaPage header or 65,536-row stride mismatch")
        all_pmetas.extend(pg[2])
        all_reds.extend(pg[3])
        all_rrefs.extend(pg[4])
    if len(all_pmetas) != total_packs or len(all_reds) != total_reds or len(all_rrefs) != total_rrefs:
        raise ValueError("BundleMetaPage count mismatch")
    seen_bp_keys: set[str] = set()
    for pm in all_pmetas:
        if pm[0] in seen_bp_keys:
            raise ValueError("duplicate active pack key in BundleMetaPage")
        seen_bp_keys.add(pm[0])
        if filter_repo is not None and (pm[1] != filter_repo or not pm[0].startswith(f"packs/{filter_repo}/")):
            raise ValueError("BundleMetaPage active pack discloses foreign repository")
    for rr in all_rrefs:
        if rr[1] in seen_bp_keys:
            raise ValueError("duplicate/overlapping retired pack key in BundleMetaPage")
        seen_bp_keys.add(rr[1])
        if filter_repo is not None and (rr[0] != filter_repo or not rr[1].startswith(f"packs/{filter_repo}/")):
            raise ValueError("BundleMetaPage RetiredPackRef discloses foreign repository")
    for r_ent in all_reds:
        if not (isinstance(r_ent, list) and len(r_ent) == 3 and _is_int(r_ent[2]) and 0 <= r_ent[2] < jlen):
            raise ValueError("BundleMetaPage redacted_digests ordinal out of exported prefix")
        if filter_repo is not None and r_ent[0] != filter_repo:
            raise ValueError("BundleMetaPage redacted_digests discloses foreign repository")
    if set(pack_bytes.keys()) != {pm[0] for pm in all_pmetas}:
        raise ValueError("bundle pack set mismatch")

    res = verify_history_2050(
        genesis_anchor, filtered_frames, pack_bytes, filter_repo, work_dir,
        expected_tip_digest=tip_dig, exact_pack_set=True,
    )
    if res["active_pack_metas"] != all_pmetas or res["redacted"] != all_reds or res["retired_refs"] != all_rrefs:
        raise ValueError("PortableBundle active packs, redaction, or retired_refs inventory mismatch")
    if meta_pages != plan_greedy_bundle_meta_pages(all_pmetas, all_reds, all_rrefs):
        raise ValueError("BundleMetaPage layout violates canonical greedy column-order partition")

    sk = dig_tuple(signer_kid)
    if sk in res["revoked_keys"] or sk not in res["keys"]:
        raise ValueError("bundle manifest signer key unknown or revoked")
    owner = next((pid for pid, kset in res["principal_keys"].items() if sk in kset), None)
    if owner is None or owner in res["revoked_principals"]:
        raise ValueError("bundle manifest signer is not a live Principal")
    is_ga = 0 in res["roles"].get((None, owner), set())
    is_ra = filter_repo is not None and 1 in res["roles"].get((filter_repo, owner), set())
    if not (is_ga or is_ra):
        raise ValueError("bundle manifest signer lacks GlobalAdmin/RepoAdmin role")
    pqc_verify(res["keys"][sk], b"wvn-bundle-v1\x00", man_cbor, sig, work_dir)
    return res


def _digest_from_hex(hex_str: str) -> list:
    raw = bytes.fromhex(hex_str)
    alg = {32: 1, 48: 2, 64: 3}.get(len(raw))
    if alg is None:
        raise ValueError(f"unsupported digest hex byte length {len(raw)}")
    return [alg, raw]


def verify_store_directory_2050(store_dir: Path, genesis_hex: str, expect_tip_hex: str | None = None) -> dict[str, Any]:
    g_anchor = _digest_from_hex(genesis_hex)
    exp_tip = _digest_from_hex(expect_tip_hex) if expect_tip_hex else None
    jdir = store_dir / "journal"
    ordinals = sorted(int(p.stem) for p in jdir.glob("*.cbor"))
    if not ordinals or ordinals != list(range(len(ordinals))):
        raise ValueError("non-contiguous or empty journal/<ordinal>.cbor directory")
    ff = []
    for i in ordinals:
        hdr_cbor, wkid, wsig, entries = cbor_decode((jdir / f"{i}.cbor").read_bytes())
        ff.append([hdr_cbor, wkid, wsig, [[0, e] for e in entries]])
    packs: dict[str, bytes] = {}
    pdir = store_dir / "packs"
    if pdir.exists():
        for p in pdir.rglob("*"):
            if p.is_file() and p.suffix in (".wtpack", ".wdpack"):
                rel = p.relative_to(store_dir).as_posix()
                parts = rel.split("/")
                # Normalize LocalPackStore `packs/<hi>/<lo>/{trees,data}/<file>` to logical `packs/<repo_id>/{trees,data}/<file>`
                if len(parts) == 5 and parts[0] == "packs" and parts[3] in ("trees", "data"):
                    dec_repo = decode_nibble_pair(parts[1], parts[2])
                    if dec_repo is not None:
                        rel = f"packs/{dec_repo}/{parts[3]}/{parts[4]}"
                if rel in packs:
                    raise ValueError(f"duplicate logical pack key on disk: {rel}")
                packs[rel] = p.read_bytes()
    with tempfile.TemporaryDirectory() as td:
        return verify_history_2050(
            g_anchor, ff, packs, None, Path(td),
            expected_tip_digest=exp_tip, exact_pack_set=False,
        )


def verify_bundle_file_2050(bundle_path: Path, genesis_hex: str, expect_tip_hex: str | None = None) -> dict[str, Any]:
    g_anchor = _digest_from_hex(genesis_hex)
    sm, pages, ff, packs = parse_portable_bundle_stream(bundle_path.read_bytes())
    with tempfile.TemporaryDirectory() as td:
        res = verify_portable_bundle_2050(g_anchor, sm, pages, ff, packs, Path(td))
    if expect_tip_hex is not None and res["tip_frame_digest"] != _digest_from_hex(expect_tip_hex):
        raise ValueError("bundle tip_frame_digest disagrees with --expect-tip")
    return res


# ============================================================================
# 9. Canonical v0.25 Reference Dataset & Full Positive + Adversarial Suite
# ============================================================================

def make_salted_prose(label: bytes, goal: str, criteria: list[str], decisions: list[list[str]], constraints: list[str]) -> bytes:
    salt = blake3_xof(b"wvn-erase-salt-vec-v1\x00" + label, 32)
    return cbor_encode([1, salt, goal, criteria, decisions, constraints])


def make_salted_text(label: bytes, text: str) -> bytes:
    salt = blake3_xof(b"wvn-erase-salt-vec-v1\x00" + label, 32)
    return cbor_encode([1, salt, text])


def make_salted_bytes(label: bytes, payload: bytes) -> bytes:
    salt = blake3_xof(b"wvn-erase-salt-vec-v1\x00" + label, 32)
    return cbor_encode([1, salt, payload])


def make_salted_env_map(label: bytes, pairs: list[tuple[str, str]]) -> bytes:
    salt = blake3_xof(b"wvn-erase-salt-vec-v1\x00" + label, 32)
    return cbor_encode([1, salt, CborMap(pairs)])


def generate_and_verify_all(dump_json: Path | None = None, export_dir: Path | None = None) -> dict[str, Any]:
    with tempfile.TemporaryDirectory() as td:
        wdir = Path(td)
        alice_slh = PqcKeypair(2, b"alice_root", wdir)           # SLH-DSA-SHAKE-256s GlobalAdmin
        iss_slh = PqcKeypair(2, b"issuer_main", wdir)            # SLH-DSA-SHAKE-256s TokenIssuer
        node1_mldsa = PqcKeypair(1, b"node_primary_mldsa", wdir) # ML-DSA-87 WriterNode 1
        node2_mldsa = PqcKeypair(1, b"node_standby_mldsa", wdir) # ML-DSA-87 WriterNode 2
        bob_slh = PqcKeypair(2, b"bob_initial_slh", wdir)        # SLH-DSA-SHAKE-256s Lead initial
        bob_mldsa = PqcKeypair(1, b"bob_rotated_mldsa", wdir)    # ML-DSA-87 Lead rotated
        agt_mldsa = PqcKeypair(1, b"agent_rev_holder", wdir)     # ML-DSA-87 Delegated Agent holder
        sub_mldsa = PqcKeypair(1, b"sub_agent_holder", wdir)     # ML-DSA-87 Sub-agent holder
        run_mldsa = PqcKeypair(1, b"runner_1_mldsa", wdir)       # ML-DSA-87 Runner initial
        run2_mldsa = PqcKeypair(1, b"runner_1_rot_mldsa", wdir)  # ML-DSA-87 Runner rotated

        iss_owner_map = {dig_tuple(iss_slh.key_id): "iss_main"}
        seq_ctr = 0

        def next_pack_ulid(ep: int = 1) -> str:
            nonlocal seq_ctr
            seq_ctr += 1
            return encode_pack_ulid(ep, seq_ctr)

        def sign_op(kp: PqcKeypair, epoch: int, sponsor: str, idem: str, iat: int, exp: int, tag: int, body: list) -> list:
            cmd = [1, epoch, sponsor, idem, iat, exp, [tag, body]]
            cbor = cbor_encode(cmd)
            return [cbor, kp.key_id, kp.sign(b"wvn-op-sign-v1\x00", cbor, wdir)]

        def req_hash_entry(srepo: str, tag: int, body_without_auth: list, alg: int = 1) -> list:
            pre = logged_request_preimage(srepo, tag, body_without_auth)
            return domain_digest(b"wvn-req-v1\x00", cbor_encode(pre), alg)

        def sign_direct_cauth(kp: PqcKeypair, srepo: str, tag: int, actor: str, idem: str, rhash: list) -> list:
            pre = cbor_encode([1, srepo, tag, actor, actor, idem, rhash])
            return [0, [kp.key_id, kp.sign(b"wvn-caller-auth-v1\x00", pre, wdir)]]

        def sign_token_cauth(
            tchain: list, opened_rules: list, holder_kp: PqcKeypair,
            srepo: str, tag: int, actor: str, sponsor: str, idem: str, rhash: list,
        ) -> list:
            pre = cbor_encode([1, srepo, tag, actor, sponsor, idem, rhash])
            return [1, [tchain, opened_rules, holder_kp.sign(b"wvn-caller-auth-v1\x00", pre, wdir)]]

        # 1. FastCDC 1 MiB masks benchmark (16 MiB) + pinned 300,000-B 2-chunk vector (kinds 2 & 4!)
        stream_16m = b"".join(hashlib.blake2b(b"fastcdc-16m-" + i.to_bytes(4, "little"), digest_size=64).digest() for i in range(262144))
        cuts_16m = fastcdc_cut(stream_16m)
        avg_kib = (len(stream_16m) / len(cuts_16m)) / 1024.0
        assert 950.0 <= avg_kib <= 1250.0
        buf_300k = b"".join(blake3_xof(b"wvn-cdc-vec-8-" + j.to_bytes(4, "little"), 1024) for j in range(300))[:300_000]
        cuts_300k = fastcdc_cut(buf_300k)
        assert cuts_300k == [(0, 294_263), (294_263, 300_000)]
        c0, c1 = buf_300k[:294_263], buf_300k[294_263:]
        whole_300k_id = digest_obj(buf_300k, 1)
        c0_id, c1_id = digest_obj(c0, 1), digest_obj(c1, 1)
        manifest_cbor = cbor_encode([1, whole_300k_id, 300_000, [[c0_id, len(c0)], [c1_id, len(c1)]]])
        manifest_id = domain_digest(b"wvn-chunk-manifest-v1\x00", manifest_cbor, 1)

        # 2. CheckSpec (11), EnvFingerprint (12), and Populated PolicyConfig (13) stored BOTH in .wvn/policy.cbor AND .widx kind=13!
        cspec_compile_cbor = cbor_encode([1, "rust:compile", ["cargo", "check"], True, False, False, True, CborMap([]), ["**/*.rs"], None, 0])
        cspec_compile_id = domain_digest(b"wvn-check-spec-v1\x00", cspec_compile_cbor, 1)
        cspec_rel_cbor = cbor_encode([1, "release:mobile", ["cargo", "build", "--release"], False, False, False, False, CborMap([]), [], None, 0])
        cspec_rel_id = domain_digest(b"wvn-check-spec-v1\x00", cspec_rel_cbor, 1)
        cspec_smoke_cbor = cbor_encode([1, "smoke:boot", ["cargo", "test", "--test", "smoke"], True, False, False, True, CborMap([]), ["**/*.rs"], 1, 0])
        cspec_smoke_id = domain_digest(b"wvn-check-spec-v1\x00", cspec_smoke_cbor, 1)

        raw_env_map = make_salted_env_map(b"env_map_acme_1", [("WVN_CANDIDATE_DIR", "$WVN_RUN_DIR/work")])
        blob_env_map_id = digest_obj(raw_env_map, 1)

        env_fp_cbor = cbor_encode([
            1, ["cargo", "check"], blob_env_map_id,
            digest_obj(b"rustc-1.92.0", 1), digest_obj(b"sandbox-linux-v1", 1), [],
        ])
        env_fp_id = domain_digest(b"wvn-env-fp-v1\x00", env_fp_cbor, 1)
        env_fp_rel_cbor = cbor_encode([
            1, ["cargo", "build", "--release"], blob_env_map_id,
            digest_obj(b"rustc-1.92.0", 1), digest_obj(b"sandbox-linux-v1", 1), [],
        ])
        env_fp_rel_id = domain_digest(b"wvn-env-fp-v1\x00", env_fp_rel_cbor, 1)
        env_fp_smk_cbor = cbor_encode([
            1, ["cargo", "test", "--test", "smoke"], blob_env_map_id,
            digest_obj(b"rustc-1.92.0", 1), digest_obj(b"sandbox-linux-v1", 1), [],
        ])
        env_fp_smk_id = domain_digest(b"wvn-env-fp-v1\x00", env_fp_smk_cbor, 1)

        policy_cbor = cbor_encode([
            1, [0], 1, [], [],
            CborMap([
                ("release:mobile", [cspec_rel_id, "linux", 1, ["default"], [env_fp_rel_id], None, None]),
                ("rust:compile", [cspec_compile_id, "linux", 1, ["default"], [env_fp_id], None, None]),
                ("smoke:boot", [cspec_smoke_id, "linux", 1, ["default"], [env_fp_smk_id], None, 1]),
            ]),
            CborMap([]),
            CborMap([("main", [True, True, 8, 4, 1, [0, 1, 2], True, True, ["rust:compile"], ["rust:compile"], ["ast:markdown_docs_only"]])]),
            CborMap([("ios", [["main"], "release:mobile", ["smoke:boot"], 0])]), [], [],
        ])
        policy_id = domain_digest(b"wvn-policy-v1\x00", policy_cbor, 1)
        blob_policy_id = digest_obj(policy_cbor, 1)

        # 3. Content & TreePacks for "acme" and "payroll" exercising ALL 16 .widx kinds (1..16)
        #    AND all 3 WVNPACK1 FrameFlags (0x00 raw, 0x01 zstd, 0x03 zstd + RawDict0 kind 5)!
        raw_main = b"fn main() {}\n"
        blob_main_id = digest_obj(raw_main, 1)
        raw_desc = make_salted_text(b"desc_acme_1", "init main.rs, lib.rs, .wvn/policy.cbor, and 300k asset")
        blob_desc_id = digest_obj(raw_desc, 1)
        prose1_cbor = make_salted_prose(
            b"prose_acme_1",
            "Initialize Acme entry point and branch policy",
            ["cargo check exits 0"],
            [["layout", ".wvn/policy.cbor + main.rs + lib.rs + chunked asset.bin", "exercises kinds 1..16"]],
            ["zero external deps"],
        )
        blob_prose1_id = digest_obj(prose1_cbor, 1)
        raw_dict0 = (b"pub fn service_handler(ctx: &Context) -> Result<(), Error> { Ok(()) }\n") * 20
        dict0_id = digest_obj(raw_dict0, 1)
        raw_lib = (b"pub fn service_handler(ctx: &Context) -> Result<(), Error> { Ok(()) }\n") * 40
        blob_lib_id = digest_obj(raw_lib, 1)
        raw_diag_neg = make_salted_text(b"diag_neg_1", "error: missing main.rs entry point in candidate root\n")
        blob_diag_neg_id = digest_obj(raw_diag_neg, 1)
        raw_secret = make_salted_bytes(b"trace_secret_1", b"ACCIDENTAL_SECRET_TRACE_PAYLOAD\n")
        blob_secret_id = digest_obj(raw_secret, 1)

        dp1_members: list[Any] = [
            (blob_policy_id, 3, policy_cbor, 0x00, None),
            (blob_env_map_id, 3, raw_env_map, 0x00, None),
            (blob_main_id, 3, raw_main, 0x00, None),
            (blob_desc_id, 3, raw_desc, 0x00, None),
            (blob_prose1_id, 3, prose1_cbor, 0x00, None),
            (blob_diag_neg_id, 3, raw_diag_neg, 0x00, None),
            (dict0_id, 5, raw_dict0, 0x00, None),             # kind = 5 RawDict0!
            (blob_lib_id, 3, raw_lib, 0x03, dict0_id),        # flags = 0x03 ZstdWithDict!
            (c0_id, 4, c0, 0x00, None),                       # kind = 4 FastCDCChunk 0!
            (c1_id, 4, c1, 0x00, None),                       # kind = 4 FastCDCChunk 1!
            (blob_secret_id, 3, raw_secret, 0x00, None),      # redacted at Frame 14!
        ]
        dp1_bytes, _, dp1_meta = build_pack("acme", 2, next_pack_ulid(1), dp1_members)
        dp1_ref, dp1_raw_widx = extract_retired_pack_ref(dp1_bytes, dp1_meta)
        dp2_members = [m for m in dp1_members if m[0] != blob_secret_id]
        dp2_bytes, dp2_footer, dp2_meta = build_pack("acme", 2, next_pack_ulid(1), dp2_members)
        # TreePack carrying kind = 16 RetiredWidx for dp1 at Frame 14!
        tp_ret1_bytes, _, tp_ret1_meta = build_pack("acme", 1, next_pack_ulid(1), [
            (dp1_meta[3], 16, dp1_raw_widx, 0x00, None),
        ])

        empty_tree_cbor = cbor_encode([1, False, False, []])
        empty_tree_id = domain_digest(b"wvn-tree-v1\x00", empty_tree_cbor, 1)
        wvn_dir_cbor = cbor_encode([
            1, False, False, [
                ["policy.cbor", [0, [blob_policy_id, blob_policy_id, False, False, len(policy_cbor)]]],
            ],
        ])
        wvn_dir_id = domain_digest(b"wvn-tree-v1\x00", wvn_dir_cbor, 1)
        tree1_cbor = cbor_encode([
            1, False, False, [
                [".wvn", [2, [wvn_dir_id, False, False]]],
                ["asset.bin", [0, [whole_300k_id, manifest_id, True, False, 300_000]]],
                ["lib.rs", [0, [blob_lib_id, blob_lib_id, False, False, len(raw_lib)]]],
                ["main.rs", [0, [blob_main_id, blob_main_id, False, False, len(raw_main)]]],
            ],
        ])
        tree1_id = domain_digest(b"wvn-tree-v1\x00", tree1_cbor, 1)
        intent1_obj = [1, blob_prose1_id, [["wvn", "app-1"]], blob_secret_id]
        intent1_cbor = cbor_encode(intent1_obj)
        intent1_id = domain_digest(b"wvn-intent-v1\x00", intent1_cbor, 1)

        fcp0_cbor = cbor_encode([
            1, 0, CborMap([
                (".wvn/policy.cbor", [0, [blob_policy_id, blob_policy_id, False, False, len(policy_cbor), None, None]]),
                ("asset.bin", [0, [whole_300k_id, manifest_id, True, False, 300_000, None, None]]),
                ("lib.rs", [0, [blob_lib_id, blob_lib_id, False, False, len(raw_lib), None, None]]),
                ("main.rs", [0, [blob_main_id, blob_main_id, False, False, len(raw_main), None, None]]),
            ]),
        ])
        fcp0_id = domain_digest(b"wvn-fc-page-v1\x00", fcp0_cbor, 1)
        fcset_acme = [1, [fcp0_id]]

        # Author on acme is usr_bob (Lead), approved at Frame 5 by usr_alice (GlobalAdmin, independent sponsor & BootstrapPolicy owner!)
        rev1_cbor = cbor_encode([
            1, "acme", "chg_1", None, [],
            fcset_acme,
            tree1_id, intent1_id, True, 1, blob_desc_id,
            ["usr_bob", 0, "usr_bob", None, None, "thr_bob_1", None, "app-1"], 1210,
        ])
        rev1_id = domain_digest(b"wvn-rev-v1\x00", rev1_cbor, 1)

        tp1_bytes, tp1_footer, tp1_meta = build_pack(
            "acme", 1, next_pack_ulid(1), [
                (empty_tree_id, 1, empty_tree_cbor, 0x00, None),
                (wvn_dir_id, 1, wvn_dir_cbor, 0x00, None),
                (tree1_id, 1, tree1_cbor, 0x00, None),
                (manifest_id, 2, manifest_cbor, 0x00, None),       # kind = 2 ChunkManifest!
                (rev1_id, 6, rev1_cbor, 0x00, None),
                (intent1_id, 7, intent1_cbor, 0x00, None),
                (policy_id, 13, policy_cbor, 0x01, None),          # flags = 0x01 ZstdNoDict!
                (fcp0_id, 15, fcp0_cbor, 0x00, None),              # kind = 15 FileChangePage!
            ],
        )

        # Second repository "payroll" (uses BootstrapPolicy — no .wvn/policy.cbor in tree)
        raw_pay = b"band_1=100\n"
        blob_pay_id = digest_obj(raw_pay, 1)
        prose_pay_cbor = make_salted_prose(b"prose_pay_1", "Seed payroll bands", ["bands.txt present"], [], [])
        blob_prose_pay_id = digest_obj(prose_pay_cbor, 1)
        dp_pay_bytes, _, dp_pay_meta = build_pack("payroll", 2, next_pack_ulid(1), [
            (blob_pay_id, 3, raw_pay),
            (blob_prose_pay_id, 3, prose_pay_cbor),
        ])
        tree_pay_cbor = cbor_encode([1, False, False, [["bands.txt", [0, [blob_pay_id, blob_pay_id, False, False, len(raw_pay)]]]]])
        tree_pay_id = domain_digest(b"wvn-tree-v1\x00", tree_pay_cbor, 1)
        intent_pay_obj = [1, blob_prose_pay_id, [], None]
        intent_pay_cbor = cbor_encode(intent_pay_obj)
        intent_pay_id = domain_digest(b"wvn-intent-v1\x00", intent_pay_cbor, 1)
        fcset_pay = [0, CborMap([("bands.txt", [0, [blob_pay_id, blob_pay_id, False, False, len(raw_pay), None, None]])])]
        rev_pay_cbor = cbor_encode([
            1, "payroll", "chg_pay_1", None, [],
            fcset_pay,
            tree_pay_id, intent_pay_id, True, 1, None,
            ["usr_alice", 0, "usr_alice", None, None, "thr_pay_1", None, None], 1210,
        ])
        rev_pay_id = domain_digest(b"wvn-rev-v1\x00", rev_pay_cbor, 1)
        tp_pay_bytes, _, tp_pay_meta = build_pack(
            "payroll", 1, next_pack_ulid(1), [
                (tree_pay_id, 1, tree_pay_cbor),
                (rev_pay_id, 6, rev_pay_cbor),
                (intent_pay_id, 7, intent_pay_cbor),
                (BOOTSTRAP_POLICY_ID, 13, BOOTSTRAP_POLICY_CBOR),
            ],
        )

        # Swapped-origin ConflictSide vectors
        term_a = [1, [b"target_a"]]
        term_b = [1, [b"target_b"]]
        o_1 = ["chg_left", [1, bytes.fromhex("31" * 32)], 10, "fn alpha"]
        o_2 = ["chg_right", [1, bytes.fromhex("32" * 32)], 25, "fn beta"]
        s_a1, s_b2 = [term_a, o_1], [term_b, o_2]
        s_a2, s_b1 = [term_a, o_2], [term_b, o_1]
        ct1_cbor = cbor_encode([1, True, False, [["link.txt", [4, [None, sorted([s_a1, s_b2], key=cbor_encode)]]]]])
        ct2_cbor = cbor_encode([1, True, False, [["link.txt", [4, [None, sorted([s_a2, s_b1], key=cbor_encode)]]]]])
        ct1_id = domain_digest(b"wvn-tree-v1\x00", ct1_cbor, 1)
        ct2_id = domain_digest(b"wvn-tree-v1\x00", ct2_cbor, 1)
        assert ct1_id != ct2_id

        sman_strict_cbor, sdig_strict, strict_pages = pack_scope_manifest_pages(
            [
                ("lib.rs", [0, [blob_lib_id, False, len(raw_lib)]]),
                ("main.rs", [0, [blob_main_id, False, len(raw_main)]]),
            ],
            [(None, ["lib.rs", "main.rs"])],
            1,
        )
        spage_id, spage_cbor = strict_pages[0]

        # tree1 has 4 files (.wvn/policy.cbor, asset.bin, lib.rs, main.rs) and 2 directories (root + .wvn)!
        sman_whole_cbor = cbor_encode([1, True, [tree1_id], 4, 2])
        sdig_whole = domain_digest(b"wvn-scope-v1\x00", sman_whole_cbor, 1)

        sman_empty_cbor, sdig_empty, empty_pages = pack_scope_manifest_pages([], [(None, [])], 1)
        spage_empty_id, spage_empty_cbor = empty_pages[0]

        def mk_job_origin(
            jkind: int, jkey: str, att: int, cand_t: list, sdig: list, cspec: list, kp: PqcKeypair,
            *, eff_strict: bool, base_t: list | None = None, qtarget: list | None = None,
            upstream_bind: list | None = None,
        ) -> tuple[list, list]:
            l_inputs = [cand_t, base_t, tree1_id, sdig, cspec, eff_strict, 0, qtarget, None, upstream_bind]
            jreq = domain_digest(
                b"wvn-job-req-v1\x00",
                cbor_encode([1, "acme", jkind, jkey] + l_inputs), 1,
            )
            return ["acme", jkind, jkey, att, "run_1", kp.key_id, jreq, 1], l_inputs

        def mk_passed_pack(
            jkind: int, jkey: str, att: int, sdig: list, sman_cbor: bytes,
            extra_pages: list[tuple[list, int, bytes]], strict: bool, cspec_id: list, cspec_cbor: bytes,
            efp_id: list, efp_cbor: bytes, started: int, settled: int, artifacts: CborMap, disc_tests: int = 1,
        ) -> tuple[list, list, list, list, bytes, list]:
            origin, l_inputs = mk_job_origin(jkind, jkey, att, tree1_id, sdig, cspec_id, run2_mldsa, eff_strict=strict)
            rcbor = cbor_encode([
                1, "acme", run2_mldsa.key_id, jkey, cspec_id, 1, "linux", "default",
                tree1_id, sdig, None, strict, 0, efp_id, 0, True, True, disc_tests,
                artifacts, None, started, settled, None,
            ])
            rsig = run2_mldsa.sign(b"wvn-receipt-v1\x00", rcbor, wdir)
            srec_cbor = cbor_encode([rcbor, rsig])
            rid = domain_digest(b"wvn-receipt-v1\x00", rcbor, 1)
            scbor = cbor_encode([1, origin, l_inputs, [0, [rcbor, rsig]]])
            ssig = run2_mldsa.sign(b"wvn-settlement-v1\x00", scbor, wdir)
            sset_cbor = cbor_encode([scbor, ssig])
            sid = domain_digest(b"wvn-settlement-v1\x00", scbor, 1)
            pbytes, _, pmeta = build_pack(
                "acme", 1, next_pack_ulid(1),
                [(sid, 8, sset_cbor), (rid, 9, srec_cbor), (sdig, 10, sman_cbor), (cspec_id, 11, cspec_cbor), (efp_id, 12, efp_cbor)] + extra_pages,
            )
            return origin, l_inputs, sid, rid, pbytes, pmeta

        o1, li1, sid1, rid1, tp_ev1_b, tp_ev1_m = mk_passed_pack(
            0, "rust:compile", 1, sdig_strict, sman_strict_cbor, [(spage_id, 14, spage_cbor)],
            True, cspec_compile_id, cspec_compile_cbor, env_fp_id, env_fp_cbor, 1240, 1255, CborMap([]),
        )
        o2, li2, sid2, rid2, tp_ev2_b, tp_ev2_m = mk_passed_pack(
            0, "rust:compile", 2, sdig_whole, sman_whole_cbor, [],
            False, cspec_compile_id, cspec_compile_cbor, env_fp_id, env_fp_cbor, 1242, 1256, CborMap([]),
        )

        o3, li3 = mk_job_origin(0, "rust:compile", 3, empty_tree_id, sdig_empty, cspec_compile_id, run2_mldsa, eff_strict=True)
        f3_pay = [1, empty_tree_id, None, cspec_compile_id, sdig_empty, None, 101, True, True, 0, None, blob_diag_neg_id]
        scbor3 = cbor_encode([1, o3, li3, [1, f3_pay]])
        sset3_cbor = cbor_encode([scbor3, run2_mldsa.sign(b"wvn-settlement-v1\x00", scbor3, wdir)])
        sid3 = domain_digest(b"wvn-settlement-v1\x00", scbor3, 1)
        tp_ev3_b, _, tp_ev3_m = build_pack(
            "acme", 1, next_pack_ulid(1),
            [(sid3, 8, sset3_cbor), (sdig_empty, 10, sman_empty_cbor), (spage_empty_id, 14, spage_empty_cbor), (cspec_compile_id, 11, cspec_compile_cbor)],
        )

        ipa_art = CborMap([("app/mobile.ipa", [0, [blob_main_id, blob_main_id, False, len(raw_main), "ipa", CborMap([])]])])
        o4, li4, sid4, rid4, tp_bld_b, tp_bld_m = mk_passed_pack(
            2, "release:mobile", 4, sdig_whole, sman_whole_cbor, [],
            False, cspec_rel_id, cspec_rel_cbor, env_fp_rel_id, env_fp_rel_cbor, 1305, 1318, ipa_art, 0,
        )
        o5, li5, sid5, rid5, tp_smk_b, tp_smk_m = mk_passed_pack(
            0, "smoke:boot", 5, sdig_strict, sman_strict_cbor, [(spage_id, 14, spage_cbor)],
            True, cspec_smoke_id, cspec_smoke_cbor, env_fp_smk_id, env_fp_smk_cbor, 1345, 1352, CborMap([]), 1,
        )

        # acme first policy is approved by usr_alice (GlobalAdmin, independent of author usr_bob!)
        app_acme_cbor = cbor_encode([1, "acme", "chg_1", "main", rev1_id, tree1_id, None, "usr_alice", "usr_alice", 0, "thr_alice_ap", 1220])
        sapp_acme = [app_acme_cbor, [0, alice_slh.key_id], alice_slh.sign(b"wvn-approval-v1\x00", app_acme_cbor, wdir)]
        app_pay_cbor = cbor_encode([1, "payroll", "chg_pay_1", "main", rev_pay_id, tree_pay_id, None, "usr_bob", "usr_bob", 0, "thr_bob_2", 1220])
        sapp_pay = [app_pay_cbor, [0, bob_mldsa.key_id], bob_mldsa.sign(b"wvn-approval-v1\x00", app_pay_cbor, wdir)]

        rel_id = encode_fixed_ulid(1, 5001)
        rel_bundle = [
            1, "acme", rel_id, "ios", rev1_id, tree1_id, policy_id, rid4, env_fp_rel_id,
            CborMap([("semver", "1.0.0")]),
            ["usr_alice", 0, "usr_alice", None, None, "thr_rel_1", None, "app-1"],
            ipa_art, ["smoke:boot"],
        ]

        # 4. Assemble contiguous 16-frame SignedJournalFrame chain `journal/0..15`
        repo_seeds = {
            r: blake3_xof(b"wvn-repo-seed-vec-v1\x00" + r.encode("ascii"), 32)
            for r in ("acme", "payroll", "web")
        }
        frames: list[dict[str, Any]] = []

        def add_f(ep: int, node_id: str, kp: PqcKeypair, clk: int, ents: list[list]) -> None:
            prev = frames[-1]["fdig"] if frames else None
            frames.append(sign_frame(len(frames), prev, ep, node_id, clk, ents, kp, wdir, repo_seeds, issuer_owner_by_key=iss_owner_map))

        add_f(1, "node_primary", node1_mldsa, 1000, [[
            None, 0, [
                "usr_alice", 0, alice_slh.key_id, alice_slh.vk,
                "iss_main", iss_slh.key_id, iss_slh.vk,
                "node_primary", node1_mldsa.key_id, node1_mldsa.vk,
            ],
        ]])
        add_f(1, "node_primary", node1_mldsa, 1010, [
            ["acme", 2, [sign_op(alice_slh, 1, "usr_alice", "idem_r_acme", 1005, 5000, 2, ["acme", 1, repo_seeds["acme"]])]],
            ["payroll", 2, [sign_op(alice_slh, 1, "usr_alice", "idem_r_pay", 1005, 5000, 2, ["payroll", 1, repo_seeds["payroll"]])]],
            ["web", 2, [sign_op(alice_slh, 1, "usr_alice", "idem_r_web", 1005, 5000, 2, ["web", 1, repo_seeds["web"]])]],
            [None, 3, [sign_op(alice_slh, 1, "usr_alice", "idem_p_bob", 1005, 5000, 3, ["usr_bob", 0, "usr_bob", [bob_slh.key_id, bob_slh.vk]])]],
            [None, 5, [sign_op(alice_slh, 1, "usr_alice", "idem_n_stby", 1005, 5000, 5, [1, ["node_standby", node2_mldsa.key_id, node2_mldsa.vk]])]],
            [None, 6, [sign_op(alice_slh, 1, "usr_alice", "idem_run1", 1005, 5000, 6, ["run_1", run_mldsa.key_id, run_mldsa.vk, "linux", 1])]],
        ])
        add_f(1, "node_primary", node1_mldsa, 1020, [
            ["acme", 7, [sign_op(alice_slh, 1, "usr_alice", "idem_lead_a", 1015, 5000, 7, [0, [True, "acme", "usr_bob", 2]])]],
            ["payroll", 7, [sign_op(alice_slh, 1, "usr_alice", "idem_lead_p", 1015, 5000, 7, [0, [True, "payroll", "usr_bob", 2]])]],
            ["acme", 7, [sign_op(alice_slh, 1, "usr_alice", "idem_rr_a", 1015, 5000, 7, [1, [True, "acme", "run_1"]])]],
            ["payroll", 7, [sign_op(alice_slh, 1, "usr_alice", "idem_rr_p", 1015, 5000, 7, [1, [True, "payroll", "run_1"]])]],
        ])
        add_f(1, "node_primary", node1_mldsa, 1030, [
            [None, 4, [sign_op(bob_slh, 1, "usr_bob", "idem_rot_bob", 1025, 5000, 4, [[0, "usr_bob"], [bob_mldsa.key_id, bob_mldsa.vk], None])]],
            [None, 4, [sign_op(run_mldsa, 1, "run_1", "idem_rot_run", 1025, 5000, 4, [[2, "run_1"], [run2_mldsa.key_id, run2_mldsa.vk], None])]],
        ])

        pub_body_a = ["chg_1", rev1_id, tree1_id, intent1_id, [], [rev1_id], 1, [dp1_meta, tp1_meta], "usr_bob", "usr_bob", "idem_pub_a", None, None]
        rh_pub_a = req_hash_entry("acme", 10, pub_body_a)
        pub_body_a[11] = rh_pub_a
        pub_body_a[12] = sign_direct_cauth(bob_mldsa, "acme", 10, "usr_bob", "idem_pub_a", rh_pub_a)

        pub_body_p = ["chg_pay_1", rev_pay_id, tree_pay_id, intent_pay_id, [], [rev_pay_id], 1, [dp_pay_meta, tp_pay_meta], "usr_alice", "usr_alice", "idem_pub_p", None, None]
        rh_pub_p = req_hash_entry("payroll", 10, pub_body_p)
        pub_body_p[11] = rh_pub_p
        pub_body_p[12] = sign_direct_cauth(alice_slh, "payroll", 10, "usr_alice", "idem_pub_p", rh_pub_p)

        rh_app_a = req_hash_entry("acme", 12, [sapp_acme, "idem_app_a", None])
        rh_app_p = req_hash_entry("payroll", 12, [sapp_pay, "idem_app_p", None])

        qs_body = [
            "rust:compile", cspec_compile_id, "linux", 1, rev1_id, tree1_id,
            rid1, rid2, sid3, empty_tree_id, "missing main.rs",
            [dp1_meta, tp1_meta, tp_ev1_m, tp_ev2_m, tp_ev3_m], "usr_alice", "usr_alice", "idem_qs", None, None,
        ]
        rh_qs = req_hash_entry("acme", 15, qs_body)
        qs_body[15] = rh_qs
        qs_body[16] = sign_direct_cauth(alice_slh, "acme", 15, "usr_alice", "idem_qs", rh_qs)

        lg_id = encode_fixed_ulid(1, 7001)
        win_acme = [
            "acme", "main", None, None, policy_id,
            [["chg_1", sapp_acme, rev1_id, None, tree1_id, None, intent1_id, 1290, True]],
            [rid1], [], [], [dp1_meta, tp1_meta, tp_ev1_m], None, None,
        ]
        win_pay = [
            "payroll", "main", None, None, BOOTSTRAP_POLICY_ID,
            [["chg_pay_1", sapp_pay, rev_pay_id, None, tree_pay_id, None, intent_pay_id, 1290, True]],
            [], [], [], [dp_pay_meta, tp_pay_meta], None, None,
        ]
        land_body_a = [lg_id, win_acme, "usr_alice", "usr_alice", "idem_land_a", None, None]
        rh_land_a = req_hash_entry("acme", 17, land_body_a)
        land_body_a[5] = rh_land_a
        land_body_a[6] = sign_direct_cauth(alice_slh, "acme", 17, "usr_alice", "idem_land_a", rh_land_a)

        land_body_p = [lg_id, win_pay, "usr_alice", "usr_alice", "idem_land_p", None, None]
        rh_land_p = req_hash_entry("payroll", 17, land_body_p)
        land_body_p[5] = rh_land_p
        land_body_p[6] = sign_direct_cauth(alice_slh, "payroll", 17, "usr_alice", "idem_land_p", rh_land_p)

        rel1_body = [0, [rel_bundle, [dp1_meta, tp1_meta, tp_bld_m], "usr_alice", "usr_alice", "idem_rel1", None, None]]
        rh_rel1 = req_hash_entry("acme", 18, rel1_body)
        rel1_body[1][5] = rh_rel1
        rel1_body[1][6] = sign_direct_cauth(alice_slh, "acme", 18, "usr_alice", "idem_rel1", rh_rel1)

        add_f(1, "node_primary", node1_mldsa, 1210, [
            ["acme", 10, pub_body_a],
            ["payroll", 10, pub_body_p],
        ])
        add_f(1, "node_primary", node1_mldsa, 1220, [
            ["acme", 12, [sapp_acme, "idem_app_a", rh_app_a]],
            ["payroll", 12, [sapp_pay, "idem_app_p", rh_app_p]],
            ["acme", 13, [o2, li2]],
        ])
        add_f(1, "node_primary", node1_mldsa, 1260, [
            ["acme", 14, [sid1, o1, 0, rid1, None, [tp_ev1_m]]],
            ["acme", 14, [sid2, o2, 0, rid2, None, [tp_ev2_m]]],
            ["acme", 14, [sid3, o3, 1, None, None, [tp_ev3_m]]],
        ])
        add_f(1, "node_primary", node1_mldsa, 1275, [["acme", 15, qs_body]])
        add_f(1, "node_primary", node1_mldsa, 1290, [
            ["acme", 17, land_body_a],
            ["payroll", 17, land_body_p],
        ])
        add_f(1, "node_primary", node1_mldsa, 1300, [["acme", 13, [o4, li4]]])
        add_f(1, "node_primary", node1_mldsa, 1320, [["acme", 14, [sid4, o4, 0, rid4, None, [tp_bld_m]]]])
        add_f(1, "node_primary", node1_mldsa, 1340, [["acme", 18, rel1_body]])
        add_f(1, "node_primary", node1_mldsa, 1355, [["acme", 14, [sid5, o5, 0, rid5, None, [tp_smk_m]]]])
        add_f(1, "node_primary", node1_mldsa, 1365, [["acme", 18, [1, [rel_id, 1, [rid5]]]]])
        red_vote = sign_op(alice_slh, 1, "usr_alice", "idem_red1", 1405, 5000, 20, ["acme", [blob_secret_id], [dp2_meta, tp_ret1_meta], [dp1_ref], 0])
        add_f(1, "node_primary", node1_mldsa, 1410, [["acme", 20, [[blob_secret_id], [dp2_meta, tp_ret1_meta], [dp1_ref], 0, [red_vote]]]])
        add_f(2, "node_standby", node2_mldsa, 12_000, [[None, 1, [2, "node_standby", "planned_rolling_upgrade"]]])

        cand_merged_t = [1, bytes.fromhex("86" * 32)]
        exp_rev_2 = [1, bytes.fromhex("85" * 32)]
        sdig_merged = [1, bytes.fromhex("87" * 32)]
        qt_vec = ["acme", "main", "chg_2", 1, exp_rev_2, cand_merged_t, "rust:compile", cspec_compile_id, sdig_merged, None, 6]
        oq, li_q = mk_job_origin(
            0, "rust:compile", 6, cand_merged_t, sdig_merged, cspec_compile_id, run2_mldsa,
            eff_strict=True, base_t=tree1_id, qtarget=qt_vec,
        )
        qt_settlement_cbor = cbor_encode([
            1, oq, li_q, [1, [1, cand_merged_t, tree1_id, cspec_compile_id, sdig_merged, qt_vec, 101, True, True, 0, None, blob_diag_neg_id]],
        ])
        qt_settlement_id = domain_digest(b"wvn-settlement-v1\x00", qt_settlement_cbor, 1)

        post_red_metas = [dp2_meta, tp_ret1_meta, tp1_meta, tp_ev1_m, tp_ev2_m, tp_ev3_m, tp_bld_m, tp_smk_m, dp_pay_meta, tp_pay_meta]
        post_red_bytes = {
            dp2_meta[0]: dp2_bytes, tp_ret1_meta[0]: tp_ret1_bytes, tp1_meta[0]: tp1_bytes,
            tp_ev1_m[0]: tp_ev1_b, tp_ev2_m[0]: tp_ev2_b, tp_ev3_m[0]: tp_ev3_b,
            tp_bld_m[0]: tp_bld_b, tp_smk_m[0]: tp_smk_b,
            dp_pay_meta[0]: dp_pay_bytes, tp_pay_meta[0]: tp_pay_bytes,
        }
        all_pre_red_bytes = dict(post_red_bytes, **{dp1_meta[0]: dp1_bytes})
        all_pre_red_bytes.pop(dp2_meta[0])
        all_pre_red_bytes.pop(tp_ret1_meta[0])
        red_list = [["acme", blob_secret_id, 14]]
        rrefs_list = [dp1_ref]
        g0_dig = frames[0]["fdig"]

        # Verify all 16 kinds 1..16 exist across surviving packs!
        seen_kinds: set[int] = set()
        for pm in post_red_metas:
            for (_, k) in parse_and_verify_pack(post_red_bytes[pm[0]], pm):
                seen_kinds.add(k)
        assert seen_kinds == set(range(1, 17)), f"expected all 16 .widx kinds 1..16, got {sorted(seen_kinds)}"

        # 5. Positive Verifications: Raw Store + LocalPackStore Nibbles + Streamed `WVNBNDL1` Bundles
        raw_filtered = [[f["hdr_cbor"], f["writer_key_id"], f["writer_sig"], [[0, e] for e in f["entries"]]] for f in frames]
        res_raw = verify_history_2050(g0_dig, raw_filtered, post_red_bytes, None, wdir, expected_tip_digest=frames[-1]["fdig"])
        assert res_raw["releases"][("acme", rel_id)] == 1

        target_export = export_dir if export_dir is not None else (wdir / "sample_export")
        if (target_export / "store").exists():
            shutil.rmtree(target_export / "store")
        (target_export / "store" / "journal").mkdir(parents=True, exist_ok=True)
        for i, f in enumerate(frames):
            (target_export / "store" / "journal" / f"{i}.cbor").write_bytes(f["cbor"])
        for pkey, praw in post_red_bytes.items():
            dest = target_export / "store" / pkey
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(praw)
        verify_store_directory_2050(target_export / "store", g0_dig[1].hex(), frames[-1]["fdig"][1].hex())

        for repo_filter, bname, forbidden_needles in (
            (None, "full.wvnbndl", [b"ACCIDENTAL_SECRET_TRACE_PAYLOAD"]),
            ("acme", "acme.wvnbndl", [b"ACCIDENTAL_SECRET_TRACE_PAYLOAD", cbor_encode("payroll"), b"packs/payroll/", cbor_encode("web"), b"packs/web/", b"chg_pay_1", rev_pay_id[1], dp_pay_meta[0].encode(), repo_seeds["payroll"], repo_seeds["web"]]),
            ("payroll", "payroll.wvnbndl", [b"ACCIDENTAL_SECRET_TRACE_PAYLOAD", cbor_encode("acme"), b"packs/acme/", cbor_encode("web"), b"packs/web/", b"chg_1", rev1_id[1], dp2_meta[0].encode(), sapp_acme[2][1], repo_seeds["acme"], repo_seeds["web"]]),
            ("web", "web.wvnbndl", [b"ACCIDENTAL_SECRET_TRACE_PAYLOAD", cbor_encode("acme"), b"packs/acme/", cbor_encode("payroll"), b"packs/payroll/", b"chg_1", b"chg_pay_1", sapp_acme[2][1], sapp_pay[2][1], repo_seeds["acme"], repo_seeds["payroll"]]),
        ):
            sm, pages, ff, pb = export_portable_bundle(
                frames, post_red_metas, post_red_bytes, red_list, repo_filter, alice_slh, wdir, retired_refs=rrefs_list,
            )
            stream_bytes = serialize_portable_bundle_stream(sm, pages, ff, pb)
            bpath = target_export / bname
            bpath.write_bytes(stream_bytes)
            verify_bundle_file_2050(bpath, g0_dig[1].hex(), frames[-1]["fdig"][1].hex())
            for needle in forbidden_needles:
                assert needle not in stream_bytes, f"DISCLOSURE LEAK in {bname}: {needle!r}"

        # 6. Positive Complex Histories (P1..P5)
        def to_raw_ff(flist: list[dict[str, Any]]) -> list[list]:
            return [[f["hdr_cbor"], f["writer_key_id"], f["writer_sig"], [[0, e] for e in f["entries"]]] for f in flist]

        # P1: Multi-repo agent token (with payroll-specific path rules `services/payroll/keys`) approves & lands on "acme"
        #     -> accepted AND leaks 0 "payroll" bytes into acme's bundle!
        t0_multi_id = b"\x20" * 16
        rc_multi = sorted(
            [
                compute_tok_repo_grant_commit("acme", t0_multi_id, ["src"], ["src/keys/prod"], repo_seeds, 1),
                compute_tok_repo_grant_commit("payroll", t0_multi_id, [None], ["services/payroll/keys"], repo_seeds, 1),
            ],
            key=cbor_encode,
        )
        t0_multi_c = cbor_encode([
            1, t0_multi_id, [], iss_slh.key_id, [agt_mldsa.key_id, agt_mldsa.vk],
            "agt_rev", 0, "usr_alice", "codex", "thr_rev_1", rc_multi, (1 << 11) - 1, 1000, 100_000,
        ])
        t0_multi_tok = [t0_multi_c, iss_slh.sign(b"wvn-cap-token-v1\x00", t0_multi_c, wdir)]
        t1_sub_id = b"\x21" * 16
        rc_acme_only = [compute_tok_repo_grant_commit("acme", t0_multi_id, ["src/ui"], ["src/keys"], repo_seeds, 1)]
        t1_sub_c = cbor_encode([
            1, t1_sub_id, [t0_multi_id], agt_mldsa.key_id, [sub_mldsa.key_id, sub_mldsa.vk],
            "agt_sub", 0, "usr_alice", "codex", "thr_sub_1", rc_acme_only, 0b101011, 1100, 90_000,
        ])
        t1_sub_tok = [t1_sub_c, agt_mldsa.sign(b"wvn-cap-token-v1\x00", t1_sub_c, wdir)]
        opened_acme_2 = [[["src"], ["src/keys/prod"]], [["src/ui"], ["src/keys"]]]
        dap_c = cbor_encode([1, "acme", "chg_1", "main", rev1_id, tree1_id, None, "agt_sub", "usr_alice", 0, "thr_sub_1", 1220])
        dap = [dap_c, [1, [[t0_multi_tok, t1_sub_tok], opened_acme_2]], sub_mldsa.sign(b"wvn-approval-v1\x00", dap_c, wdir)]
        p1_frames = copy.deepcopy(frames[:9])
        p1_frames[5] = sign_frame(5, p1_frames[4]["fdig"], 1, "node_primary", 1220, [
            ["acme", 12, [dap, "idem_app_a", req_hash_entry("acme", 12, [dap, "idem_app_a", None])]],
            ["payroll", 12, [sapp_pay, "idem_app_p", rh_app_p]],
            ["acme", 13, [o2, li2]],
        ], node1_mldsa, wdir, repo_seeds, issuer_owner_by_key=iss_owner_map)
        for j in (6, 7):
            p1_frames[j] = sign_frame(j, p1_frames[j - 1]["fdig"], 1, "node_primary", frames[j]["hdr"][5], frames[j]["entries"], node1_mldsa, wdir, repo_seeds, issuer_owner_by_key=iss_owner_map)
        p1_win_a = copy.deepcopy(win_acme)
        p1_win_a[5][0][1] = dap
        p1_land_a = [lg_id, p1_win_a, "agt_sub", "usr_alice", "idem_land_a", None, None]
        rh_p1_land = req_hash_entry("acme", 17, p1_land_a)
        p1_land_a[5] = rh_p1_land
        p1_land_a[6] = sign_token_cauth([t0_multi_tok, t1_sub_tok], opened_acme_2, sub_mldsa, "acme", 17, "agt_sub", "usr_alice", "idem_land_a", rh_p1_land)
        p1_frames[8] = sign_frame(8, p1_frames[7]["fdig"], 1, "node_primary", 1290, [
            ["acme", 17, p1_land_a],
            frames[8]["entries"][1],
        ], node1_mldsa, wdir, repo_seeds, issuer_owner_by_key=iss_owner_map)
        p1_metas = [dp1_meta, tp1_meta, tp_ev1_m, tp_ev2_m, tp_ev3_m, dp_pay_meta, tp_pay_meta]
        p1_packs = {m[0]: all_pre_red_bytes[m[0]] for m in p1_metas}
        verify_history_2050(g0_dig, to_raw_ff(p1_frames), p1_packs, None, wdir)
        sm_p1, pg_p1, ff_p1, pb_p1 = export_portable_bundle(p1_frames, p1_metas, p1_packs, [], "acme", alice_slh, wdir, retired_refs=[])
        p1_stream = serialize_portable_bundle_stream(sm_p1, pg_p1, ff_p1, pb_p1)
        assert b"payroll" not in p1_stream, "multi-repo agent token leaked 'payroll' into acme bundle!"
        verify_portable_bundle_2050(g0_dig, sm_p1, pg_p1, ff_p1, pb_p1, wdir)

        # P2: Chained second DataPack RedactContent erasing BOTH description_blob AND IntentProse (blob_prose1_id)
        dp2_ref, dp2_raw_widx = extract_retired_pack_ref(dp2_bytes, dp2_meta)
        dp3_members = [m for m in dp2_members if m[0] not in (blob_desc_id, blob_prose1_id)]
        dp3_bytes, _, dp3_meta = build_pack("acme", 2, next_pack_ulid(2), dp3_members)
        tp_ret2_bytes, _, tp_ret2_meta = build_pack("acme", 1, next_pack_ulid(2), [(dp2_meta[3], 16, dp2_raw_widx)])
        rv2 = sign_op(alice_slh, 2, "usr_alice", "idem_red2", 12_050, 20_000, 20, [
            "acme", [blob_desc_id, blob_prose1_id], [dp3_meta, tp_ret2_meta], [dp2_ref], 2,
        ])
        p2_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_100, [[
            "acme", 20, [[blob_desc_id, blob_prose1_id], [dp3_meta, tp_ret2_meta], [dp2_ref], 2, [rv2]],
        ]], node2_mldsa, wdir, repo_seeds, issuer_owner_by_key=iss_owner_map)
        p2_packs = dict(post_red_bytes)
        p2_packs.pop(dp2_meta[0])
        p2_packs[dp3_meta[0]] = dp3_bytes
        p2_packs[tp_ret2_meta[0]] = tp_ret2_bytes
        verify_history_2050(g0_dig, to_raw_ff(frames + [p2_f16]), p2_packs, None, wdir)

        # P3: ConsolidatePacks (`sys.packs`, tag 21) merging 3 evidence packs into 1 + RetiredWidx (kind = 16)!
        merged_ev: dict[tuple[bytes, int], bytes] = {}
        old_ev_refs = []
        for eb, em in ((tp_ev1_b, tp_ev1_m), (tp_ev2_b, tp_ev2_m), (tp_ev3_b, tp_ev3_m)):
            merged_ev.update(parse_and_verify_pack(eb, em))
            eref, ewidx = extract_retired_pack_ref(eb, em)
            old_ev_refs.append(eref)
            merged_ev[(em[3][1], 16)] = ewidx
        cb_bytes, _, cb_meta = build_pack("acme", 1, next_pack_ulid(2), [([1, mid], k, v) for (mid, k), v in merged_ev.items()])
        p3_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_100, [[
            "acme", 21, ["sys.packs", 1, "consolidate/1", b"", [cb_meta], old_ev_refs, "idem_cons_1", None],
        ]], node2_mldsa, wdir, repo_seeds, issuer_owner_by_key=iss_owner_map)
        p3_packs = dict(post_red_bytes)
        for rr in old_ev_refs:
            p3_packs.pop(rr[1])
        p3_packs[cb_meta[0]] = cb_bytes
        verify_history_2050(g0_dig, to_raw_ff(frames + [p3_f16]), p3_packs, None, wdir)

        # P4: Redacting 1 secret from a 7,001-file DataPack (SignedRootOperatorCommand stays ~500 B << 256 KiB!)
        big_members = [(digest_obj(f"file_{i:05d}\n".encode(), 1), 3, f"file_{i:05d}\n".encode()) for i in range(7000)]
        leak_raw = b"API_KEY=secret_7001\n"
        leak_dig = digest_obj(leak_raw, 1)
        big_members.append((leak_dig, 3, leak_raw))
        big_dp_b, _, big_dp_m = build_pack("payroll", 2, next_pack_ulid(2), big_members)
        big_ref, big_widx = extract_retired_pack_ref(big_dp_b, big_dp_m)
        big_clean_b, _, big_clean_m = build_pack("payroll", 2, next_pack_ulid(2), [m for m in big_members if m[0] != leak_dig])
        big_ret_tp_b, _, big_ret_tp_m = build_pack("payroll", 1, next_pack_ulid(2), [(big_dp_m[3], 16, big_widx)])
        big_vote = sign_op(alice_slh, 2, "usr_alice", "idem_big_red", 12_050, 20_000, 20, ["payroll", [leak_dig], [big_clean_m, big_ret_tp_m], [big_ref], 0])
        assert len(big_vote[0]) < 2_048, f"RetiredPackRef command unexpectedly large: {len(big_vote[0])} B"

        # P5: Repeatable CleanAutoRestack3Way tie-break vectors (Myers shift + Patience swapped-block) + ExternalEffect NeverStarted retry!
        m_base_raw = b"a\nb\na\na\na\n"
        m_left_raw = b"a\nb\na\na\n"
        m_right_raw = b"a\nb\ny\na\na\n"
        m_out_raw = diff3_merge_nonoverlapping(m_base_raw, m_left_raw, m_right_raw)
        assert m_out_raw == b"a\nb\ny\na\n", f"CleanAutoRestack3Way mismatch: {m_out_raw!r}"
        ps_head = [f"head {i}\n" for i in range(70)]
        ps_tail = [f"tail {i}\n" for i in range(70)]
        ps_blk_a = ["block A 1\n", "block A 2\n", "block A 3\n"]
        ps_blk_b = ["block B 1\n", "block B 2\n", "block B 3\n"]
        swap_base_raw = "".join(ps_head + ps_blk_a + ps_blk_b + ps_tail).encode("utf-8")
        swap_left_raw = "".join(["head 0 left\n"] + ps_head[1:] + ps_blk_b + ps_blk_a + ps_tail[:-1] + ["tail 69 left\n"]).encode("utf-8")
        swap_edita_raw = "".join(ps_head + ["block A 1\n", "block A 2 EDITED\n", "block A 3\n"] + ps_blk_b + ps_tail).encode("utf-8")
        swap_editb_raw = "".join(ps_head + ps_blk_a + ["block B 1\n", "block B 2 EDITED\n", "block B 3\n"] + ps_tail).encode("utf-8")
        assert diff3_merge_nonoverlapping(swap_base_raw, swap_left_raw, swap_edita_raw) is None
        swap_outb_raw = diff3_merge_nonoverlapping(swap_base_raw, swap_left_raw, swap_editb_raw)
        assert swap_outb_raw == "".join(["head 0 left\n"] + ps_head[1:] + ["block B 1\n", "block B 2 EDITED\n", "block B 3\n"] + ps_blk_a + ps_tail[:-1] + ["tail 69 left\n"]).encode("utf-8")
        # v0.34 Patience anchor-scan budget (`MAX_PATIENCE_WORK_UNITS = 1_048_576`) & iterative stack safety:
        # 500 nested anchor levels (~882k line scans <= 1_048_576) merge cleanly; 1_000 levels (~3.26M) fail closed without RecursionError.
        def _nested_anchor_file(levels: int, mark: str, tail: str) -> bytes:
            parts = [f"{mark}\n{k + 1}\n{k}\n" for k in range(levels)]
            parts.append(f"{levels}\n")
            parts.extend(f"{mark}{i % 3}\n" for i in range(130))
            parts.append("keep 1\nkeep 2\n" + tail)
            return "".join(parts).encode("utf-8")
        assert diff3_merge_nonoverlapping(
            _nested_anchor_file(500, "p", ""),
            _nested_anchor_file(500, "q", ""),
            _nested_anchor_file(500, "p", "right\n"),
        ) == _nested_anchor_file(500, "q", "right\n")
        assert diff3_merge_nonoverlapping(
            _nested_anchor_file(1_000, "p", ""),
            _nested_anchor_file(1_000, "q", ""),
            _nested_anchor_file(1_000, "p", "right\n"),
        ) is None
        ext_op_id = digest_obj(b"ext-deploy-op-1", 1)
        o_ext1, li_ext1 = [
            "acme", 3, "deploy:prod", 91, "run_1", run2_mldsa.key_id,
            domain_digest(b"wvn-job-req-v1\x00", cbor_encode([1, "acme", 3, "deploy:prod", tree1_id, None, tree1_id, sdig_whole, cspec_rel_id, False, 0, None, ext_op_id, None]), 1),
            2,
        ], [tree1_id, None, tree1_id, sdig_whole, cspec_rel_id, False, 0, None, ext_op_id, None]
        ns_ext1_cbor = cbor_encode([1, o_ext1, li_ext1, [3, [1, 12_060, True]]])
        sid_ext1 = domain_digest(b"wvn-settlement-v1\x00", ns_ext1_cbor, 1)
        tp_ext1_b, _, tp_ext1_m = build_pack("acme", 1, next_pack_ulid(2), [
            (sid_ext1, 8, cbor_encode([ns_ext1_cbor, run2_mldsa.sign(b"wvn-settlement-v1\x00", ns_ext1_cbor, wdir)])),
            (sdig_whole, 10, sman_whole_cbor),
            (cspec_rel_id, 11, cspec_rel_cbor),
        ])
        o_ext2 = list(o_ext1)
        o_ext2[3] = 92
        p5_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_050, [["acme", 13, [o_ext1, li_ext1]]], node2_mldsa, wdir, repo_seeds)
        p5_f17 = sign_frame(17, p5_f16["fdig"], 2, "node_standby", 12_070, [["acme", 14, [sid_ext1, o_ext1, 3, None, None, [tp_ext1_m]]]], node2_mldsa, wdir, repo_seeds)
        p5_f18 = sign_frame(18, p5_f17["fdig"], 2, "node_standby", 12_090, [["acme", 13, [o_ext2, li_ext1]]], node2_mldsa, wdir, repo_seeds)
        verify_history_2050(g0_dig, to_raw_ff(frames + [p5_f16, p5_f17, p5_f18]), dict(post_red_bytes, **{tp_ext1_m[0]: tp_ext1_b}), None, wdir)

        # 7. Exhaustive Adversarial Negative-Control Suite (ALL MUST REJECT FAIL-CLOSED WITH EXACT REASON!)
        neg_checks_passed = [0]

        def must_reject(label: str, fn, substr: str | None = None) -> None:
            try:
                fn()
            except ValueError as exc:
                if substr is not None and substr not in str(exc):
                    raise AssertionError(f"negative control {label!r} rejected for wrong reason {str(exc)!r} (expected {substr!r})")
                neg_checks_passed[0] += 1
                return
            raise AssertionError(f"SECURITY FAILURE: negative control {label!r} was unexpectedly ACCEPTED!")

        stby_lose = sign_frame(15, frames[14]["fdig"], 2, "node_primary", 12_000, [[None, 1, [2, "node_primary", "race"]]], node1_mldsa, wdir, repo_seeds)
        assert resolve_put_outcome(frames[15]["cbor"], frames[15]["cbor"], True) == "WON_IDEMPOTENT_RETRY"
        assert resolve_put_outcome(stby_lose["cbor"], frames[15]["cbor"], True) == "LOST_CLAIM_STAY_STANDBY"
        assert resolve_put_outcome(stby_lose["cbor"], frames[15]["cbor"], False) == "ERR_WRITER_FENCED"

        # N1: Replaced node_primary attempts to write in epoch 2
        n1_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_primary", 12_100, [[None, 9, [3, frames[2]["fdig"], sid1, sid1, 12_050, []]]], node1_mldsa, wdir, repo_seeds)
        must_reject("N1: node_primary writing in epoch 2", lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [n1_f16]), post_red_bytes, None, wdir), "epoch_owner")

        # N2: Missing source file bytes
        n2_f = copy.deepcopy(frames[:5])
        n2_e4 = copy.deepcopy(frames[4]["entries"])
        n2_e4[1][2][7] = [tp_pay_meta]
        n2_f[4] = sign_frame(4, frames[3]["fdig"], 1, "node_primary", 1210, n2_e4, node1_mldsa, wdir, repo_seeds)
        must_reject("N2: PublishRevision missing file blob bytes", lambda: verify_history_2050(g0_dig, to_raw_ff(n2_f), {dp1_meta[0]: dp1_bytes, tp1_meta[0]: tp1_bytes, tp_pay_meta[0]: tp_pay_bytes}, None, wdir), "missing .widx closure")

        # N3: CallerAuth signature from submission A attached to different code B (`PS-WIRE-TOK-01`)
        evil_raw = b"band_1=999999\n"
        evil_bid = digest_obj(evil_raw, 1)
        evil_tc = cbor_encode([1, False, False, [["bands.txt", [0, [evil_bid, evil_bid, False, False, len(evil_raw)]]]]])
        evil_tid = domain_digest(b"wvn-tree-v1\x00", evil_tc, 1)
        evil_fc = [0, CborMap([("bands.txt", [0, [evil_bid, evil_bid, False, False, len(evil_raw), None, None]])])]
        evil_rc = cbor_encode([1, "payroll", "chg_pay_1", None, [], evil_fc, evil_tid, intent_pay_id, True, 1, None, ["usr_alice", 0, "usr_alice", None, None, "thr_pay_1", None, None], 1210])
        evil_rid = domain_digest(b"wvn-rev-v1\x00", evil_rc, 1)
        evil_dp_b, _, evil_dp_m = build_pack("payroll", 2, next_pack_ulid(1), [(evil_bid, 3, evil_raw), (blob_prose_pay_id, 3, prose_pay_cbor)])
        evil_tp_b, _, evil_tp_m = build_pack("payroll", 1, next_pack_ulid(1), [(evil_tid, 1, evil_tc), (evil_rid, 6, evil_rc), (intent_pay_id, 7, intent_pay_cbor)])
        n3_f = copy.deepcopy(frames[:5])
        n3_e4 = copy.deepcopy(frames[4]["entries"])
        # Reuses Alice's valid rh_pub_p and ca_pub_p from original submission on evil_rid!
        n3_e4[1][2] = ["chg_pay_1", evil_rid, evil_tid, intent_pay_id, [], [evil_rid], 1, [evil_dp_m, evil_tp_m], "usr_alice", "usr_alice", "idem_pub_p", rh_pub_p, pub_body_p[12]]
        n3_f[4] = sign_frame(4, frames[3]["fdig"], 1, "node_primary", 1210, n3_e4, node1_mldsa, wdir, repo_seeds)
        must_reject("N3: Alice signature over submission A attached to evil submission B", lambda: verify_history_2050(g0_dig, to_raw_ff(n3_f), {dp1_meta[0]: dp1_bytes, tp1_meta[0]: tp1_bytes, evil_dp_m[0]: evil_dp_b, evil_tp_m[0]: evil_tp_b}, None, wdir), "LoggedRequestPreimage req_hash mismatch")

        # N4: Code swapped after approval
        swap_rc = cbor_encode([1, "payroll", "chg_pay_1", None, [rev_pay_id], evil_fc, evil_tid, intent_pay_id, True, 1, None, ["usr_alice", 0, "usr_alice", None, None, "thr_pay_1", None, None], 1250])
        swap_rid = domain_digest(b"wvn-rev-v1\x00", swap_rc, 1)
        swap_tp_b, _, swap_tp_m = build_pack("payroll", 1, next_pack_ulid(1), [(evil_tid, 1, evil_tc), (swap_rid, 6, swap_rc)])
        swap_pub = ["chg_pay_1", swap_rid, evil_tid, intent_pay_id, [rev_pay_id], [swap_rid], 1, [evil_dp_m, swap_tp_m], "usr_alice", "usr_alice", "idem_swap", None, None]
        rh_swap = req_hash_entry("payroll", 10, swap_pub)
        swap_pub[11] = rh_swap
        swap_pub[12] = sign_direct_cauth(alice_slh, "payroll", 10, "usr_alice", "idem_swap", rh_swap)
        n4_f = copy.deepcopy(frames[:9])
        n4_f[6] = sign_frame(6, n4_f[5]["fdig"], 1, "node_primary", 1260, copy.deepcopy(frames[6]["entries"]) + [["payroll", 10, swap_pub]], node1_mldsa, wdir, repo_seeds)
        n4_f[7] = sign_frame(7, n4_f[6]["fdig"], 1, "node_primary", 1275, frames[7]["entries"], node1_mldsa, wdir, repo_seeds)
        n4_win_p = copy.deepcopy(win_pay)
        n4_win_p[5] = [["chg_pay_1", sapp_pay, swap_rid, None, evil_tid, None, intent_pay_id, 1290, True]]
        n4_land_p = [lg_id, n4_win_p, "usr_alice", "usr_alice", "idem_land_p", None, None]
        rh_n4_lp = req_hash_entry("payroll", 17, n4_land_p)
        n4_land_p[5] = rh_n4_lp
        n4_land_p[6] = sign_direct_cauth(alice_slh, "payroll", 17, "usr_alice", "idem_land_p", rh_n4_lp)
        n4_f[8] = sign_frame(8, n4_f[7]["fdig"], 1, "node_primary", 1290, [frames[8]["entries"][0], ["payroll", 17, n4_land_p]], node1_mldsa, wdir, repo_seeds)
        must_reject("N4: code swapped after approval", lambda: verify_history_2050(g0_dig, to_raw_ff(n4_f), dict(p1_packs, **{evil_dp_m[0]: evil_dp_b, swap_tp_m[0]: swap_tp_b}), None, wdir), "SignedApproval covers a different Revision/Tree")

        # N5: Release Verified without evidence / wrong check / fake artifact
        for lbl, bad_evs, why in (
            ("N6: release Verified with empty evidence", [], "evidence_ids count"),
            ("N7: release Verified citing compile receipt", [rid1], "fails CheckSatisfied"),
        ):
            nf = copy.deepcopy(frames[:14])
            nf[13] = sign_frame(13, nf[12]["fdig"], 1, "node_primary", 1365, [["acme", 18, [1, [rel_id, 1, bad_evs]]]], node1_mldsa, wdir, repo_seeds)
            must_reject(lbl, lambda nf=nf: verify_history_2050(g0_dig, to_raw_ff(nf), all_pre_red_bytes, None, wdir), why)

        fake_rb = copy.deepcopy(rel_bundle)
        fake_dig = [1, b"\xee" * 32]
        fake_rb[11] = CborMap([("app/mobile.ipa", [0, [fake_dig, fake_dig, False, 13, "ipa", CborMap([])]])])
        fake_rel_body = [0, [fake_rb, [dp1_meta, tp1_meta, tp_bld_m], "usr_alice", "usr_alice", "idem_rel1", None, None]]
        rh_frel = req_hash_entry("acme", 18, fake_rel_body)
        fake_rel_body[1][5] = rh_frel
        fake_rel_body[1][6] = sign_direct_cauth(alice_slh, "acme", 18, "usr_alice", "idem_rel1", rh_frel)
        n8_f = copy.deepcopy(frames[:12])
        n8_f[11] = sign_frame(11, n8_f[10]["fdig"], 1, "node_primary", 1340, [["acme", 18, fake_rel_body]], node1_mldsa, wdir, repo_seeds)
        must_reject("N8: release ships fake artifact", lambda: verify_history_2050(g0_dig, to_raw_ff(n8_f), {k: all_pre_red_bytes[k] for k in (dp1_meta[0], tp1_meta[0], tp_ev1_m[0], tp_ev2_m[0], tp_ev3_m[0], tp_bld_m[0], dp_pay_meta[0], tp_pay_meta[0])}, None, wdir), "NOT produced by build_receipt_id")

        # N9: Runner signed Failed, log records Passed
        n9_f = copy.deepcopy(frames[:7])
        n9_f[6] = sign_frame(6, n9_f[5]["fdig"], 1, "node_primary", 1260, [["acme", 14, [sid3, o3, 0, rid1, None, [tp_ev1_m, tp_ev3_m]]]], node1_mldsa, wdir, repo_seeds)
        must_reject("N9: runner signed Failed, log records Passed", lambda: verify_history_2050(g0_dig, to_raw_ff(n9_f), {dp1_meta[0]: dp1_bytes, tp1_meta[0]: tp1_bytes, tp_ev1_m[0]: tp_ev1_b, tp_ev3_m[0]: tp_ev3_b, dp_pay_meta[0]: dp_pay_bytes, tp_pay_meta[0]: tp_pay_bytes}, None, wdir), "outcome tag disagrees")

        # N10: PolicyOverride with all-zero signature
        junk_vote = [
            cbor_encode([1, 1, "usr_alice", "idem_bg", 1000, 9999, [17, ["acme", "main", None, BOOTSTRAP_POLICY_ID, policy_id, rev1_id, ["rust:compile"], [], "emerg"]]]),
            alice_slh.key_id, [2, b"\x00" * 29792],
        ]
        n10_win = copy.deepcopy(win_acme)
        n10_win[10] = [["rust:compile"], [], [junk_vote], "emergency"]
        n10_land = [lg_id, n10_win, "usr_alice", "usr_alice", "idem_land_a", None, None]
        rh_n10 = req_hash_entry("acme", 17, n10_land)
        n10_land[5] = rh_n10
        n10_land[6] = sign_direct_cauth(alice_slh, "acme", 17, "usr_alice", "idem_land_a", rh_n10)
        n10_f = copy.deepcopy(frames[:9])
        n10_f[8] = sign_frame(8, n10_f[7]["fdig"], 1, "node_primary", 1290, [["acme", 17, n10_land], frames[8]["entries"][1]], node1_mldsa, wdir, repo_seeds)
        must_reject("N10: PolicyOverride with all-zero signature", lambda: verify_history_2050(g0_dig, to_raw_ff(n10_f), p1_packs, None, wdir), "OpenSSL PQC signature verification failed")

        # N11: PublishCheckpoint wrong tip_frame_digest
        n11_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_100, [[None, 9, [3, [1, b"\x01" * 32], sid1, sid1, 12_050, []]]], node2_mldsa, wdir, repo_seeds)
        must_reject("N11: PublishCheckpoint wrong tip_frame_digest", lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [n11_f16]), post_red_bytes, None, wdir), "tip_frame_digest")

        # N12: Non-consecutive sequence issue
        seq_b = [0, ["migrations", 7, "usr_alice", "usr_alice", "idem_s1", None, None]]
        rh_s1 = req_hash_entry("acme", 19, seq_b)
        seq_b[1][5] = rh_s1
        seq_b[1][6] = sign_direct_cauth(alice_slh, "acme", 19, "usr_alice", "idem_s1", rh_s1)
        n12_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_100, [["acme", 19, seq_b]], node2_mldsa, wdir, repo_seeds)
        must_reject("N12: sequence starts at 7 instead of 1", lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [n12_f16]), post_red_bytes, None, wdir), "non-consecutive")

        # N13: Second GenesisBootstrap at ordinal > 0
        n13_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_100, copy.deepcopy(frames[0]["entries"]), node2_mldsa, wdir, repo_seeds)
        must_reject("N13: second GenesisBootstrap at ordinal 16", lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [n13_f16]), post_red_bytes, None, wdir), "GenesisBootstrap")

        # N14: ModuleEvent with live valid token (`1000..100_000` > `12_100`!) and forged all-zero signature (`PS-WIRE-LOG-06`)
        bad_mod_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_100, [[
            "acme", 21, ["sys.task", 1, "task/1", cbor_encode([1, "claim", 1]), [], [], "idem_mod_1", [[t0_multi_tok], [[["src"], ["src/keys/prod"]]], [1, b"\x00" * 4627]]],
        ]], node2_mldsa, wdir, repo_seeds, check_disjoint=False)
        must_reject("N14: ModuleEvent with valid token and forged signature", lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [bad_mod_f16]), post_red_bytes, None, wdir), "wvn-mod-auth-v1")

        # N15: Re-uploading redacted secret after redaction
        reup_dp_b, _, reup_dp_m = build_pack("acme", 2, next_pack_ulid(2), [(blob_secret_id, 3, raw_secret)])
        reup_rc = cbor_encode([1, "acme", "chg_9", rev1_id, [rev1_id], [0, CborMap([])], tree1_id, intent1_id, True, 1, None, ["usr_alice", 0, "usr_alice", None, None, "thr_9", None, None], 12_100])
        reup_rid = domain_digest(b"wvn-rev-v1\x00", reup_rc, 1)
        reup_tp_b, _, reup_tp_m = build_pack("acme", 1, next_pack_ulid(2), [(reup_rid, 6, reup_rc)])
        reup_pub = ["chg_9", reup_rid, tree1_id, intent1_id, [], [reup_rid], 1, [reup_dp_m, reup_tp_m], "usr_alice", "usr_alice", "idem_9", None, None]
        rh_9 = req_hash_entry("acme", 10, reup_pub)
        reup_pub[11] = rh_9
        reup_pub[12] = sign_direct_cauth(alice_slh, "acme", 10, "usr_alice", "idem_9", rh_9)
        n15_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_100, [["acme", 10, reup_pub]], node2_mldsa, wdir, repo_seeds)
        must_reject("N15: re-uploading redacted secret", lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [n15_f16]), dict(post_red_bytes, **{reup_dp_m[0]: reup_dp_b, reup_tp_m[0]: reup_tp_b}), None, wdir), "ERR_REDACTED_CONTENT_REINTRODUCED")

        # N16: Autonomous PublishCheckpoint jumping > 1h (`PS-MUT-00`)
        n16_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_000 + 86_400_000, [[None, 9, [3, frames[2]["fdig"], sid1, sid1, 12_000, []]]], node2_mldsa, wdir, repo_seeds)
        must_reject("N16: autonomous PublishCheckpoint jumping 24h without client/admin signature", lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [n16_f16]), post_red_bytes, None, wdir), "ERR_AUTONOMOUS_CLOCK_JUMP_TOO_LARGE")

        # N17: Carol with no role on payroll attempting direct Submit (`PS-MUT-PUB-01`)
        carol_kp = PqcKeypair(1, b"carol_norole", wdir)
        f_carol = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_050, [[
            None, 3, [sign_op(alice_slh, 2, "usr_alice", "idem_carol", 12_010, 20_000, 3, ["usr_carol", 0, "usr_carol", [carol_kp.key_id, carol_kp.vk]])],
        ]], node2_mldsa, wdir, repo_seeds)
        car_rc = cbor_encode([1, "payroll", "chg_car", rev_pay_id, [], [0, CborMap([])], tree_pay_id, intent_pay_id, True, 1, None, ["usr_carol", 0, "usr_carol", None, None, "thr_car", None, None], 12_100])
        car_rid = domain_digest(b"wvn-rev-v1\x00", car_rc, 1)
        car_tp_b, _, car_tp_m = build_pack("payroll", 1, next_pack_ulid(2), [(car_rid, 6, car_rc)])
        car_pub = ["chg_car", car_rid, tree_pay_id, intent_pay_id, [], [car_rid], 1, [car_tp_m], "usr_carol", "usr_carol", "idem_cpub", None, None]
        rh_car = req_hash_entry("payroll", 10, car_pub)
        car_pub[11] = rh_car
        car_pub[12] = sign_direct_cauth(carol_kp, "payroll", 10, "usr_carol", "idem_cpub", rh_car)
        f_carol2 = sign_frame(17, f_carol["fdig"], 2, "node_standby", 12_100, [["payroll", 10, car_pub]], node2_mldsa, wdir, repo_seeds)
        must_reject("N17: principal with no role on payroll attempting direct Submit", lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [f_carol, f_carol2]), dict(post_red_bytes, **{car_tp_m[0]: car_tp_b}), None, wdir), "lacks required role")

        # N18..N24: Raw-store forgery, revoked key approval, unknown tag 99, runner-signed bundle, ancestor revocation, sibling packs, ScopeTag censoring
        attacker_kp = PqcKeypair(1, b"mallory_attacker", wdir)
        bad_f = sign_frame(15, frames[14]["fdig"], 1, "node_primary", 1450, [copy.deepcopy(frames[11]["entries"][0])], attacker_kp, wdir, repo_seeds)
        must_reject("N18: raw-store forged frame", lambda: verify_history_2050(g0_dig, raw_filtered[:15] + [[bad_f["hdr_cbor"], bad_f["writer_key_id"], bad_f["writer_sig"], [[0, frames[11]["entries"][0]]]]], post_red_bytes, None, wdir), "writer_key_id")

        rev_bob_cmd = sign_op(alice_slh, 1, "usr_alice", "idem_rev_bobk", 1214, 5000, 8, [[0, bob_mldsa.key_id], "compromised"])
        e3_frames = frames[:5]
        e3_frames.append(sign_frame(5, e3_frames[-1]["fdig"], 1, "node_primary", 1215, [[None, 8, [rev_bob_cmd]]], node1_mldsa, wdir, repo_seeds))
        e3_frames.append(sign_frame(6, e3_frames[-1]["fdig"], 1, "node_primary", 1220, frames[5]["entries"], node1_mldsa, wdir, repo_seeds))
        must_reject("N19: approval signed with revoked key", lambda: verify_history_2050(g0_dig, to_raw_ff(e3_frames), {dp1_meta[0]: dp1_bytes, tp1_meta[0]: tp1_bytes, dp_pay_meta[0]: dp_pay_bytes, tp_pay_meta[0]: tp_pay_bytes}, None, wdir), "revoked")

        e4_f = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_100, [[None, 99, ["future_payload"]]], node2_mldsa, wdir, repo_seeds, check_disjoint=False)
        sm4, pg4, ff4, pb4 = export_portable_bundle(frames + [e4_f], post_red_metas, post_red_bytes, red_list, "acme", alice_slh, wdir, retired_refs=rrefs_list)
        must_reject("N20: unknown LogEntry tag 99", lambda: verify_portable_bundle_2050(g0_dig, sm4, pg4, ff4, pb4, wdir), "unknown LogEntry tag")

        sm5, pg5, ff5, pb5 = export_portable_bundle(frames, post_red_metas, post_red_bytes, red_list, None, run2_mldsa, wdir, retired_refs=rrefs_list)
        must_reject("N21: bundle manifest signed by build runner", lambda: verify_portable_bundle_2050(g0_dig, sm5, pg5, ff5, pb5, wdir), "bundle manifest signer")

        iss_map = {dig_tuple(iss_slh.key_id): ("iss_main", iss_slh.vk)}
        must_reject("N22a: grandchild token after root revocation", lambda: verify_token_chain_2050([t0_multi_tok, t1_sub_tok], opened_acme_2, "acme", repo_seeds, 1, iss_map, set(), set(), set(), {t0_multi_id}, 2000, wdir), "ancestor token revoked")
        rc_wide = [compute_tok_repo_grant_commit("acme", t0_multi_id, ["srcx"], ["src/keys"], repo_seeds, 1)]
        t1_wide_c = cbor_encode([1, t1_sub_id, [t0_multi_id], agt_mldsa.key_id, None, "agt_sub", 0, "usr_alice", "codex", "thr_sub_1", rc_wide, 0b1001, 1100, 8000])
        t1_wide_tok = [t1_wide_c, agt_mldsa.sign(b"wvn-cap-token-v1\x00", t1_wide_c, wdir)]
        must_reject("N22b: child token widening allow_write_paths to srcx", lambda: verify_token_chain_2050([t0_multi_tok, t1_wide_tok], [[["src"], ["src/keys/prod"]], [["srcx"], ["src/keys"]]], "acme", repo_seeds, 1, iss_map, set(), set(), set(), set(), 2000, wdir), "widened allow_write_paths")

        e7_f6 = sign_frame(6, frames[5]["fdig"], 1, "node_primary", 1260, [
            ["acme", 14, [sid1, o1, 0, rid1, None, [tp_ev1_m, tp_ev2_m]]],
            ["acme", 14, [sid2, o2, 0, rid2, None, []]],
        ], node1_mldsa, wdir, repo_seeds)
        must_reject("N23: settlement relying on sibling co-framed added_packs", lambda: verify_history_2050(g0_dig, to_raw_ff(frames[:6] + [e7_f6]), {dp1_meta[0]: dp1_bytes, tp1_meta[0]: tp1_bytes, tp_ev1_m[0]: tp_ev1_b, tp_ev2_m[0]: tp_ev2_b, dp_pay_meta[0]: dp_pay_bytes, tp_pay_meta[0]: tp_pay_bytes}, None, wdir), "missing .widx closure")

        sm8a, pg8a, ff8a, pb8a = export_portable_bundle(frames, post_red_metas, post_red_bytes, red_list, "acme", alice_slh, wdir, retired_refs=rrefs_list)
        ff8a[3][3][0] = [1, [frames[3]["scope_tags"][0], frames[3]["body_digests"][0]]]
        must_reject("N24a: global null entry hidden behind stub", lambda: verify_portable_bundle_2050(g0_dig, sm8a, pg8a, ff8a, pb8a, wdir), "ILLEGAL OMISSION")
        sm8b, pg8b, ff8b, pb8b = export_portable_bundle(frames, post_red_metas, post_red_bytes, red_list, "acme", alice_slh, wdir, retired_refs=rrefs_list)
        ff8b[13][3][0] = [1, [frames[13]["scope_tags"][0], frames[13]["body_digests"][0]]]
        must_reject("N24b: own-repo acme entry hidden behind stub", lambda: verify_portable_bundle_2050(g0_dig, sm8b, pg8b, ff8b, pb8b, wdir), "ILLEGAL OMISSION")

        # N25: Substituting a different policy in CommitLanding than .wvn/policy.cbor in Tree (`PS-MUT-LAND-01`)
        n25_win = copy.deepcopy(win_acme)
        n25_win[4] = BOOTSTRAP_POLICY_ID  # tree1 has policy_id in .wvn/policy.cbor!
        n25_land = [lg_id, n25_win, "usr_alice", "usr_alice", "idem_land_a", None, None]
        rh_n25 = req_hash_entry("acme", 17, n25_land)
        n25_land[5] = rh_n25
        n25_land[6] = sign_direct_cauth(alice_slh, "acme", 17, "usr_alice", "idem_land_a", rh_n25)
        n25_f = copy.deepcopy(frames[:9])
        n25_f[8] = sign_frame(8, n25_f[7]["fdig"], 1, "node_primary", 1290, [["acme", 17, n25_land], frames[8]["entries"][1]], node1_mldsa, wdir, repo_seeds)
        must_reject("N25: CommitLanding c_policy_digest differs from .wvn/policy.cbor in Tree", lambda: verify_history_2050(g0_dig, to_raw_ff(n25_f), p1_packs, None, wdir), ".wvn/policy.cbor")

        # N26: Sibling-pack borrow hidden behind later ConsolidatePacks
        n26_f6 = sign_frame(6, frames[5]["fdig"], 1, "node_primary", 1260, [
            ["acme", 14, [sid1, o1, 0, rid1, None, [tp_ev1_m, tp_ev2_m]]],
            ["acme", 14, [sid2, o2, 0, rid2, None, [tp_ev3_m]]],
            ["acme", 14, [sid3, o3, 1, None, None, []]],
        ], node1_mldsa, wdir, repo_seeds)
        n26_frames = copy.deepcopy(frames[:6]) + [n26_f6]
        for j in range(7, 16):
            ep_j = frames[j]["hdr"][3]
            nd_j = frames[j]["hdr"][4]
            kp_j = node1_mldsa if ep_j == 1 else node2_mldsa
            n26_frames.append(sign_frame(j, n26_frames[j - 1]["fdig"], ep_j, nd_j, frames[j]["hdr"][5], frames[j]["entries"], kp_j, wdir, repo_seeds))
        n26_f16 = sign_frame(16, n26_frames[-1]["fdig"], 2, "node_standby", 12_100, [[
            "acme", 21, ["sys.packs", 1, "consolidate/1", b"", [cb_meta], old_ev_refs, "idem_cons_n26", None],
        ]], node2_mldsa, wdir, repo_seeds)
        must_reject("N26: post-consolidation sibling-pack borrow rejected via RetiredWidx", lambda: verify_history_2050(g0_dig, to_raw_ff(n26_frames + [n26_f16]), p3_packs, None, wdir), "missing .widx closure in original isolated cut")

        # N27: Settlement lease_inputs disagrees with origin.request_hash (`C03`)
        bad_li_q = copy.deepcopy(li_q)
        bad_li_q[1] = None
        bad_q_scbor = cbor_encode([
            1, oq, bad_li_q, [1, [1, cand_merged_t, None, cspec_compile_id, sdig_merged, qt_vec, 101, True, True, 0, None, blob_diag_neg_id]],
        ])
        bad_q_sid = domain_digest(b"wvn-settlement-v1\x00", bad_q_scbor, 1)
        bad_q_pb, _, bad_q_pm = build_pack("acme", 1, next_pack_ulid(2), [
            (bad_q_sid, 8, cbor_encode([bad_q_scbor, run2_mldsa.sign(b"wvn-settlement-v1\x00", bad_q_scbor, wdir)])),
        ])
        n27_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_100, [[
            "acme", 14, [bad_q_sid, oq, 1, None, qt_vec, [bad_q_pm]],
        ]], node2_mldsa, wdir, repo_seeds)
        must_reject("N27: settlement lease_inputs disagrees with origin.request_hash", lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [n27_f16]), dict(post_red_bytes, **{bad_q_pm[0]: bad_q_pb}), None, wdir), "origin.request_hash")

        # N28a: Co-framing PublishRevision(CallerAuth=token) with RevokeIdentity(token)
        rev_t0_cmd = sign_op(alice_slh, 2, "usr_alice", "idem_rev_t0", 12_050, 20_000, 8, [[3, t0_multi_id], "revoked_token"])
        ca_tok_9 = sign_token_cauth([t0_multi_tok], [[["src"], ["src/keys/prod"]]], agt_mldsa, "acme", 10, "agt_rev", "usr_alice", "idem_9t", rh_9)
        must_reject(
            "N28a: co-framing PublishRevision(CallerAuth=token) with RevokeIdentity(token)",
            lambda: assert_frame_disjoint([
                [None, 8, [rev_t0_cmd]],
                ["acme", 10, ["chg_9", reup_rid, tree1_id, intent1_id, [], [reup_rid], 1, [reup_tp_m], "agt_rev", "usr_alice", "idem_9t", rh_9, ca_tok_9]],
            ], iss_owner_map),
            "footprint conflict",
        )

        # N28b: Co-framing delegated IssueSequence with RevokeIdentity(TokenIssuer "iss_main") (`PS-MUT-00`, `KeyOwner(1, iss_id)`)!
        rev_iss_cmd = sign_op(alice_slh, 2, "usr_alice", "idem_rev_iss", 12_050, 20_000, 8, [[4, "iss_main"], "revoked_issuer"])
        seq_tok_b = [0, ["migrations", 1, "agt_rev", "usr_alice", "idem_st1", None, None]]
        rh_st1 = req_hash_entry("acme", 19, seq_tok_b)
        seq_tok_b[1][5] = rh_st1
        seq_tok_b[1][6] = sign_token_cauth([t0_multi_tok], [[["src"], ["src/keys/prod"]]], agt_mldsa, "acme", 19, "agt_rev", "usr_alice", "idem_st1", rh_st1)
        must_reject(
            "N28b: co-framing delegated IssueSequence with RevokeIdentity(TokenIssuer)",
            lambda: assert_frame_disjoint([
                [None, 8, [rev_iss_cmd]],
                ["acme", 19, seq_tok_b],
            ], iss_owner_map),
            "footprint conflict",
        )

        # N29: RedactContent targeting TreePack IntentRecord (kind 7) rejected (`RedactionAuthority.dataOnly`)
        tp1_ref, tp1_raw_widx = extract_retired_pack_ref(tp1_bytes, tp1_meta)
        tp1_no_int_b, _, tp1_no_int_m = build_pack("acme", 1, next_pack_ulid(2), [
            (empty_tree_id, 1, empty_tree_cbor), (wvn_dir_id, 1, wvn_dir_cbor), (tree1_id, 1, tree1_cbor),
            (manifest_id, 2, manifest_cbor), (rev1_id, 6, rev1_cbor),
            (policy_id, 13, policy_cbor, 0x01, None), (fcp0_id, 15, fcp0_cbor), (tp1_meta[3], 16, tp1_raw_widx),
        ])
        bad_rv7 = sign_op(alice_slh, 2, "usr_alice", "idem_bad_r7", 12_050, 20_000, 20, ["acme", [intent1_id], [tp1_no_int_m], [tp1_ref], 2])
        n29_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_100, [[
            "acme", 20, [[intent1_id], [tp1_no_int_m], [tp1_ref], 2, [bad_rv7]],
        ]], node2_mldsa, wdir, repo_seeds)
        n29_packs = dict(post_red_bytes)
        n29_packs.pop(tp1_meta[0])
        n29_packs[tp1_no_int_m[0]] = tp1_no_int_b
        must_reject("N29: RedactContent targeting TreePack IntentRecord (kind 7)", lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [n29_f16]), n29_packs, None, wdir), "non-DataPack kind")

        # N30: Forged RetiredPackRef widx_digest claiming a pack held a file that was never uploaded (`PS-MUT-GC-01`)
        forged_dp_b, _, forged_dp_m = build_pack("payroll", 2, next_pack_ulid(2), [(blob_pay_id, 3, raw_pay), (leak_dig, 3, leak_raw)])
        _, forged_widx = extract_retired_pack_ref(forged_dp_b, forged_dp_m)
        forged_ref = ["payroll", dp_pay_meta[0], 2, 1, forged_dp_m[3]]  # lies about dp_pay_meta's widx_digest!
        forged_ret_tp_b, _, forged_ret_tp_m = build_pack("payroll", 1, next_pack_ulid(2), [(forged_dp_m[3], 16, forged_widx)])
        forged_vote = sign_op(alice_slh, 2, "usr_alice", "idem_forged_widx", 12_050, 20_000, 20, ["payroll", [leak_dig], [forged_ret_tp_m], [forged_ref], 0])
        n30_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_100, [[
            "payroll", 20, [[leak_dig], [forged_ret_tp_m], [forged_ref], 0, [forged_vote]],
        ]], node2_mldsa, wdir, repo_seeds)
        n30_packs = dict(post_red_bytes, **{forged_ret_tp_m[0]: forged_ret_tp_b})
        n30_packs.pop(dp_pay_meta[0])
        must_reject("N30: forged RetiredPackRef widx_digest rejected against CatalogedPackMeta", lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [n30_f16]), n30_packs, None, wdir), "widx_digest disagrees")

        # N31: Co-framing two QueueOp::Enqueue entries across different branches of same repo rejected (`PS-MUT-00`, `RepoQueueSeq`)
        enq_m = [[0, [1, "main", "chg_01", rev1_id, None, None]], "usr_alice", "usr_alice", "idem_eq_m", None, None]
        enq_m[4] = req_hash_entry("acme", 16, enq_m)
        enq_m[5] = sign_direct_cauth(alice_slh, "acme", 16, "usr_alice", "idem_eq_m", enq_m[4])
        enq_r = [[0, [2, "release", "chg_02", rev1_id, None, None]], "usr_bob", "usr_bob", "idem_eq_r", None, None]
        enq_r[4] = req_hash_entry("acme", 16, enq_r)
        enq_r[5] = sign_direct_cauth(bob_mldsa, "acme", 16, "usr_bob", "idem_eq_r", enq_r[4])
        must_reject(
            "N31: co-framing two QueueOp::Enqueue entries across different branches of same repo",
            lambda: assert_frame_disjoint([["acme", 16, enq_m], ["acme", 16, enq_r]], iss_owner_map),
            "footprint conflict",
        )

        # N32: Co-framing CommitLanding relying on run_1 receipt with SetRunnerRepo(allow=false, "acme", "run_1") (`PS-MUT-00`, `RunnerRepo` dependency)
        revoke_run_repo = sign_op(alice_slh, 2, "usr_alice", "idem_rev_run_acme", 12_050, 20_000, 7, [1, [False, "acme", "run_1"]])
        must_reject(
            "N32: co-framing CommitLanding with SetRunnerRepo(allow=false) on receipt signer runner",
            lambda: assert_frame_disjoint(
                [frames[8]["entries"][0], ["acme", 7, [revoke_run_repo]]],
                iss_owner_map,
                {("acme", rid1[1]): [("run_1", dig_tuple(run2_mldsa.key_id))]},
            ),
            "footprint conflict",
        )

        # N33: Duplicate ExternalEffect DispatchStatefulJob without logged NeverStarted settlement
        n33_f17 = sign_frame(17, p5_f16["fdig"], 2, "node_standby", 12_080, [["acme", 13, [o_ext2, li_ext1]]], node2_mldsa, wdir, repo_seeds)
        must_reject("N33: duplicate ExternalEffect dispatch without NeverStarted", lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p5_f16, n33_f17]), post_red_bytes, None, wdir), "NeverStarted")

        # N34: Cross-repo IrreversibleStateKey (`web` claiming `payroll` migration key)
        bad_eff = [1, [["payroll", None, 0, "0001_init"], digest_obj(b"eff", 1), None, None, "usr_alice", "usr_alice", "idem_eff_x", None, None]]
        bad_eff[1][7] = req_hash_entry("acme", 19, bad_eff)
        bad_eff[1][8] = sign_direct_cauth(alice_slh, "acme", 19, "usr_alice", "idem_eff_x", bad_eff[1][7])
        n34_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_100, [["acme", 19, bad_eff]], node2_mldsa, wdir, repo_seeds)
        must_reject("N34: cross-repo IrreversibleStateKey", lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [n34_f16]), post_red_bytes, None, wdir), "IrreversibleStateKey.repo_id")

        # N35: PublishRevision claiming new_status == 5 (Landed)
        bad_st_pub = copy.deepcopy(pub_body_p)
        bad_st_pub[6] = 5
        bad_st_pub[11] = req_hash_entry("payroll", 10, bad_st_pub)
        bad_st_pub[12] = sign_direct_cauth(alice_slh, "payroll", 10, "usr_alice", "idem_pub_p", bad_st_pub[11])
        n35_f = copy.deepcopy(frames[:5])
        n35_f[4] = sign_frame(4, frames[3]["fdig"], 1, "node_primary", 1210, [frames[4]["entries"][0], ["payroll", 10, bad_st_pub]], node1_mldsa, wdir, repo_seeds)
        must_reject("N35: PublishRevision claiming new_status=5 (Landed)", lambda: verify_history_2050(g0_dig, to_raw_ff(n35_f), {dp1_meta[0]: dp1_bytes, tp1_meta[0]: tp1_bytes, dp_pay_meta[0]: dp_pay_bytes, tp_pay_meta[0]: tp_pay_bytes}, None, wdir), "new_status")

        # N36: Tampered pinned_pack_keys in CommitLanding rejected
        n36_win = copy.deepcopy(win_pay)
        n36_win[9] = [copy.deepcopy(dp_pay_meta)]
        n36_win[9][0][6] += 1  # falsify size_bytes in pinned_pack_keys
        n36_land = [lg_id, n36_win, "usr_alice", "usr_alice", "idem_land_p", None, None]
        n36_land[5] = req_hash_entry("payroll", 17, n36_land)
        n36_land[6] = sign_direct_cauth(alice_slh, "payroll", 17, "usr_alice", "idem_land_p", n36_land[5])
        n36_f = copy.deepcopy(frames[:9])
        n36_f[8] = sign_frame(8, n36_f[7]["fdig"], 1, "node_primary", 1290, [frames[8]["entries"][0], ["payroll", 17, n36_land]], node1_mldsa, wdir, repo_seeds)
        must_reject("N36: falsified pinned_pack_keys metadata in CommitLanding", lambda: verify_history_2050(g0_dig, to_raw_ff(n36_f), p1_packs, None, wdir), "pinned_pack_keys")

        # P6..P10 & N37..N43: End-to-End 3-Way Restack + ProseGuard + Revert + QueueGroup + ConsumerOverride + WithdrawApprovals + AdvanceClock
        pay2_raw = b"band_1=100\nband_2=200\n"
        pay2_bid = digest_obj(pay2_raw, 1)
        pay_readme1_raw = b"# Payroll\n\nInitial bands.\n"
        pay_readme1_bid = digest_obj(pay_readme1_raw, 1)
        pay_readme2_raw = b"# Payroll\n\nInitial bands updated prose after restack.\n"
        pay_readme2_bid = digest_obj(pay_readme2_raw, 1)
        pay_t2_ap_c = cbor_encode([1, False, False, [
            ["README.md", [0, [pay_readme1_bid, pay_readme1_bid, False, False, len(pay_readme1_raw)]]],
            ["bands.txt", [0, [blob_pay_id, blob_pay_id, False, False, len(raw_pay)]]],
        ]])
        pay_t2_ap_id = domain_digest(b"wvn-tree-v1\x00", pay_t2_ap_c, 1)
        pay_t_mid_c = cbor_encode([1, False, False, [
            ["bands.txt", [0, [pay2_bid, pay2_bid, False, False, len(pay2_raw)]]],
        ]])
        pay_t_mid_id = domain_digest(b"wvn-tree-v1\x00", pay_t_mid_c, 1)
        pay_t2_land_c = cbor_encode([1, False, False, [
            ["README.md", [0, [pay_readme2_bid, pay_readme2_bid, False, False, len(pay_readme2_raw)]]],
            ["bands.txt", [0, [pay2_bid, pay2_bid, False, False, len(pay2_raw)]]],
        ]])
        pay_t2_land_id = domain_digest(b"wvn-tree-v1\x00", pay_t2_land_c, 1)
        pay_pol_prose_cbor = cbor_encode([
            1, [0], 1, [], [], CborMap([]), CborMap([]),
            CborMap([("main", [True, True, 8, 4, 1, [0, 1, 2], True, True, [], [], ["ast:markdown_docs_only"]])]),
            CborMap([]), [], [],
        ])
        pay_pol_prose_id = domain_digest(b"wvn-policy-v1\x00", pay_pol_prose_cbor, 1)
        pay_pol_prose_bid = digest_obj(pay_pol_prose_cbor, 1)
        pay_wvn_c = cbor_encode([1, False, False, [["policy.cbor", [0, [pay_pol_prose_bid, pay_pol_prose_bid, False, False, len(pay_pol_prose_cbor)]]]]])
        pay_wvn_id = domain_digest(b"wvn-tree-v1\x00", pay_wvn_c, 1)
        pay_t_mid_pol_c = cbor_encode([1, False, False, [
            [".wvn", [2, [pay_wvn_id, False, False]]],
            ["bands.txt", [0, [pay2_bid, pay2_bid, False, False, len(pay2_raw)]]],
        ]])
        pay_t_mid_pol_id = domain_digest(b"wvn-tree-v1\x00", pay_t_mid_pol_c, 1)
        pay_t_proj_c = cbor_encode([1, False, False, [
            [".wvn", [2, [pay_wvn_id, False, False]]],
            ["README.md", [0, [pay_readme1_bid, pay_readme1_bid, False, False, len(pay_readme1_raw)]]],
            ["bands.txt", [0, [pay2_bid, pay2_bid, False, False, len(pay2_raw)]]],
        ]])
        pay_t_proj_id = domain_digest(b"wvn-tree-v1\x00", pay_t_proj_c, 1)
        pay_t2_land_pol_c = cbor_encode([1, False, False, [
            [".wvn", [2, [pay_wvn_id, False, False]]],
            ["README.md", [0, [pay_readme2_bid, pay_readme2_bid, False, False, len(pay_readme2_raw)]]],
            ["bands.txt", [0, [pay2_bid, pay2_bid, False, False, len(pay2_raw)]]],
        ]])
        pay_t2_land_pol_id = domain_digest(b"wvn-tree-v1\x00", pay_t2_land_pol_c, 1)
        r_mid_c = cbor_encode([
            1, "payroll", "chg_pay_mid", rev_pay_id, [],
            [0, CborMap([
                (".wvn/policy.cbor", [0, [pay_pol_prose_bid, pay_pol_prose_bid, False, False, len(pay_pol_prose_cbor), None, None]]),
                ("bands.txt", [0, [pay2_bid, pay2_bid, False, False, len(pay2_raw), None, None]]),
            ])],
            pay_t_mid_pol_id, intent_pay_id, True, 1, None,
            ["usr_alice", 0, "usr_alice", None, None, "thr_pmid", None, None], 12_100,
        ])
        r_mid_id = domain_digest(b"wvn-rev-v1\x00", r_mid_c, 1)
        r_c2_ap_c = cbor_encode([
            1, "payroll", "chg_pay_2", rev_pay_id, [],
            [0, CborMap([("README.md", [0, [pay_readme1_bid, pay_readme1_bid, False, False, len(pay_readme1_raw), None, None]])])],
            pay_t2_ap_id, intent_pay_id, True, 1, None,
            ["usr_alice", 0, "usr_alice", None, None, "thr_p2a", None, None], 12_105,
        ])
        r_c2_ap_id = domain_digest(b"wvn-rev-v1\x00", r_c2_ap_c, 1)
        r_c2_land_c = cbor_encode([
            1, "payroll", "chg_pay_2", r_mid_id, [r_c2_ap_id],
            [0, CborMap([("README.md", [0, [pay_readme2_bid, pay_readme2_bid, False, False, len(pay_readme2_raw), None, None]])])],
            pay_t2_land_pol_id, intent_pay_id, True, 2, None,
            ["usr_alice", 0, "usr_alice", None, None, "thr_p2b", None, None], 12_140,
        ])
        r_c2_land_id = domain_digest(b"wvn-rev-v1\x00", r_c2_land_c, 1)
        r_rev_mid_c = cbor_encode([
            1, "payroll", "chg_pay_rev", r_c2_land_id, [],
            [0, CborMap([("README.md", [4, []])])],
            pay_t_mid_pol_id, intent_pay_id, True, 6, None,
            ["usr_alice", 0, "usr_alice", None, None, "thr_prev", None, None], 12_200,
        ])
        r_rev_mid_id = domain_digest(b"wvn-rev-v1\x00", r_rev_mid_c, 1)
        dp_p6_b, _, dp_p6_m = build_pack("payroll", 2, next_pack_ulid(2), [
            (pay2_bid, 3, pay2_raw), (pay_readme1_bid, 3, pay_readme1_raw),
            (pay_readme2_bid, 3, pay_readme2_raw), (pay_pol_prose_bid, 3, pay_pol_prose_cbor),
        ])
        tp_p6_b, _, tp_p6_m = build_pack("payroll", 1, next_pack_ulid(2), [
            (pay_wvn_id, 1, pay_wvn_c), (pay_t2_ap_id, 1, pay_t2_ap_c),
            (pay_t_mid_id, 1, pay_t_mid_c), (pay_t2_land_id, 1, pay_t2_land_c),
            (pay_t_mid_pol_id, 1, pay_t_mid_pol_c), (pay_t2_land_pol_id, 1, pay_t2_land_pol_c),
            (r_mid_id, 6, r_mid_c), (r_c2_ap_id, 6, r_c2_ap_c),
            (r_c2_land_id, 6, r_c2_land_c), (r_rev_mid_id, 6, r_rev_mid_c),
            (pay_pol_prose_id, 13, pay_pol_prose_cbor),
        ])
        pub_pmid = ["chg_pay_mid", r_mid_id, pay_t_mid_pol_id, intent_pay_id, [], [r_mid_id], 1, [dp_p6_m, tp_p6_m], "usr_alice", "usr_alice", "idem_pmid", None, None]
        pub_pmid[11] = req_hash_entry("payroll", 10, pub_pmid)
        pub_pmid[12] = sign_direct_cauth(alice_slh, "payroll", 10, "usr_alice", "idem_pmid", pub_pmid[11])
        pub_p2a = ["chg_pay_2", r_c2_ap_id, pay_t2_ap_id, intent_pay_id, [], [r_c2_ap_id], 1, [], "usr_alice", "usr_alice", "idem_p2a", None, None]
        pub_p2a[11] = req_hash_entry("payroll", 10, pub_p2a)
        pub_p2a[12] = sign_direct_cauth(alice_slh, "payroll", 10, "usr_alice", "idem_p2a", pub_p2a[11])
        ap_pmid_c = cbor_encode([1, "payroll", "chg_pay_mid", "main", r_mid_id, pay_t_mid_pol_id, tree_pay_id, "usr_bob", "usr_bob", 0, "thr_bpmid", 12_110])
        sap_pmid = [ap_pmid_c, [0, bob_mldsa.key_id], bob_mldsa.sign(b"wvn-approval-v1\x00", ap_pmid_c, wdir)]
        # Policy-owner approval on chg_pay_mid by usr_alice? Wait: usr_alice authored chg_pay_mid; under BootstrapPolicy independent_sponsor_approval=False!
        ap_pmid_owner_c = cbor_encode([1, "payroll", "chg_pay_mid", "main", r_mid_id, pay_t_mid_pol_id, tree_pay_id, "usr_alice", "usr_alice", 0, "thr_apmid_own", 12_111])
        # Actually BootstrapPolicy has policy_owners=[0] (GlobalAdmin) and independent_sponsor_approval=False, so if usr_bob authored chg_pay_mid, usr_alice can approve BOTH item AND policy!
        # Let's check: usr_alice authored chg_pay_mid with thr_pmid, so usr_alice cannot self-approve! Let's grant usr_bob GlobalAdmin OR have usr_bob author chg_pay_mid, chg_pay_2, chg_pay_rev!
        r_mid_b_c = cbor_encode([
            1, "payroll", "chg_pay_mid", rev_pay_id, [],
            [0, CborMap([
                (".wvn/policy.cbor", [0, [pay_pol_prose_bid, pay_pol_prose_bid, False, False, len(pay_pol_prose_cbor), None, None]]),
                ("bands.txt", [0, [pay2_bid, pay2_bid, False, False, len(pay2_raw), None, None]]),
            ])],
            pay_t_mid_pol_id, intent_pay_id, True, 1, None,
            ["usr_bob", 0, "usr_bob", None, None, "thr_pmid", None, None], 12_100,
        ])
        r_mid_b_id = domain_digest(b"wvn-rev-v1\x00", r_mid_b_c, 1)
        r_c2_b_ap_c = cbor_encode([
            1, "payroll", "chg_pay_2", rev_pay_id, [],
            [0, CborMap([("README.md", [0, [pay_readme1_bid, pay_readme1_bid, False, False, len(pay_readme1_raw), None, None]])])],
            pay_t2_ap_id, intent_pay_id, True, 1, None,
            ["usr_bob", 0, "usr_bob", None, None, "thr_p2a", None, None], 12_105,
        ])
        r_c2_b_ap_id = domain_digest(b"wvn-rev-v1\x00", r_c2_b_ap_c, 1)
        r_c2_b_land_c = cbor_encode([
            1, "payroll", "chg_pay_2", r_mid_b_id, [r_c2_b_ap_id],
            [0, CborMap([("README.md", [0, [pay_readme2_bid, pay_readme2_bid, False, False, len(pay_readme2_raw), None, None]])])],
            pay_t2_land_pol_id, intent_pay_id, True, 2, None,
            ["usr_bob", 0, "usr_bob", None, None, "thr_p2b", None, None], 12_140,
        ])
        r_c2_b_land_id = domain_digest(b"wvn-rev-v1\x00", r_c2_b_land_c, 1)
        r_rev_b_c = cbor_encode([
            1, "payroll", "chg_pay_rev", r_c2_b_land_id, [],
            [0, CborMap([("README.md", [4, []])])],
            pay_t_mid_pol_id, intent_pay_id, True, 6, None,
            ["usr_bob", 0, "usr_bob", None, None, "thr_prev", None, None], 12_200,
        ])
        r_rev_b_id = domain_digest(b"wvn-rev-v1\x00", r_rev_b_c, 1)
        tp_p6b_b, _, tp_p6b_m = build_pack("payroll", 1, next_pack_ulid(2), [
            (pay_wvn_id, 1, pay_wvn_c), (pay_t_mid_pol_id, 1, pay_t_mid_pol_c),
            (r_mid_b_id, 6, r_mid_b_c), (pay_pol_prose_id, 13, pay_pol_prose_cbor),
        ])
        dp_p6_2a_b, _, dp_p6_2a_m = build_pack("payroll", 2, next_pack_ulid(2), [
            (pay_readme1_bid, 3, pay_readme1_raw),
        ])
        tp_p6_2a_b, _, tp_p6_2a_m = build_pack("payroll", 1, next_pack_ulid(2), [
            (pay_t2_ap_id, 1, pay_t2_ap_c), (r_c2_b_ap_id, 6, r_c2_b_ap_c),
        ])
        tp_p6_2b_b, _, tp_p6_2b_m = build_pack("payroll", 1, next_pack_ulid(2), [
            (pay_t_proj_id, 1, pay_t_proj_c), (pay_t2_land_pol_id, 1, pay_t2_land_pol_c),
            (r_c2_b_land_id, 6, r_c2_b_land_c),
        ])
        tp_p6_rev_b, _, tp_p6_rev_m = build_pack("payroll", 1, next_pack_ulid(2), [
            (r_rev_b_id, 6, r_rev_b_c),
        ])
        pub_b_mid = ["chg_pay_mid", r_mid_b_id, pay_t_mid_pol_id, intent_pay_id, [], [r_mid_b_id], 1, [dp_p6_m, tp_p6b_m], "usr_bob", "usr_bob", "idem_bmid", None, None]
        pub_b_mid[11] = req_hash_entry("payroll", 10, pub_b_mid)
        pub_b_mid[12] = sign_direct_cauth(bob_mldsa, "payroll", 10, "usr_bob", "idem_bmid", pub_b_mid[11])
        pub_b_2a = ["chg_pay_2", r_c2_b_ap_id, pay_t2_ap_id, intent_pay_id, [], [r_c2_b_ap_id], 1, [dp_p6_2a_m, tp_p6_2a_m], "usr_bob", "usr_bob", "idem_b2a", None, None]
        pub_b_2a[11] = req_hash_entry("payroll", 10, pub_b_2a)
        pub_b_2a[12] = sign_direct_cauth(bob_mldsa, "payroll", 10, "usr_bob", "idem_b2a", pub_b_2a[11])
        ap_b_mid_c = cbor_encode([1, "payroll", "chg_pay_mid", "main", r_mid_b_id, pay_t_mid_pol_id, tree_pay_id, "usr_alice", "usr_alice", 0, "thr_amid", 12_110])
        sap_b_mid = [ap_b_mid_c, [0, alice_slh.key_id], alice_slh.sign(b"wvn-approval-v1\x00", ap_b_mid_c, wdir)]
        # Approve chg_pay_2 BEFORE chg_pay_mid lands (base=tree_pay_id), then restack onto r_mid_b_id + edit README.md prose!
        ap_b_2a_c = cbor_encode([1, "payroll", "chg_pay_2", "main", r_c2_b_ap_id, pay_t2_ap_id, tree_pay_id, "usr_alice", "usr_alice", 0, "thr_a2a", 12_112])
        sap_b_2a = [ap_b_2a_c, [0, alice_slh.key_id], alice_slh.sign(b"wvn-approval-v1\x00", ap_b_2a_c, wdir)]
        win_pmid = [
            "payroll", "main", rev_pay_id, BOOTSTRAP_POLICY_ID, pay_pol_prose_id,
            [["chg_pay_mid", sap_b_mid, r_mid_b_id, rev_pay_id, pay_t_mid_pol_id, None, intent_pay_id, 12_120, True]],
            [], [], [], [dp_p6_m, tp_p6b_m], None, None,
        ]
        land_pmid = [encode_fixed_ulid(2, 8001), win_pmid, "usr_alice", "usr_alice", "idem_l_pmid", None, None]
        land_pmid[5] = req_hash_entry("payroll", 17, land_pmid)
        land_pmid[6] = sign_direct_cauth(alice_slh, "payroll", 17, "usr_alice", "idem_l_pmid", land_pmid[5])
        pub_b_2b = ["chg_pay_2", r_c2_b_land_id, pay_t2_land_pol_id, intent_pay_id, [r_c2_b_ap_id], [r_c2_b_land_id], 1, [tp_p6_2b_m], "usr_bob", "usr_bob", "idem_b2b", None, None]
        pub_b_2b[11] = req_hash_entry("payroll", 10, pub_b_2b)
        pub_b_2b[12] = sign_direct_cauth(bob_mldsa, "payroll", 10, "usr_bob", "idem_b2b", pub_b_2b[11])
        enq_b_2b = [[0, [1, "main", "chg_pay_2", r_c2_b_land_id, None, None]], "usr_bob", "usr_bob", "idem_enq_b2b", None, None]
        enq_b_2b[4] = req_hash_entry("payroll", 16, enq_b_2b)
        enq_b_2b[5] = sign_direct_cauth(bob_mldsa, "payroll", 16, "usr_bob", "idem_enq_b2b", enq_b_2b[4])
        # Land chg_pay_2 via WriterAutonomous (`auto_land == True` + active QueueEntry) using pre-restack sap_b_2a + CleanAutoRestack3Way + ProseGuard!
        win_p2 = [
            "payroll", "main", r_mid_b_id, pay_pol_prose_id, pay_pol_prose_id,
            [["chg_pay_2", sap_b_2a, r_c2_b_land_id, r_mid_b_id, pay_t2_land_pol_id, pay_t_proj_id, intent_pay_id, 12_160, True]],
            [], [], [], [dp_p6_m, tp_p6b_m, tp_p6_2b_m], None, None,
        ]
        land_p2 = [encode_fixed_ulid(2, 8002), win_p2, "node_standby", "node_standby", "idem_l_p2_auto", None, None]
        land_p2[5] = req_hash_entry("payroll", 17, land_p2)
        land_p2[6] = [2, []]
        # Then revert chg_pay_2 (`origin == 6`) with valid `RetractRecord`!
        pub_b_rev = ["chg_pay_rev", r_rev_b_id, pay_t_mid_pol_id, intent_pay_id, [], [r_rev_b_id], 1, [tp_p6_rev_m], "usr_bob", "usr_bob", "idem_brev", None, None]
        pub_b_rev[11] = req_hash_entry("payroll", 10, pub_b_rev)
        pub_b_rev[12] = sign_direct_cauth(bob_mldsa, "payroll", 10, "usr_bob", "idem_brev", pub_b_rev[11])
        ap_b_rev_c = cbor_encode([1, "payroll", "chg_pay_rev", "main", r_rev_b_id, pay_t_mid_pol_id, pay_t2_land_pol_id, "usr_alice", "usr_alice", 0, "thr_arev", 12_210])
        sap_b_rev = [ap_b_rev_c, [0, alice_slh.key_id], alice_slh.sign(b"wvn-approval-v1\x00", ap_b_rev_c, wdir)]
        win_prev = [
            "payroll", "main", r_c2_b_land_id, pay_pol_prose_id, pay_pol_prose_id,
            [["chg_pay_rev", sap_b_rev, r_rev_b_id, r_c2_b_land_id, pay_t_mid_pol_id, None, intent_pay_id, 12_220, True]],
            [], [], [], [dp_p6_m, tp_p6b_m, tp_p6_rev_m], None,
            [r_c2_b_land_id, [r_c2_b_land_id], [], True],
        ]
        land_prev = [encode_fixed_ulid(2, 8003), win_prev, "usr_alice", "usr_alice", "idem_l_prev", None, None]
        land_prev[5] = req_hash_entry("payroll", 17, land_prev)
        land_prev[6] = sign_direct_cauth(alice_slh, "payroll", 17, "usr_alice", "idem_l_prev", land_prev[5])
        adv_vote = sign_op(alice_slh, 2, "usr_alice", "idem_adv1", 12_225, 200_000_000, 9, [100_000_000, "resume_after_maintenance"])
        p6_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_105, [["payroll", 10, pub_b_mid], ["payroll", 10, pub_b_2a]], node2_mldsa, wdir, repo_seeds)
        p6_f17 = sign_frame(17, p6_f16["fdig"], 2, "node_standby", 12_115, [
            ["payroll", 12, [sap_b_mid, "idem_ap_bmid", req_hash_entry("payroll", 12, [sap_b_mid, "idem_ap_bmid", None])]],
            ["payroll", 12, [sap_b_2a, "idem_ap_b2a", req_hash_entry("payroll", 12, [sap_b_2a, "idem_ap_b2a", None])]],
        ], node2_mldsa, wdir, repo_seeds)
        p6_f18 = sign_frame(18, p6_f17["fdig"], 2, "node_standby", 12_120, [["payroll", 17, land_pmid]], node2_mldsa, wdir, repo_seeds)
        p6_f19 = sign_frame(19, p6_f18["fdig"], 2, "node_standby", 12_145, [["payroll", 10, pub_b_2b]], node2_mldsa, wdir, repo_seeds)
        p6_f20 = sign_frame(20, p6_f19["fdig"], 2, "node_standby", 12_150, [["payroll", 16, enq_b_2b]], node2_mldsa, wdir, repo_seeds)
        p6_f21 = sign_frame(21, p6_f20["fdig"], 2, "node_standby", 12_160, [["payroll", 17, land_p2]], node2_mldsa, wdir, repo_seeds)
        p6_f22 = sign_frame(22, p6_f21["fdig"], 2, "node_standby", 12_205, [["payroll", 10, pub_b_rev]], node2_mldsa, wdir, repo_seeds)
        p6_f23 = sign_frame(23, p6_f22["fdig"], 2, "node_standby", 12_220, [["payroll", 17, land_prev]], node2_mldsa, wdir, repo_seeds)
        p6_f24 = sign_frame(24, p6_f23["fdig"], 2, "node_standby", 100_000_000, [[None, 9, [23, p6_f22["fdig"], sid1, sid1, 100_000_000, [adv_vote]]]], node2_mldsa, wdir, repo_seeds)
        p6_packs = dict(post_red_bytes, **{
            dp_p6_m[0]: dp_p6_b, tp_p6b_m[0]: tp_p6b_b, dp_p6_2a_m[0]: dp_p6_2a_b,
            tp_p6_2a_m[0]: tp_p6_2a_b, tp_p6_2b_m[0]: tp_p6_2b_b, tp_p6_rev_m[0]: tp_p6_rev_b,
        })
        res_p6 = verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, p6_f20, p6_f21, p6_f22, p6_f23, p6_f24]), p6_packs, None, wdir)
        assert res_p6["branch_tips"][("payroll", "main")] == r_rev_b_id

        # N37: WithdrawApprovals (`ChangeLifecycle` action = 2) stops `CommitLanding` with stale pre-withdrawal `SignedApproval`!
        wd_body = ["chg_pay_2", 2, "usr_bob", "usr_bob", "idem_wd_p2", None, None]
        wd_body[5] = req_hash_entry("payroll", 11, wd_body)
        wd_body[6] = sign_direct_cauth(bob_mldsa, "payroll", 11, "usr_bob", "idem_wd_p2", wd_body[5])
        n37_land_direct = [encode_fixed_ulid(2, 8097), win_p2, "usr_alice", "usr_alice", "idem_l_p2_dir", None, None]
        n37_land_direct[5] = req_hash_entry("payroll", 17, n37_land_direct)
        n37_land_direct[6] = sign_direct_cauth(alice_slh, "payroll", 17, "usr_alice", "idem_l_p2_dir", n37_land_direct[5])
        n37_f19b = sign_frame(20, p6_f19["fdig"], 2, "node_standby", 12_150, [["payroll", 11, wd_body]], node2_mldsa, wdir, repo_seeds)
        n37_f20b = sign_frame(21, n37_f19b["fdig"], 2, "node_standby", 12_160, [["payroll", 17, n37_land_direct]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N37: WithdrawApprovals stops landing using pre-withdrawal SignedApproval",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, n37_f19b, n37_f20b]), p6_packs, None, wdir),
            "ERR_APPROVAL_WITHDRAWN",
        )

        # N38: Branch-mismatched `SignedApproval` (`target_branch = "dev"` replayed on `"main"`) rejected!
        ap_wrong_br_c = cbor_encode([1, "payroll", "chg_pay_2", "dev", r_c2_b_ap_id, pay_t2_ap_id, tree_pay_id, "usr_alice", "usr_alice", 0, "thr_awrong", 12_112])
        sap_wrong_br = [ap_wrong_br_c, [0, alice_slh.key_id], alice_slh.sign(b"wvn-approval-v1\x00", ap_wrong_br_c, wdir)]
        n38_win = copy.deepcopy(win_p2)
        n38_win[5][0][1] = sap_wrong_br
        n38_land = [encode_fixed_ulid(2, 8099), n38_win, "node_standby", "node_standby", "idem_l_p2_wrongbr", None, None]
        n38_land[5] = req_hash_entry("payroll", 17, n38_land)
        n38_land[6] = [2, []]
        n38_f21 = sign_frame(21, p6_f20["fdig"], 2, "node_standby", 12_160, [["payroll", 17, n38_land]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N38: SignedApproval for target_branch='dev' replayed on 'main'",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, p6_f20, n38_f21]), p6_packs, None, wdir),
            "target_branch",
        )

        # N39: PublishRevision with empty added_packs=[] rejected (`1..256` wire bound)
        n39_pub = copy.deepcopy(pub_b_2b)
        n39_pub[7] = []
        n39_pub[11] = req_hash_entry("payroll", 10, n39_pub)
        n39_pub[12] = sign_direct_cauth(bob_mldsa, "payroll", 10, "usr_bob", "idem_b2b", n39_pub[11])
        n39_f19 = sign_frame(19, p6_f18["fdig"], 2, "node_standby", 12_145, [["payroll", 10, n39_pub]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N39: PublishRevision with added_packs=[] rejected",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, n39_f19]), p6_packs, None, wdir),
            "added_packs must contain 1..256",
        )

        # N40: Agent child token impersonating root sponsor_id rejected
        t_imp_c = cbor_encode([
            1, b"\x55" * 16, [t0_multi_id], agt_mldsa.key_id, None,
            "usr_alice", 0, "usr_alice", "codex", "thr_imp",
            [compute_tok_repo_grant_commit("acme", b"\x55" * 16, ["src"], ["src/keys/prod"], repo_seeds, 1)],
            0b1001, 1100, 8000,
        ])
        t_imp_tok = [t_imp_c, agt_mldsa.sign(b"wvn-cap-token-v1\x00", t_imp_c, wdir)]
        must_reject(
            "N40: agent child token impersonating sponsor_id rejected",
            lambda: verify_token_chain_2050(
                [t0_multi_tok, t_imp_tok], opened_acme_2, "acme", repo_seeds, 1, iss_map,
                set(), set(), set(), set(), 2000, wdir,
                principal_kind={"usr_alice": 0}, principal_sponsor={"usr_alice": "usr_alice"},
                reserved_entity_ids={"usr_alice", "iss_main", "node_primary", "acme"},
            ),
            "ERR_PRINCIPAL_IMPERSONATION",
        )

        # N41: TOML 1.1-only escape / multiline inline table rejected deterministically
        must_reject("N41a: TOML 1.1-only \\x escape rejected", lambda: _reject_toml_1_1_only('k = "\\x41"\n'), "ERR_POLICY_TOML_INVALID")
        must_reject("N41b: TOML 1.1-only multiline inline table rejected", lambda: _reject_toml_1_1_only("t = {\n a = 1 }\n"), "ERR_POLICY_TOML_INVALID")

        # N42: 6-field LockfileGraph missing lockfile_blob_id or unclosed root_reachable rejected
        n42_n0 = [0, ["app", "0.1.0", "Cargo.toml"]]
        n42_n1 = [1, ["serde", "1.0.0", "registry+https://x", "aa" * 32]]
        n42_id0 = lock_node_id_local("app", "0.1.0", "Cargo.toml")
        n42_id1 = lock_node_id_ext("serde", "1.0.0", "registry+https://x", "aa" * 32)
        n42_unclosed = cbor_encode([1, 0, digest_obj(b"lock", 1), [n42_n0, n42_n1], [[n42_id0, n42_id1, 0]], [n42_id0]])
        assert not _decode_cbor_lockfile_graph(n42_unclosed, 0)[5]
        neg_checks_passed[0] += 1
        n42_5field = cbor_encode([1, 0, [n42_n0], [], [n42_id0]])
        assert not _decode_cbor_lockfile_graph(n42_5field, 0)[5]
        neg_checks_passed[0] += 1

        # N43: Unlinked non-NeverStarted ExternalEffect blocks carry-forward even when diff_paths == empty!
        o_ext_pay = ["payroll", 3, "deploy:pay_ext", 1, "run_1", run2_mldsa.key_id, None, 2]
        li_ext_pay = [pay_t_mid_pol_id, None, pay_t_mid_pol_id, sdig_whole, cspec_compile_id, False, 1, None, digest_obj(b"ext_pay_op", 1), None]
        o_ext_pay[6] = domain_digest(b"wvn-job-req-v1\x00", cbor_encode([1, "payroll", 3, "deploy:pay_ext"] + li_ext_pay), 1)
        r_c2_clean_c = cbor_encode([
            1, "payroll", "chg_pay_2", r_mid_b_id, [r_c2_b_ap_id],
            [0, CborMap([("README.md", [0, [pay_readme1_bid, pay_readme1_bid, False, False, len(pay_readme1_raw), None, None]])])],
            pay_t_proj_id, intent_pay_id, True, 3, None,
            ["usr_bob", 0, "usr_bob", None, None, "thr_p2c", None, None], 12_140,
        ])
        r_c2_clean_id = domain_digest(b"wvn-rev-v1\x00", r_c2_clean_c, 1)
        tp_p6_cln_b, _, tp_p6_cln_m = build_pack("payroll", 1, next_pack_ulid(2), [(pay_t_proj_id, 1, pay_t_proj_c), (r_c2_clean_id, 6, r_c2_clean_c)])
        pub_b_cln = ["chg_pay_2", r_c2_clean_id, pay_t_proj_id, intent_pay_id, [r_c2_b_ap_id], [r_c2_clean_id], 1, [tp_p6_cln_m], "usr_bob", "usr_bob", "idem_bcln", None, None]
        pub_b_cln[11] = req_hash_entry("payroll", 10, pub_b_cln)
        pub_b_cln[12] = sign_direct_cauth(bob_mldsa, "payroll", 10, "usr_bob", "idem_bcln", pub_b_cln[11])
        win_cln = [
            "payroll", "main", r_mid_b_id, pay_pol_prose_id, pay_pol_prose_id,
            [["chg_pay_2", sap_b_2a, r_c2_clean_id, r_mid_b_id, pay_t_proj_id, pay_t_proj_id, intent_pay_id, 12_160, True]],
            [], [], [], [dp_p6_m, tp_p6b_m, tp_p6_cln_m], None, None,
        ]
        land_cln = [encode_fixed_ulid(2, 8199), win_cln, "node_standby", "node_standby", "idem_l_cln", None, None]
        land_cln[5] = req_hash_entry("payroll", 17, land_cln)
        land_cln[6] = [2, []]
        enq_cln = [[0, [1, "main", "chg_pay_2", r_c2_clean_id, None, None]], "usr_bob", "usr_bob", "idem_enq_cln", None, None]
        enq_cln[4] = req_hash_entry("payroll", 16, enq_cln)
        enq_cln[5] = sign_direct_cauth(bob_mldsa, "payroll", 16, "usr_bob", "idem_enq_cln", enq_cln[4])
        n43_f19 = sign_frame(19, p6_f18["fdig"], 2, "node_standby", 12_142, [["payroll", 10, pub_b_cln], ["payroll", 13, [o_ext_pay, li_ext_pay]]], node2_mldsa, wdir, repo_seeds)
        n43_f20 = sign_frame(20, n43_f19["fdig"], 2, "node_standby", 12_150, [["payroll", 16, enq_cln]], node2_mldsa, wdir, repo_seeds)
        n43_f21 = sign_frame(21, n43_f20["fdig"], 2, "node_standby", 12_160, [["payroll", 17, land_cln]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N43: unlinked ExternalEffect blocks carry-forward even with empty diff_paths",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, n43_f19, n43_f20, n43_f21]), dict(p6_packs, **{tp_p6_cln_m[0]: tp_p6_cln_b}), None, wdir),
            "ERR_TIER3_UNLINKED_EXTERNAL_EFFECT",
        )

        # N44: Identifier path traversal segments '.' / '..' rejected
        must_reject("N44a: SegmentId '..' rejected", lambda: validate_segment_id("..", "seg"), "invalid seg")
        must_reject("N44b: SlashId 'a/../b' rejected", lambda: validate_slash_id("a/../b", "slash"), "invalid slash")
        must_reject("N44c: ScopedId 'ns:..' rejected", lambda: validate_scoped_id("ns:..", "scoped"), "invalid scoped")

        # N45: PolicyOverride with empty waived_checks & waived_consumers rejected
        n45_win = copy.deepcopy(win_acme)
        n45_win[10] = [[], [], [junk_vote], "empty_waiver"]
        n45_land = [lg_id, n45_win, "usr_alice", "usr_alice", "idem_land_a", None, None]
        n45_land[5] = req_hash_entry("acme", 17, n45_land)
        n45_land[6] = sign_direct_cauth(alice_slh, "acme", 17, "usr_alice", "idem_land_a", n45_land[5])
        n45_f = copy.deepcopy(frames[:9])
        n45_f[8] = sign_frame(8, n45_f[7]["fdig"], 1, "node_primary", 1290, [["acme", 17, n45_land], frames[8]["entries"][1]], node1_mldsa, wdir, repo_seeds)
        must_reject(
            "N45: PolicyOverride with 0 waived_checks and 0 waived_consumers rejected",
            lambda: verify_history_2050(g0_dig, to_raw_ff(n45_f), p1_packs, None, wdir),
            "PolicyOverrideRecord bounds violation",
        )

        # N46: QueueOp::Withdraw revokes WriterAutonomous CommitLanding AND WriterAutonomous Enqueue permission while SignedApproval remains valid!
        wd_q_b2b = [[1, ["main", "chg_pay_2"]], "usr_bob", "usr_bob", "idem_wd_q_b2b", None, None]
        wd_q_b2b[4] = req_hash_entry("payroll", 16, wd_q_b2b)
        wd_q_b2b[5] = sign_direct_cauth(bob_mldsa, "payroll", 16, "usr_bob", "idem_wd_q_b2b", wd_q_b2b[4])
        n46_f21 = sign_frame(21, p6_f20["fdig"], 2, "node_standby", 12_155, [["payroll", 16, wd_q_b2b]], node2_mldsa, wdir, repo_seeds)
        n46_f22 = sign_frame(22, n46_f21["fdig"], 2, "node_standby", 12_160, [["payroll", 17, land_p2]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N46a: QueueOp::Withdraw revokes WriterAutonomous landing permission while SignedApproval stays valid",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, p6_f20, n46_f21, n46_f22]), p6_packs, None, wdir),
            "ERR_WRITER_AUTO_NOT_QUEUED",
        )
        auto_reenq_b2b = [[0, [2, "main", "chg_pay_2", r_c2_b_land_id, None, None]], "node_standby", "node_standby", "idem_auto_reenq_b2b", None, None]
        auto_reenq_b2b[4] = req_hash_entry("payroll", 16, auto_reenq_b2b)
        auto_reenq_b2b[5] = [2, []]
        n46b_f22 = sign_frame(22, n46_f21["fdig"], 2, "node_standby", 12_158, [["payroll", 16, auto_reenq_b2b]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N46b: QueueOp::Withdraw blocks WriterAutonomous Enqueue (auto_enqueue) bypass",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, p6_f20, n46_f21, n46b_f22]), p6_packs, None, wdir),
            "ERR_AUTO_ENQUEUE_BLOCKED",
        )
        caller_reenq_b2b = [[0, [2, "main", "chg_pay_2", r_c2_b_land_id, None, None]], "usr_bob", "usr_bob", "idem_caller_reenq_b2b", None, None]
        caller_reenq_b2b[4] = req_hash_entry("payroll", 16, caller_reenq_b2b)
        caller_reenq_b2b[5] = sign_direct_cauth(bob_mldsa, "payroll", 16, "usr_bob", "idem_caller_reenq_b2b", caller_reenq_b2b[4])
        p6_reenq_f22 = sign_frame(22, n46_f21["fdig"], 2, "node_standby", 12_158, [["payroll", 16, caller_reenq_b2b]], node2_mldsa, wdir, repo_seeds)
        p6_reenq_f23 = sign_frame(23, p6_reenq_f22["fdig"], 2, "node_standby", 12_162, [["payroll", 17, land_p2]], node2_mldsa, wdir, repo_seeds)
        p6_no_rev_packs = {k: v for k, v in p6_packs.items() if k != tp_p6_rev_m[0]}
        verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, p6_f20, n46_f21, p6_reenq_f22, p6_reenq_f23]), p6_no_rev_packs, None, wdir)

        # N47: QueueOp::Withdraw is NEVER allowed under WriterAutonomous (`cauth == [2, []]`)!
        wd_q_auto = [[1, ["main", "chg_pay_2"]], "node_standby", "node_standby", "idem_wd_q_auto", None, None]
        wd_q_auto[4] = req_hash_entry("payroll", 16, wd_q_auto)
        wd_q_auto[5] = [2, []]
        n47_f21 = sign_frame(21, p6_f20["fdig"], 2, "node_standby", 12_155, [["payroll", 16, wd_q_auto]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N47: WriterAutonomous QueueOp::Withdraw rejected",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, p6_f20, n47_f21]), p6_packs, None, wdir),
            "WriterAutonomous",
        )

        # P7 & N48: Cryptographic CoLandGroupSpec (exact atomic co-landing passes; partner substitution rejected!)
        cg_id = encode_fixed_ulid(2, 9100)
        cg_n_pay = b"\x31" * 32
        cg_n_web = b"\x32" * 32
        cg_n_acme = b"\x33" * 32
        cg_tag_pay = compute_coland_member_tag(cg_n_pay, "payroll", "main", "chg_pay_2")
        cg_tag_web = compute_coland_member_tag(cg_n_web, "web", "main", "chg_web_cg")
        cg_commit_pay = compute_coland_group_commit(cg_id, [cg_tag_pay, cg_tag_web], 1)
        cg_commit_web = compute_coland_group_commit(cg_id, [cg_tag_pay, cg_tag_web], 1)
        web_cg_raw = b"console.log('coland');\n"
        web_cg_bid = digest_obj(web_cg_raw, 1)
        web_cg_t_c = cbor_encode([1, False, False, [["index.js", [0, [web_cg_bid, web_cg_bid, False, False, len(web_cg_raw)]]]]])
        web_cg_t_id = domain_digest(b"wvn-tree-v1\x00", web_cg_t_c, 1)
        web_cg_prose_c = make_salted_prose(b"web_cg", "Co-land web with payroll", ["sync"], [], [])
        web_cg_prose_id = digest_obj(web_cg_prose_c, 1)
        web_cg_int_c = cbor_encode([1, web_cg_prose_id, [], None])
        web_cg_int_id = domain_digest(b"wvn-intent-v1\x00", web_cg_int_c, 1)
        web_cg_r_c = cbor_encode([
            1, "web", "chg_web_cg", None, [],
            [0, CborMap([("index.js", [0, [web_cg_bid, web_cg_bid, False, False, len(web_cg_raw), None, None]])])],
            web_cg_t_id, web_cg_int_id, True, 1, None,
            ["usr_bob", 0, "usr_bob", None, None, "thr_wcg", None, None], 12_144,
        ])
        web_cg_r_id = domain_digest(b"wvn-rev-v1\x00", web_cg_r_c, 1)
        dp_wcg_b, _, dp_wcg_m = build_pack("web", 2, next_pack_ulid(2), [(web_cg_bid, 3, web_cg_raw), (web_cg_prose_id, 3, web_cg_prose_c)])
        tp_wcg_b, _, tp_wcg_m = build_pack("web", 1, next_pack_ulid(2), [(web_cg_t_id, 1, web_cg_t_c), (web_cg_int_id, 7, web_cg_int_c), (web_cg_r_id, 6, web_cg_r_c)])
        pub_wcg = ["chg_web_cg", web_cg_r_id, web_cg_t_id, web_cg_int_id, [], [web_cg_r_id], 1, [dp_wcg_m, tp_wcg_m], "usr_bob", "usr_bob", "idem_pub_wcg", None, None]
        pub_wcg[11] = req_hash_entry("web", 10, pub_wcg)
        pub_wcg[12] = sign_direct_cauth(bob_mldsa, "web", 10, "usr_bob", "idem_pub_wcg", pub_wcg[11])
        grant_bob_web = sign_op(alice_slh, 2, "usr_alice", "idem_bob_web", 12_140, 20_000, 7, [0, [True, "web", "usr_bob", 2]])
        enq_pay_cg = [[0, [1, "main", "chg_pay_2", r_c2_b_land_id, None, [cg_id, cg_n_pay, 2, cg_commit_pay]]], "usr_bob", "usr_bob", "idem_enq_pcg", None, None]
        enq_pay_cg[4] = req_hash_entry("payroll", 16, enq_pay_cg)
        enq_pay_cg[5] = sign_direct_cauth(bob_mldsa, "payroll", 16, "usr_bob", "idem_enq_pcg", enq_pay_cg[4])
        enq_web_cg = [[0, [1, "main", "chg_web_cg", web_cg_r_id, None, [cg_id, cg_n_web, 2, cg_commit_web]]], "usr_bob", "usr_bob", "idem_enq_wcg", None, None]
        enq_web_cg[4] = req_hash_entry("web", 16, enq_web_cg)
        enq_web_cg[5] = sign_direct_cauth(bob_mldsa, "web", 16, "usr_bob", "idem_enq_wcg", enq_web_cg[4])
        ap_wcg_c = cbor_encode([1, "web", "chg_web_cg", "main", web_cg_r_id, web_cg_t_id, None, "usr_alice", "usr_alice", 0, "thr_awcg", 12_152])
        sap_wcg = [ap_wcg_c, [0, alice_slh.key_id], alice_slh.sign(b"wvn-approval-v1\x00", ap_wcg_c, wdir)]
        lg_cg = encode_fixed_ulid(2, 9101)
        win_wcg = ["web", "main", None, None, BOOTSTRAP_POLICY_ID, [["chg_web_cg", sap_wcg, web_cg_r_id, None, web_cg_t_id, None, web_cg_int_id, 12_160, True]], [], [], [], [dp_wcg_m, tp_wcg_m], None, None]
        land_wcg = [lg_cg, win_wcg, "usr_alice", "usr_alice", "idem_land_wcg", None, None]
        land_wcg[5] = req_hash_entry("web", 17, land_wcg)
        land_wcg[6] = sign_direct_cauth(alice_slh, "web", 17, "usr_alice", "idem_land_wcg", land_wcg[5])
        land_pcg = [lg_cg, win_p2, "usr_alice", "usr_alice", "idem_land_pcg", None, None]
        land_pcg[5] = req_hash_entry("payroll", 17, land_pcg)
        land_pcg[6] = sign_direct_cauth(alice_slh, "payroll", 17, "usr_alice", "idem_land_pcg", land_pcg[5])
        p7_f19b = sign_frame(20, p6_f19["fdig"], 2, "node_standby", 12_146, [["web", 7, [grant_bob_web]]], node2_mldsa, wdir, repo_seeds)
        p7_f20 = sign_frame(21, p7_f19b["fdig"], 2, "node_standby", 12_148, [["web", 10, pub_wcg]], node2_mldsa, wdir, repo_seeds)
        p7_f21 = sign_frame(22, p7_f20["fdig"], 2, "node_standby", 12_152, [["payroll", 16, enq_pay_cg], ["web", 16, enq_web_cg]], node2_mldsa, wdir, repo_seeds)
        p7_f22 = sign_frame(23, p7_f21["fdig"], 2, "node_standby", 12_160, [["payroll", 17, land_pcg], ["web", 17, land_wcg]], node2_mldsa, wdir, repo_seeds)
        p7_packs = {k: v for k, v in p6_packs.items() if k != tp_p6_rev_m[0]}
        p7_packs.update({dp_wcg_m[0]: dp_wcg_b, tp_wcg_m[0]: tp_wcg_b})
        res_p7 = verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, p7_f19b, p7_f20, p7_f21, p7_f22]), p7_packs, None, wdir)
        assert res_p7["branch_tips"][("web", "main")] == web_cg_r_id
        # N48a: Landing payroll half alone without web partner rejected (`ERR_INCOMPLETE_COLAND_GROUP`)
        n48a_f22 = sign_frame(23, p7_f21["fdig"], 2, "node_standby", 12_160, [["payroll", 17, land_pcg]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N48a: CoLandGroupSpec partner cannot land alone",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, p7_f19b, p7_f20, p7_f21, n48a_f22]), p7_packs, None, wdir),
            "ERR_INCOMPLETE_COLAND_GROUP",
        )
        # N48b: Dishonest server substituting a wrong member_nonce / wrong partner rejected (`ERR_COLAND_GROUP_MISMATCH`)
        enq_web_sub = [[0, [1, "main", "chg_web_cg", web_cg_r_id, None, [cg_id, cg_n_acme, 2, cg_commit_web]]], "usr_bob", "usr_bob", "idem_enq_wsub", None, None]
        enq_web_sub[4] = req_hash_entry("web", 16, enq_web_sub)
        enq_web_sub[5] = sign_direct_cauth(bob_mldsa, "web", 16, "usr_bob", "idem_enq_wsub", enq_web_sub[4])
        n48b_f21 = sign_frame(22, p7_f20["fdig"], 2, "node_standby", 12_152, [["payroll", 16, enq_pay_cg], ["web", 16, enq_web_sub]], node2_mldsa, wdir, repo_seeds)
        n48b_f22 = sign_frame(23, n48b_f21["fdig"], 2, "node_standby", 12_160, [["payroll", 17, land_pcg], ["web", 17, land_wcg]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N48b: CoLandGroupSpec partner substitution rejected by group_commit",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, p7_f19b, p7_f20, n48b_f21, n48b_f22]), p7_packs, None, wdir),
            "ERR_COLAND_GROUP_MISMATCH",
        )

        # P8 & N49: SetAccessGrant::SetPrimaryBranch (`tag = 7, grant_kind = 2`, GlobalAdmin-only on landed branch)
        spb_ok = sign_op(alice_slh, 2, "usr_alice", "idem_spb_ok", 12_165, 20_000, 7, [2, ["payroll", "main"]])
        p8_f23 = sign_frame(24, p7_f22["fdig"], 2, "node_standby", 12_170, [["payroll", 7, [spb_ok]]], node2_mldsa, wdir, repo_seeds)
        verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, p7_f19b, p7_f20, p7_f21, p7_f22, p8_f23]), p7_packs, None, wdir)
        spb_missing = sign_op(alice_slh, 2, "usr_alice", "idem_spb_bad", 12_165, 20_000, 7, [2, ["payroll", "nonexistent"]])
        n49_f23 = sign_frame(24, p7_f22["fdig"], 2, "node_standby", 12_170, [["payroll", 7, [spb_missing]]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N49: SetPrimaryBranch on unlanded branch rejected",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, p7_f19b, p7_f20, p7_f21, p7_f22, n49_f23]), p7_packs, None, wdir),
            "SetPrimaryBranch requires an existing already-landed branch",
        )

        # P9 & N50: TOML 1.0.0 multiline array inside inline table accepted; TOML 1.1 seconds-less time rejected; unsorted LockfileGraph.root_reachable rejected!
        _reject_toml_1_1_only('t = { a = [\n # comment\n "x",\n] }\n')
        must_reject("N50a: TOML 1.1 seconds-less time 07:32 rejected", lambda: _reject_toml_1_1_only("a = 07:32\n"), "ERR_POLICY_TOML_INVALID")
        n50_unsorted_roots = cbor_encode([1, 0, digest_obj(b"lock", 1), [n42_n0, n42_n1], [[n42_id0, n42_id1, 0]], sorted([n42_id0, n42_id1], reverse=True)])
        assert not _decode_cbor_lockfile_graph(n50_unsorted_roots, 0)[5]
        neg_checks_passed[0] += 1

        # N51: Strict CBOR bool-vs-int & schema bounds checks (`s7`, `s8`, `s9`, `s15`)
        must_reject("N51a: Digest HashAlg=True rejected", lambda: dig_tuple([True, b"\x00" * 32]), "malformed Digest")
        must_reject("N51b: CheckSpec flake_retries=9 rejected", lambda: validate_check_spec_obj([1, "t:x", ["ok"], True, False, False, True, CborMap([]), [], None, 9]), "flake_retries")
        must_reject("N51c: CheckSpec empty command argument rejected", lambda: validate_check_spec_obj([1, "t:x", [""], True, False, False, True, CborMap([]), [], None, 0]), "command_argv")
        must_reject("N51d: SaltedEnvMap empty env key rejected", lambda: validate_salted_env_map([1, b"\x01" * 32, CborMap([("", "1")])]), "SaltedEnvMap key")
        must_reject("N51e: IntentProse numeric acceptance criterion rejected", lambda: validate_intent_prose([1, b"\x01" * 32, "goal", [7], [], []]), "acceptance_criteria")
        must_reject("N51f: ArtifactDescriptor meta key with space rejected", lambda: validate_artifact_descriptor([1, ["https://x", digest_obj(b"a", 1), "bin", CborMap([("a b", "1")])]]), "ArtifactDescriptor.meta key")

        # P10 & N52 + P11 & N53: `.wvn/policy.toml` <-> `.wvn/policy.cbor` verification (incl. driver `executable` flag) + `EvictToNeedsRepair` (`CheckFailed`) + blocked `auto_enqueue`
        drv_sh_raw = b"#!/bin/sh\nexit 0\n"
        drv_sh_bid = digest_obj(drv_sh_raw, 1)
        cspec_ev_cbor = cbor_encode([1, "t:evict", ["check-evict"], True, False, False, True, CborMap([("scripts/evict.sh", [drv_sh_bid, True])]), ["**/*.txt"], None, 0])
        cspec_ev_id = domain_digest(b"wvn-check-spec-v1\x00", cspec_ev_cbor, 1)
        cspec_ev_noexec_cbor = cbor_encode([1, "t:evict", ["check-evict"], True, False, False, True, CborMap([("scripts/evict.sh", [drv_sh_bid, False])]), ["**/*.txt"], None, 0])
        cspec_ev_noexec_id = domain_digest(b"wvn-check-spec-v1\x00", cspec_ev_noexec_cbor, 1)
        env_fp_ev_cbor = cbor_encode([1, ["check-evict"], None, digest_obj(b"tc-ev", 1), digest_obj(b"img-ev", 1), []])
        env_fp_ev_id = domain_digest(b"wvn-env-fp-v1\x00", env_fp_ev_cbor, 1)
        pay_pol_ev_cbor = cbor_encode([
            1, [0], 1, [], [],
            CborMap([("t:evict", [cspec_ev_id, "linux", 1, ["default"], [env_fp_ev_id], None, None])]),
            CborMap([]),
            CborMap([("main", [True, True, 8, 4, 1, [0, 1, 2], False, False, [], ["t:evict"], []])]),
            CborMap([]), [], [],
        ])
        pay_pol_ev_id = domain_digest(b"wvn-policy-v1\x00", pay_pol_ev_cbor, 1)
        pay_pol_ev_bid = digest_obj(pay_pol_ev_cbor, 1)
        pay_pol_ev_toml = (
            'policy_owners = ["GlobalAdmin"]\nmin_break_glass_owners = 1\n\n'
            '[checks."t:evict"]\ncommand = ["check-evict"]\nstrict_inputs = true\nscope_rules = ["**/*.txt"]\n'
            f'approved_env_fingerprints = ["1:{env_fp_ev_id[1].hex()}"]\n'
            f'drivers = {{ "scripts/evict.sh" = {{ digest = "1:{drv_sh_bid[1].hex()}", executable = true }} }}\n\n'
            '[branches.main]\nauto_enqueue = true\nauto_land = true\nlanding_checks = ["t:evict"]\n'
        ).encode("utf-8")
        pay_pol_ev_toml_bid = digest_obj(pay_pol_ev_toml, 1)
        wvn_ev_t_c = cbor_encode([1, False, False, [
            ["policy.cbor", [0, [pay_pol_ev_bid, pay_pol_ev_bid, False, False, len(pay_pol_ev_cbor)]]],
            ["policy.toml", [0, [pay_pol_ev_toml_bid, pay_pol_ev_toml_bid, False, False, len(pay_pol_ev_toml)]]],
        ]])
        wvn_ev_t_id = domain_digest(b"wvn-tree-v1\x00", wvn_ev_t_c, 1)
        t_ev_pol_c = cbor_encode([1, False, False, [
            [".wvn", [2, [wvn_ev_t_id, False, False]]],
            ["bands.txt", [0, [blob_pay_id, blob_pay_id, False, False, len(raw_pay)]]],
        ]])
        t_ev_pol_id = domain_digest(b"wvn-tree-v1\x00", t_ev_pol_c, 1)
        r_ev_pol_c = cbor_encode([
            1, "payroll", "chg_ev_pol", rev_pay_id, [],
            [0, CborMap([
                (".wvn/policy.cbor", [0, [pay_pol_ev_bid, pay_pol_ev_bid, False, False, len(pay_pol_ev_cbor), None, None]]),
                (".wvn/policy.toml", [0, [pay_pol_ev_toml_bid, pay_pol_ev_toml_bid, False, False, len(pay_pol_ev_toml), None, None]]),
            ])],
            t_ev_pol_id, intent_pay_id, True, 1, None,
            ["usr_bob", 0, "usr_bob", None, None, "thr_evp", None, None], 12_100,
        ])
        r_ev_pol_id = domain_digest(b"wvn-rev-v1\x00", r_ev_pol_c, 1)
        ev_pol_sman_c, ev_pol_sdig, ev_pol_pages = pack_scope_manifest_pages(
            [("bands.txt", [0, [blob_pay_id, False, len(raw_pay)]])], [(None, ["bands.txt"])], 1
        )
        ev_pol_li = [t_ev_pol_id, None, t_ev_pol_id, ev_pol_sdig, cspec_ev_id, True, 0, None, None, None]
        ev_pol_req_h = domain_digest(b"wvn-job-req-v1\x00", cbor_encode([1, "payroll", 0, "t:evict"] + ev_pol_li), 1)
        ev_pol_orig = ["payroll", 0, "t:evict", 1, "run_1", run2_mldsa.key_id, ev_pol_req_h, 2]
        ev_pol_rcbor = cbor_encode([
            1, "payroll", run2_mldsa.key_id, "t:evict", cspec_ev_id, 1, "linux", "default",
            t_ev_pol_id, ev_pol_sdig, None, True, 0, env_fp_ev_id, 0, True, True, 1, CborMap([]), None, 12_106, 12_108, None,
        ])
        ev_pol_srec = cbor_encode([ev_pol_rcbor, run2_mldsa.sign(b"wvn-receipt-v1\x00", ev_pol_rcbor, wdir)])
        ev_pol_rid = domain_digest(b"wvn-receipt-v1\x00", ev_pol_rcbor, 1)
        ev_pol_scbor = cbor_encode([1, ev_pol_orig, ev_pol_li, [0, cbor_decode(ev_pol_srec)]])
        ev_pol_sset = cbor_encode([ev_pol_scbor, run2_mldsa.sign(b"wvn-settlement-v1\x00", ev_pol_scbor, wdir)])
        ev_pol_sid = domain_digest(b"wvn-settlement-v1\x00", ev_pol_scbor, 1)
        ev_cand_raw = b"broken\n"
        ev_cand_bid = digest_obj(ev_cand_raw, 1)
        t_ev_cand_c = cbor_encode([1, False, False, [
            [".wvn", [2, [wvn_ev_t_id, False, False]]],
            ["bands.txt", [0, [blob_pay_id, blob_pay_id, False, False, len(raw_pay)]]],
            ["fail.txt", [0, [ev_cand_bid, ev_cand_bid, False, False, len(ev_cand_raw)]]],
        ]])
        t_ev_cand_id = domain_digest(b"wvn-tree-v1\x00", t_ev_cand_c, 1)
        r_ev_cand_c = cbor_encode([
            1, "payroll", "chg_ev_cand", r_ev_pol_id, [],
            [0, CborMap([("fail.txt", [0, [ev_cand_bid, ev_cand_bid, False, False, len(ev_cand_raw), None, None]])])],
            t_ev_cand_id, intent_pay_id, True, 1, None,
            ["usr_bob", 0, "usr_bob", None, None, "thr_evc", None, None], 12_125,
        ])
        r_ev_cand_id = domain_digest(b"wvn-rev-v1\x00", r_ev_cand_c, 1)
        ev_sman_c, ev_sdig, ev_pages = pack_scope_manifest_pages(
            [("bands.txt", [0, [blob_pay_id, False, len(raw_pay)]]), ("fail.txt", [0, [ev_cand_bid, False, len(ev_cand_raw)]])],
            [(None, ["bands.txt", "fail.txt"])], 1,
        )
        ev_qt = ["payroll", "main", "chg_ev_cand", 1, r_ev_cand_id, t_ev_cand_id, "t:evict", cspec_ev_id, ev_sdig, None, 2]
        ev_li = [t_ev_cand_id, None, t_ev_pol_id, ev_sdig, cspec_ev_id, True, 0, ev_qt, None, None]
        ev_req_h = domain_digest(b"wvn-job-req-v1\x00", cbor_encode([1, "payroll", 0, "t:evict"] + ev_li), 1)
        ev_orig = ["payroll", 0, "t:evict", 2, "run_1", run2_mldsa.key_id, ev_req_h, 2]
        ev_fpay = [1, t_ev_cand_id, None, cspec_ev_id, ev_sdig, ev_qt, 1, True, True, 0, None, None]
        ev_scbor = cbor_encode([1, ev_orig, ev_li, [1, ev_fpay]])
        ev_sset = cbor_encode([ev_scbor, run2_mldsa.sign(b"wvn-settlement-v1\x00", ev_scbor, wdir)])
        ev_sid = domain_digest(b"wvn-settlement-v1\x00", ev_scbor, 1)
        dp_ev_b, _, dp_ev_m = build_pack("payroll", 2, next_pack_ulid(2), [
            (pay_pol_ev_bid, 3, pay_pol_ev_cbor), (pay_pol_ev_toml_bid, 3, pay_pol_ev_toml), (ev_cand_bid, 3, ev_cand_raw),
        ])
        tp_ev_b, _, tp_ev_m = build_pack("payroll", 1, next_pack_ulid(2), [
            (wvn_ev_t_id, 1, wvn_ev_t_c), (t_ev_pol_id, 1, t_ev_pol_c), (r_ev_pol_id, 6, r_ev_pol_c),
            (pay_pol_ev_id, 13, pay_pol_ev_cbor), (cspec_ev_id, 11, cspec_ev_cbor), (env_fp_ev_id, 12, env_fp_ev_cbor),
            (ev_pol_sid, 8, ev_pol_sset), (ev_pol_rid, 9, ev_pol_srec),
            (ev_pol_sdig, 10, ev_pol_sman_c), (ev_pol_pages[0][0], 14, ev_pol_pages[0][1]),
        ])
        tp_ev2_b, _, tp_ev2_m = build_pack("payroll", 1, next_pack_ulid(2), [
            (t_ev_cand_id, 1, t_ev_cand_c), (r_ev_cand_id, 6, r_ev_cand_c),
            (ev_sid, 8, ev_sset), (ev_sdig, 10, ev_sman_c), (ev_pages[0][0], 14, ev_pages[0][1]),
        ])
        pub_ev_pol = ["chg_ev_pol", r_ev_pol_id, t_ev_pol_id, intent_pay_id, [], [r_ev_pol_id], 1, [dp_ev_m, tp_ev_m], "usr_bob", "usr_bob", "idem_evp", None, None]
        pub_ev_pol[11] = req_hash_entry("payroll", 10, pub_ev_pol)
        pub_ev_pol[12] = sign_direct_cauth(bob_mldsa, "payroll", 10, "usr_bob", "idem_evp", pub_ev_pol[11])
        ap_evp_c = cbor_encode([1, "payroll", "chg_ev_pol", "main", r_ev_pol_id, t_ev_pol_id, tree_pay_id, "usr_alice", "usr_alice", 0, "thr_aevp", 12_110])
        sap_evp = [ap_evp_c, [0, alice_slh.key_id], alice_slh.sign(b"wvn-approval-v1\x00", ap_evp_c, wdir)]
        ev_pol_land_r = [encode_fixed_ulid(2, 9201), ["payroll", "main", rev_pay_id, BOOTSTRAP_POLICY_ID, pay_pol_ev_id, [["chg_ev_pol", sap_evp, r_ev_pol_id, rev_pay_id, t_ev_pol_id, None, intent_pay_id, 12_120, True]], [ev_pol_rid], [], [], [dp_ev_m, tp_ev_m], None, None], "usr_alice", "usr_alice", "idem_levp", None, None]
        ev_pol_land_r[5] = req_hash_entry("payroll", 17, ev_pol_land_r)
        ev_pol_land_r[6] = sign_direct_cauth(alice_slh, "payroll", 17, "usr_alice", "idem_levp", ev_pol_land_r[5])
        pub_ev_cand = ["chg_ev_cand", r_ev_cand_id, t_ev_cand_id, intent_pay_id, [], [r_ev_cand_id], 1, [tp_ev2_m], "usr_bob", "usr_bob", "idem_evc", None, None]
        pub_ev_cand[11] = req_hash_entry("payroll", 10, pub_ev_cand)
        pub_ev_cand[12] = sign_direct_cauth(bob_mldsa, "payroll", 10, "usr_bob", "idem_evc", pub_ev_cand[11])
        enq_ev_cand = [[0, [1, "main", "chg_ev_cand", r_ev_cand_id, None, None]], "usr_bob", "usr_bob", "idem_enq_evc", None, None]
        enq_ev_cand[4] = req_hash_entry("payroll", 16, enq_ev_cand)
        enq_ev_cand[5] = sign_direct_cauth(bob_mldsa, "payroll", 16, "usr_bob", "idem_enq_evc", enq_ev_cand[4])
        evict_cand = [[2, ["main", "chg_ev_cand", 1, [1, ["t:evict", cspec_ev_id, ev_sdig, None, [ev_sid]]]]], "node_standby", "node_standby", "idem_evict_c", None, None]
        evict_cand[4] = req_hash_entry("payroll", 16, evict_cand)
        evict_cand[5] = [2, []]
        ev_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_105, [["payroll", 10, pub_ev_pol]], node2_mldsa, wdir, repo_seeds)
        ev_f16b = sign_frame(17, ev_f16["fdig"], 2, "node_standby", 12_112, [["payroll", 14, [ev_pol_sid, ev_pol_orig, 0, ev_pol_rid, None, []]]], node2_mldsa, wdir, repo_seeds)
        ev_f17 = sign_frame(18, ev_f16b["fdig"], 2, "node_standby", 12_120, [["payroll", 17, ev_pol_land_r]], node2_mldsa, wdir, repo_seeds)
        ev_f18 = sign_frame(19, ev_f17["fdig"], 2, "node_standby", 12_130, [["payroll", 10, pub_ev_cand]], node2_mldsa, wdir, repo_seeds)
        ev_f19 = sign_frame(20, ev_f18["fdig"], 2, "node_standby", 12_135, [["payroll", 16, enq_ev_cand]], node2_mldsa, wdir, repo_seeds)
        ev_f20 = sign_frame(21, ev_f19["fdig"], 2, "node_standby", 12_140, [["payroll", 14, [ev_sid, ev_orig, 1, None, ev_qt, []]]], node2_mldsa, wdir, repo_seeds)
        ev_f21 = sign_frame(22, ev_f20["fdig"], 2, "node_standby", 12_145, [["payroll", 16, evict_cand]], node2_mldsa, wdir, repo_seeds)
        ev_packs = dict(post_red_bytes, **{dp_ev_m[0]: dp_ev_b, tp_ev_m[0]: tp_ev_b, tp_ev2_m[0]: tp_ev2_b})
        res_p10 = verify_history_2050(g0_dig, to_raw_ff(frames + [ev_f16, ev_f16b, ev_f17, ev_f18, ev_f19, ev_f20, ev_f21]), ev_packs, None, wdir)
        assert res_p10["changes"][("payroll", "chg_ev_cand")]["status"] == 6
        ev_auto_reenq = [[0, [2, "main", "chg_ev_cand", r_ev_cand_id, None, None]], "node_standby", "node_standby", "idem_ev_auto_re", None, None]
        ev_auto_reenq[4] = req_hash_entry("payroll", 16, ev_auto_reenq)
        ev_auto_reenq[5] = [2, []]
        n52_f22 = sign_frame(23, ev_f21["fdig"], 2, "node_standby", 12_150, [["payroll", 16, ev_auto_reenq]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N52: WriterAutonomous Enqueue cannot re-enqueue EvictToNeedsRepair Change",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [ev_f16, ev_f16b, ev_f17, ev_f18, ev_f19, ev_f20, ev_f21, n52_f22]), ev_packs, None, wdir),
            "ERR_AUTO_ENQUEUE_BLOCKED",
        )
        # N53a: `.wvn/policy.toml` command mismatch vs `.wvn/policy.cbor` CheckSpec rejected on PublishRevision
        bad_toml_cmd = pay_pol_ev_toml.replace(b'command = ["check-evict"]', b'command = ["wrong-cmd"]')
        bad_toml_cmd_bid = digest_obj(bad_toml_cmd, 1)
        wvn_n53a_c = cbor_encode([1, False, False, [
            ["policy.cbor", [0, [pay_pol_ev_bid, pay_pol_ev_bid, False, False, len(pay_pol_ev_cbor)]]],
            ["policy.toml", [0, [bad_toml_cmd_bid, bad_toml_cmd_bid, False, False, len(bad_toml_cmd)]]],
        ]])
        wvn_n53a_id = domain_digest(b"wvn-tree-v1\x00", wvn_n53a_c, 1)
        t_n53a_c = cbor_encode([1, False, False, [[".wvn", [2, [wvn_n53a_id, False, False]]], ["bands.txt", [0, [blob_pay_id, blob_pay_id, False, False, len(raw_pay)]]]]])
        t_n53a_id = domain_digest(b"wvn-tree-v1\x00", t_n53a_c, 1)
        r_n53a_c = cbor_encode([1, "payroll", "chg_n53a", rev_pay_id, [], [0, CborMap([
            (".wvn/policy.cbor", [0, [pay_pol_ev_bid, pay_pol_ev_bid, False, False, len(pay_pol_ev_cbor), None, None]]),
            (".wvn/policy.toml", [0, [bad_toml_cmd_bid, bad_toml_cmd_bid, False, False, len(bad_toml_cmd), None, None]]),
        ])], t_n53a_id, intent_pay_id, True, 1, None, ["usr_bob", 0, "usr_bob", None, None, "thr_n53a", None, None], 12_100])
        r_n53a_id = domain_digest(b"wvn-rev-v1\x00", r_n53a_c, 1)
        dp_n53a_b, _, dp_n53a_m = build_pack("payroll", 2, next_pack_ulid(2), [(pay_pol_ev_bid, 3, pay_pol_ev_cbor), (bad_toml_cmd_bid, 3, bad_toml_cmd)])
        tp_n53a_b, _, tp_n53a_m = build_pack("payroll", 1, next_pack_ulid(2), [(wvn_n53a_id, 1, wvn_n53a_c), (t_n53a_id, 1, t_n53a_c), (r_n53a_id, 6, r_n53a_c), (pay_pol_ev_id, 13, pay_pol_ev_cbor), (cspec_ev_id, 11, cspec_ev_cbor)])
        pub_n53a = ["chg_n53a", r_n53a_id, t_n53a_id, intent_pay_id, [], [r_n53a_id], 1, [dp_n53a_m, tp_n53a_m], "usr_bob", "usr_bob", "idem_n53a", None, None]
        pub_n53a[11] = req_hash_entry("payroll", 10, pub_n53a)
        pub_n53a[12] = sign_direct_cauth(bob_mldsa, "payroll", 10, "usr_bob", "idem_n53a", pub_n53a[11])
        n53a_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_105, [["payroll", 10, pub_n53a]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N53a: .wvn/policy.toml command mismatch rejected",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [n53a_f16]), dict(post_red_bytes, **{dp_n53a_m[0]: dp_n53a_b, tp_n53a_m[0]: tp_n53a_b}), None, wdir),
            "ERR_POLICY_TOML_CBOR_MISMATCH",
        )
        # N53b: bare-string driver digest in `.wvn/policy.toml` requires executable=True in CheckSpec
        pay_pol_noexec_cbor = cbor_encode([
            1, [0], 1, [], [],
            CborMap([("t:evict", [cspec_ev_noexec_id, "linux", 1, ["default"], [env_fp_ev_id], None, None])]),
            CborMap([]), CborMap([("main", [True, True, 8, 4, 1, [0, 1, 2], False, False, [], ["t:evict"], []])]),
            CborMap([]), [], [],
        ])
        pay_pol_noexec_id = domain_digest(b"wvn-policy-v1\x00", pay_pol_noexec_cbor, 1)
        pay_pol_noexec_bid = digest_obj(pay_pol_noexec_cbor, 1)
        bare_drv_toml = (
            'policy_owners = ["GlobalAdmin"]\nmin_break_glass_owners = 1\n\n'
            '[checks."t:evict"]\ncommand = ["check-evict"]\nstrict_inputs = true\nscope_rules = ["**/*.txt"]\n'
            f'approved_env_fingerprints = ["1:{env_fp_ev_id[1].hex()}"]\n'
            f'drivers = {{ "scripts/evict.sh" = "1:{drv_sh_bid[1].hex()}" }}\n\n'
            '[branches.main]\nauto_enqueue = true\nauto_land = true\nlanding_checks = ["t:evict"]\n'
        ).encode("utf-8")
        bare_drv_toml_bid = digest_obj(bare_drv_toml, 1)
        wvn_n53b_c = cbor_encode([1, False, False, [
            ["policy.cbor", [0, [pay_pol_noexec_bid, pay_pol_noexec_bid, False, False, len(pay_pol_noexec_cbor)]]],
            ["policy.toml", [0, [bare_drv_toml_bid, bare_drv_toml_bid, False, False, len(bare_drv_toml)]]],
        ]])
        wvn_n53b_id = domain_digest(b"wvn-tree-v1\x00", wvn_n53b_c, 1)
        t_n53b_c = cbor_encode([1, False, False, [[".wvn", [2, [wvn_n53b_id, False, False]]], ["bands.txt", [0, [blob_pay_id, blob_pay_id, False, False, len(raw_pay)]]]]])
        t_n53b_id = domain_digest(b"wvn-tree-v1\x00", t_n53b_c, 1)
        r_n53b_c = cbor_encode([1, "payroll", "chg_n53b", rev_pay_id, [], [0, CborMap([
            (".wvn/policy.cbor", [0, [pay_pol_noexec_bid, pay_pol_noexec_bid, False, False, len(pay_pol_noexec_cbor), None, None]]),
            (".wvn/policy.toml", [0, [bare_drv_toml_bid, bare_drv_toml_bid, False, False, len(bare_drv_toml), None, None]]),
        ])], t_n53b_id, intent_pay_id, True, 1, None, ["usr_bob", 0, "usr_bob", None, None, "thr_n53b", None, None], 12_100])
        r_n53b_id = domain_digest(b"wvn-rev-v1\x00", r_n53b_c, 1)
        dp_n53b_b, _, dp_n53b_m = build_pack("payroll", 2, next_pack_ulid(2), [(pay_pol_noexec_bid, 3, pay_pol_noexec_cbor), (bare_drv_toml_bid, 3, bare_drv_toml)])
        tp_n53b_b, _, tp_n53b_m = build_pack("payroll", 1, next_pack_ulid(2), [(wvn_n53b_id, 1, wvn_n53b_c), (t_n53b_id, 1, t_n53b_c), (r_n53b_id, 6, r_n53b_c), (pay_pol_noexec_id, 13, pay_pol_noexec_cbor), (cspec_ev_noexec_id, 11, cspec_ev_noexec_cbor)])
        pub_n53b = ["chg_n53b", r_n53b_id, t_n53b_id, intent_pay_id, [], [r_n53b_id], 1, [dp_n53b_m, tp_n53b_m], "usr_bob", "usr_bob", "idem_n53b", None, None]
        pub_n53b[11] = req_hash_entry("payroll", 10, pub_n53b)
        pub_n53b[12] = sign_direct_cauth(bob_mldsa, "payroll", 10, "usr_bob", "idem_n53b", pub_n53b[11])
        n53b_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_105, [["payroll", 10, pub_n53b]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N53b: bare-string driver digest with executable=False rejected",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [n53b_f16]), dict(post_red_bytes, **{dp_n53b_m[0]: dp_n53b_b, tp_n53b_m[0]: tp_n53b_b}), None, wdir),
            "ERR_POLICY_TOML_CBOR_MISMATCH",
        )

        # P12 & N54: Tier 2 lockfile parsing (`extract_lockfile_graph_cbor` Cargo.lock + bun.lock) & union verification
        ctoml = b'[package]\nname = "app"\nversion = "0.1.0"\n'
        cl_base = b'version = 3\n[[package]]\nname = "app"\nversion = "0.1.0"\ndependencies = ["serde"]\n[[package]]\nname = "serde"\nversion = "1.0.0"\nsource = "registry+https://github.com/rust-lang/crates.io-index"\nchecksum = "' + b"11" * 32 + b'"\n'
        cl_app = cl_base.replace(b'["serde"]', b'["serde", "itoa"]') + b'[[package]]\nname = "itoa"\nversion = "1.0.0"\nsource = "registry+https://github.com/rust-lang/crates.io-index"\nchecksum = "' + b"22" * 32 + b'"\n'
        cl_tgt = cl_base.replace(b'["serde"]', b'["serde", "ryu"]') + b'[[package]]\nname = "ryu"\nversion = "1.0.0"\nsource = "registry+https://github.com/rust-lang/crates.io-index"\nchecksum = "' + b"33" * 32 + b'"\n'
        cl_cand = cl_base.replace(b'["serde"]', b'["serde", "itoa", "ryu"]') + b'[[package]]\nname = "itoa"\nversion = "1.0.0"\nsource = "registry+https://github.com/rust-lang/crates.io-index"\nchecksum = "' + b"22" * 32 + b'"\n[[package]]\nname = "ryu"\nversion = "1.0.0"\nsource = "registry+https://github.com/rust-lang/crates.io-index"\nchecksum = "' + b"33" * 32 + b'"\n'
        cl_evil = cl_cand.replace(b'["serde", "itoa", "ryu"]', b'["serde", "itoa", "ryu", "evil"]') + b'[[package]]\nname = "evil"\nversion = "1.0.0"\nsource = "registry+https://github.com/rust-lang/crates.io-index"\nchecksum = "' + b"44" * 32 + b'"\n'
        g_b0 = extract_lockfile_graph_cbor(0, cl_base, {"Cargo.toml": ctoml}, "Cargo.lock", 1)
        g_ap = extract_lockfile_graph_cbor(0, cl_app, {"Cargo.toml": ctoml}, "Cargo.lock", 1)
        g_tg = extract_lockfile_graph_cbor(0, cl_tgt, {"Cargo.toml": ctoml}, "Cargo.lock", 1)
        g_cd = extract_lockfile_graph_cbor(0, cl_cand, {"Cargo.toml": ctoml}, "Cargo.lock", 1)
        g_ev = extract_lockfile_graph_cbor(0, cl_evil, {"Cargo.toml": ctoml}, "Cargo.lock", 1)
        assert g_b0 and g_ap and g_tg and g_cd and g_ev
        assert verify_tier2_lockfile_union(0, None, None, None, None, stable_manifest_paths={"Cargo.toml"}, cbor_witnesses=[g_b0, g_ap, g_tg, g_cd], expected_lockfile_blob_ids=[digest_obj(cl_base, 1), digest_obj(cl_app, 1), digest_obj(cl_tgt, 1), digest_obj(cl_cand, 1)])
        assert not verify_tier2_lockfile_union(0, None, None, None, None, stable_manifest_paths={"Cargo.toml"}, cbor_witnesses=[g_b0, g_ap, g_tg, g_ev], expected_lockfile_blob_ids=[digest_obj(cl_base, 1), digest_obj(cl_app, 1), digest_obj(cl_tgt, 1), digest_obj(cl_evil, 1)])
        neg_checks_passed[0] += 1
        bun_raw = b'// comment\n{"lockfileVersion":1,"workspaces":{"":{"name":"app","version":"1.0.0","dependencies":{"chalk":"^5.0.0"}}},"packages":{"chalk":["chalk@5.0.0","registry+https://registry.npmjs.org",{},"sha512-abc"]}}\n'
        g_bun = extract_lockfile_graph_cbor(1, bun_raw, {"package.json": b'{"name":"app","version":"1.0.0"}'}, "bun.lock", 1)
        assert g_bun is not None and _decode_cbor_lockfile_graph(g_bun, 1)[5]
        bad_pin_cbor = cbor_encode([1, 0, digest_obj(b"x", 1), [[0, ["app", "0.1.0", "Cargo.toml"]], [1, ["bad", "1.0.0", "git+https://x#deadbeef", "deadbeef"]]], [], [lock_node_id_local("app", "0.1.0", "Cargo.toml")]])
        assert not _decode_cbor_lockfile_graph(bad_pin_cbor, 0)[5]
        neg_checks_passed[0] += 1

        # P13 & N55: Folder-limited delegated agent (in-lane docs/ passes; out-of-lane edit & landed-parent follow-up smuggling rejected!)
        docs_tok_id = b"\x61" * 16
        docs_rc = [compute_tok_repo_grant_commit("payroll", docs_tok_id, ["docs"], ["docs/private"], repo_seeds, 1)]
        docs_tok_c = cbor_encode([1, docs_tok_id, [], iss_slh.key_id, [agt_mldsa.key_id, agt_mldsa.vk], "agt_docs", 0, "usr_bob", "codex", "thr_docs_1", docs_rc, 0b11, 12_000, 30_000])
        docs_tok = [docs_tok_c, iss_slh.sign(b"wvn-cap-token-v1\x00", docs_tok_c, wdir)]
        docs_opened = [[["docs"], ["docs/private"]]]
        doc_raw = b"# Guide\n"
        doc_bid = digest_obj(doc_raw, 1)
        docs_dir_c = cbor_encode([1, False, False, [["guide.md", [0, [doc_bid, doc_bid, False, False, len(doc_raw)]]]]])
        docs_dir_id = domain_digest(b"wvn-tree-v1\x00", docs_dir_c, 1)
        t_docs_ok_c = cbor_encode([1, False, False, [
            ["bands.txt", [0, [blob_pay_id, blob_pay_id, False, False, len(raw_pay)]]],
            ["docs", [2, [docs_dir_id, False, False]]],
        ]])
        t_docs_ok_id = domain_digest(b"wvn-tree-v1\x00", t_docs_ok_c, 1)
        r_docs_ok_c = cbor_encode([
            1, "payroll", "chg_docs_ok", rev_pay_id, [],
            [0, CborMap([("docs/guide.md", [0, [doc_bid, doc_bid, False, False, len(doc_raw), None, None]])])],
            t_docs_ok_id, intent_pay_id, True, 1, None,
            ["agt_docs", 0, "usr_bob", "codex", None, "thr_docs_1", None, None], 12_105,
        ])
        r_docs_ok_id = domain_digest(b"wvn-rev-v1\x00", r_docs_ok_c, 1)
        dp_dk_b, _, dp_dk_m = build_pack("payroll", 2, next_pack_ulid(2), [(doc_bid, 3, doc_raw)])
        tp_dk_b, _, tp_dk_m = build_pack("payroll", 1, next_pack_ulid(2), [(docs_dir_id, 1, docs_dir_c), (t_docs_ok_id, 1, t_docs_ok_c), (r_docs_ok_id, 6, r_docs_ok_c)])
        pub_docs_ok = ["chg_docs_ok", r_docs_ok_id, t_docs_ok_id, intent_pay_id, [], [r_docs_ok_id], 1, [dp_dk_m, tp_dk_m], "agt_docs", "usr_bob", "idem_docs_ok", None, None]
        pub_docs_ok[11] = req_hash_entry("payroll", 10, pub_docs_ok)
        pub_docs_ok[12] = [1, [[docs_tok], docs_opened, agt_mldsa.sign(b"wvn-caller-auth-v1\x00", cbor_encode([1, "payroll", 10, "agt_docs", "usr_bob", "idem_docs_ok", pub_docs_ok[11]]), wdir)]]
        p13_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_110, [["payroll", 10, pub_docs_ok]], node2_mldsa, wdir, repo_seeds)
        verify_history_2050(g0_dig, to_raw_ff(frames + [p13_f16]), dict(post_red_bytes, **{dp_dk_m[0]: dp_dk_b, tp_dk_m[0]: tp_dk_b}), None, wdir)
        # N55a: folder-limited agent editing out-of-lane bands.txt rejected
        r_docs_bad_c = cbor_encode([
            1, "payroll", "chg_docs_bad", rev_pay_id, [],
            [0, CborMap([("bands.txt", [0, [pay2_bid, pay2_bid, False, False, len(pay2_raw), None, None]])])],
            pay_t_mid_id, intent_pay_id, True, 1, None,
            ["agt_docs", 0, "usr_bob", "codex", None, "thr_docs_1", None, None], 12_105,
        ])
        r_docs_bad_id = domain_digest(b"wvn-rev-v1\x00", r_docs_bad_c, 1)
        tp_dkb_b, _, tp_dkb_m = build_pack("payroll", 1, next_pack_ulid(2), [(pay_t_mid_id, 1, pay_t_mid_c), (r_docs_bad_id, 6, r_docs_bad_c)])
        pub_docs_bad = ["chg_docs_bad", r_docs_bad_id, pay_t_mid_id, intent_pay_id, [], [r_docs_bad_id], 1, [dp_p6_m, tp_dkb_m], "agt_docs", "usr_bob", "idem_docs_bad", None, None]
        pub_docs_bad[11] = req_hash_entry("payroll", 10, pub_docs_bad)
        pub_docs_bad[12] = [1, [[docs_tok], docs_opened, agt_mldsa.sign(b"wvn-caller-auth-v1\x00", cbor_encode([1, "payroll", 10, "agt_docs", "usr_bob", "idem_docs_bad", pub_docs_bad[11]]), wdir)]]
        n55a_f16 = sign_frame(16, frames[-1]["fdig"], 2, "node_standby", 12_110, [["payroll", 10, pub_docs_bad]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N55a: folder-limited agent out-of-lane edit rejected",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [n55a_f16]), dict(post_red_bytes, **{dp_p6_m[0]: dp_p6_b, tp_dkb_m[0]: tp_dkb_b}), None, wdir),
            "write lane",
        )
        # N55b: folder-limited agent cannot inherit out-of-lane edit from an already-landed/reverted Change head!
        r_smug_c = cbor_encode([
            1, "payroll", "chg_pay_2", r_rev_b_id, [r_c2_b_land_id],
            [0, CborMap([("README.md", [0, [pay_readme2_bid, pay_readme2_bid, False, False, len(pay_readme2_raw), None, None]])])],
            pay_t2_land_pol_id, intent_pay_id, True, 2, None,
            ["agt_docs", 0, "usr_bob", "codex", None, "thr_docs_1", None, None], 12_225,
        ])
        r_smug_id = domain_digest(b"wvn-rev-v1\x00", r_smug_c, 1)
        tp_smug_b, _, tp_smug_m = build_pack("payroll", 1, next_pack_ulid(2), [(r_smug_id, 6, r_smug_c)])
        pub_smug = ["chg_pay_2", r_smug_id, pay_t2_land_pol_id, intent_pay_id, [r_c2_b_land_id], [r_smug_id], 1, [tp_smug_m], "agt_docs", "usr_bob", "idem_smug", None, None]
        pub_smug[11] = req_hash_entry("payroll", 10, pub_smug)
        pub_smug[12] = [1, [[docs_tok], docs_opened, agt_mldsa.sign(b"wvn-caller-auth-v1\x00", cbor_encode([1, "payroll", 10, "agt_docs", "usr_bob", "idem_smug", pub_smug[11]]), wdir)]]
        n55b_f24 = sign_frame(24, p6_f23["fdig"], 2, "node_standby", 12_230, [["payroll", 10, pub_smug]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N55b: folder-limited agent cannot smuggle out-of-lane edit from landed/reverted parent head",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, p6_f20, p6_f21, p6_f22, p6_f23, n55b_f24]), dict(p6_packs, **{tp_smug_m[0]: tp_smug_b}), None, wdir),
            "write lane",
        )

        # P14 & N56: WriterAutonomous AutoRestack (`origin = 3`) advances QueueEntry.expected_rev cleanly; altered provenance rejected!
        enq_p14_2a = [[0, [1, "main", "chg_pay_2", r_c2_b_ap_id, None, None]], "usr_bob", "usr_bob", "idem_enq_p14", None, None]
        enq_p14_2a[4] = req_hash_entry("payroll", 16, enq_p14_2a)
        enq_p14_2a[5] = sign_direct_cauth(bob_mldsa, "payroll", 16, "usr_bob", "idem_enq_p14", enq_p14_2a[4])
        r_ar_ok_c = cbor_encode([
            1, "payroll", "chg_pay_2", r_mid_b_id, [r_c2_b_ap_id],
            [0, CborMap([("README.md", [0, [pay_readme1_bid, pay_readme1_bid, False, False, len(pay_readme1_raw), None, None]])])],
            pay_t_proj_id, intent_pay_id, True, 3, None,
            ["node_standby", 1, "node_standby", None, None, "node_standby", None, None], 12_140,
        ])
        r_ar_ok_id = domain_digest(b"wvn-rev-v1\x00", r_ar_ok_c, 1)
        tp_ar_b, _, tp_ar_m = build_pack("payroll", 1, next_pack_ulid(2), [(pay_t_proj_id, 1, pay_t_proj_c), (r_ar_ok_id, 6, r_ar_ok_c)])
        pub_ar_ok = ["chg_pay_2", r_ar_ok_id, pay_t_proj_id, intent_pay_id, [r_c2_b_ap_id], [r_ar_ok_id], 1, [tp_ar_m], "node_standby", "node_standby", "idem_ar_ok", None, None]
        pub_ar_ok[11] = req_hash_entry("payroll", 10, pub_ar_ok)
        pub_ar_ok[12] = [2, []]
        win_ar_ok = [
            "payroll", "main", r_mid_b_id, pay_pol_prose_id, pay_pol_prose_id,
            [["chg_pay_2", sap_b_2a, r_ar_ok_id, r_mid_b_id, pay_t_proj_id, pay_t_proj_id, intent_pay_id, 12_160, True]],
            [], [], [], [dp_p6_m, tp_p6b_m, tp_ar_m], None, None,
        ]
        land_ar_ok = [encode_fixed_ulid(2, 9202), win_ar_ok, "node_standby", "node_standby", "idem_l_ar_ok", None, None]
        land_ar_ok[5] = req_hash_entry("payroll", 17, land_ar_ok)
        land_ar_ok[6] = [2, []]
        p14_f18b = sign_frame(19, p6_f18["fdig"], 2, "node_standby", 12_130, [["payroll", 16, enq_p14_2a]], node2_mldsa, wdir, repo_seeds)
        p14_f19 = sign_frame(20, p14_f18b["fdig"], 2, "node_standby", 12_145, [["payroll", 10, pub_ar_ok]], node2_mldsa, wdir, repo_seeds)
        p14_f20 = sign_frame(21, p14_f19["fdig"], 2, "node_standby", 12_160, [["payroll", 17, land_ar_ok]], node2_mldsa, wdir, repo_seeds)
        p14_base_packs = {k: v for k, v in p6_packs.items() if k not in (tp_p6_2b_m[0], tp_p6_rev_m[0])}
        res_p14 = verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p14_f18b, p14_f19, p14_f20]), dict(p14_base_packs, **{tp_ar_m[0]: tp_ar_b}), None, wdir)
        assert res_p14["branch_tips"][("payroll", "main")] == r_ar_ok_id
        r_ar_badp_c = cbor_encode([
            1, "payroll", "chg_pay_2", r_mid_b_id, [r_c2_b_ap_id],
            [0, CborMap([("README.md", [0, [pay_readme1_bid, pay_readme1_bid, False, False, len(pay_readme1_raw), None, None]])])],
            pay_t_proj_id, intent_pay_id, True, 3, None,
            ["node_standby", 1, "node_standby", None, None, "thr_forged", None, None], 12_140,
        ])
        r_ar_badp_id = domain_digest(b"wvn-rev-v1\x00", r_ar_badp_c, 1)
        tp_ar_bad_b, _, tp_ar_bad_m = build_pack("payroll", 1, next_pack_ulid(2), [(pay_t_proj_id, 1, pay_t_proj_c), (r_ar_badp_id, 6, r_ar_badp_c)])
        pub_ar_bad = ["chg_pay_2", r_ar_badp_id, pay_t_proj_id, intent_pay_id, [r_c2_b_ap_id], [r_ar_badp_id], 1, [tp_ar_bad_m], "node_standby", "node_standby", "idem_ar_bad", None, None]
        pub_ar_bad[11] = req_hash_entry("payroll", 10, pub_ar_bad)
        pub_ar_bad[12] = [2, []]
        n56_f19 = sign_frame(20, p14_f18b["fdig"], 2, "node_standby", 12_145, [["payroll", 10, pub_ar_bad]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N56: WriterAutonomous AutoRestack with altered provenance rejected",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p14_f18b, n56_f19]), dict(p14_base_packs, **{tp_ar_bad_m[0]: tp_ar_bad_b}), None, wdir),
            "ERR_WRITER_AUTO_PROVENANCE_ALTERED",
        )

        # N57: QueueAdmissionFence (`S03`: RepoQueueSeq read fence + global co-land consumption exclusion) & EnqueuePolicy candidate branch check!
        # N57a: Same-repo Withdraw(payroll/main, X) + Enqueue(payroll/next, Y, G) rejected symmetrically in BOTH slot orders!
        n57_wd = [[1, ["main", "chg_pay_2"]], "usr_bob", "usr_bob", "idem_n57_wd", None, None]
        n57_wd[4] = req_hash_entry("payroll", 16, n57_wd)
        n57_wd[5] = sign_direct_cauth(bob_mldsa, "payroll", 16, "usr_bob", "idem_n57_wd", n57_wd[4])
        n57_enq = [[0, [2, "next", "chg_other", r_c2_b_land_id, None, [cg_id, cg_n_pay, 2, cg_commit_pay]]], "usr_bob", "usr_bob", "idem_n57_enq", None, None]
        n57_enq[4] = req_hash_entry("payroll", 16, n57_enq)
        n57_enq[5] = sign_direct_cauth(bob_mldsa, "payroll", 16, "usr_bob", "idem_n57_enq", n57_enq[4])
        must_reject("N57a1: Withdraw + cross-branch Enqueue same repo rejected", lambda: assert_frame_disjoint([["payroll", 16, n57_wd], ["payroll", 16, n57_enq]], iss_owner_map), "footprint conflict")
        must_reject("N57a2: cross-branch Enqueue + Withdraw same repo rejected", lambda: assert_frame_disjoint([["payroll", 16, n57_enq], ["payroll", 16, n57_wd]], iss_owner_map), "footprint conflict")
        # N57b: WithdrawApprovals(payroll, B) + Enqueue(payroll/main, X, depends_on=C) rejected symmetrically in BOTH slot orders!
        n57_wa = ["chg_b", 2, "usr_bob", "usr_bob", "idem_n57_wa", None, None]
        n57_wa[5] = req_hash_entry("payroll", 11, n57_wa)
        n57_wa[6] = sign_direct_cauth(bob_mldsa, "payroll", 11, "usr_bob", "idem_n57_wa", n57_wa[5])
        n57_enq_dep = [[0, [4, "main", "chg_x", r_c2_b_land_id, "chg_c", None]], "usr_bob", "usr_bob", "idem_n57_dep", None, None]
        n57_enq_dep[4] = req_hash_entry("payroll", 16, n57_enq_dep)
        n57_enq_dep[5] = sign_direct_cauth(bob_mldsa, "payroll", 16, "usr_bob", "idem_n57_dep", n57_enq_dep[4])
        must_reject("N57b1: WithdrawApprovals + Enqueue same repo rejected", lambda: assert_frame_disjoint([["payroll", 11, n57_wa], ["payroll", 16, n57_enq_dep]], iss_owner_map), "footprint conflict")
        must_reject("N57b2: Enqueue + WithdrawApprovals same repo rejected", lambda: assert_frame_disjoint([["payroll", 16, n57_enq_dep], ["payroll", 11, n57_wa]], iss_owner_map), "footprint conflict")
        # N57c: Cross-repo CommitLanding consuming group_id G + Enqueue(acme/main, Z, G) rejected symmetrically in BOTH slot orders!
        n57_enq_acme = [[0, [1, "main", "chg_acme_cg", rev1_id, None, [cg_id, cg_n_acme, 2, cg_commit_pay]]], "usr_alice", "usr_alice", "idem_n57_acg", None, None]
        n57_enq_acme[4] = req_hash_entry("acme", 16, n57_enq_acme)
        n57_enq_acme[5] = sign_direct_cauth(alice_slh, "acme", 16, "usr_alice", "idem_n57_acg", n57_enq_acme[4])
        n57c_f22a = sign_frame(23, p7_f21["fdig"], 2, "node_standby", 12_160, [["payroll", 17, land_pcg], ["web", 17, land_wcg], ["acme", 16, n57_enq_acme]], node2_mldsa, wdir, repo_seeds, check_disjoint=False)
        n57c_f22b = sign_frame(23, p7_f21["fdig"], 2, "node_standby", 12_160, [["acme", 16, n57_enq_acme], ["payroll", 17, land_pcg], ["web", 17, land_wcg]], node2_mldsa, wdir, repo_seeds, check_disjoint=False)
        must_reject("N57c1: Co-landing consuming group_id + foreign Enqueue(same group_id) rejected", lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, p7_f19b, p7_f20, p7_f21, n57c_f22a]), p7_packs, None, wdir), "co_land_group consumed")
        must_reject("N57c2: Foreign Enqueue(same group_id) + co-landing consuming group_id rejected", lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, p7_f19b, p7_f20, p7_f21, n57c_f22b]), p7_packs, None, wdir), "co_land_group consumed")
        # N57d: Enqueue on unconfigured branch rejected when active is BootstrapPolicy and candidate PolicyConfig names only main!
        n57d_enq = [[0, [1, "unconfigured", "chg_ev_pol", r_ev_pol_id, None, None]], "usr_bob", "usr_bob", "idem_n57d_enq", None, None]
        n57d_enq[4] = req_hash_entry("payroll", 16, n57d_enq)
        n57d_enq[5] = sign_direct_cauth(bob_mldsa, "payroll", 16, "usr_bob", "idem_n57d_enq", n57d_enq[4])
        n57d_f17 = sign_frame(17, ev_f16["fdig"], 2, "node_standby", 12_112, [["payroll", 16, n57d_enq]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N57d: Enqueue checks candidate PolicyConfig.branches even when active branch uses BootstrapPolicy",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [ev_f16, n57d_f17]), dict(post_red_bytes, **{dp_ev_m[0]: dp_ev_b, tp_ev_m[0]: tp_ev_b}), None, wdir),
            "ERR_UNCONFIGURED_BRANCH",
        )
        # N57e: Filtered payroll-only bundle enforces PS-MUT-00 footprint conflict on visible Withdraw + Enqueue just like full bundle!
        n57e_enq_solo = [[0, [2, "main", "chg_ev_pol", r_ev_pol_id, None, None]], "usr_bob", "usr_bob", "idem_n57e_enq", None, None]
        n57e_enq_solo[4] = req_hash_entry("payroll", 16, n57e_enq_solo)
        n57e_enq_solo[5] = sign_direct_cauth(bob_mldsa, "payroll", 16, "usr_bob", "idem_n57e_enq", n57e_enq_solo[4])
        n57e_f21 = sign_frame(21, p6_f20["fdig"], 2, "node_standby", 12_155, [["payroll", 16, n57_wd], ["payroll", 16, n57e_enq_solo]], node2_mldsa, wdir, repo_seeds, check_disjoint=False)
        n57e_ff_pay = [
            [f["hdr_cbor"], f["writer_key_id"], f["writer_sig"], [
                [0, e] if e[0] in (None, "payroll") else [1, [f["scope_tags"][i], f["body_digests"][i]]]
                for i, e in enumerate(f["entries"])
            ]]
            for f in (frames + [p6_f16, p6_f17, p6_f18, p6_f19, p6_f20, n57e_f21])
        ]
        n57e_pay_packs = {k: v for k, v in p6_no_rev_packs.items() if k.startswith("packs/payroll/")}
        must_reject(
            "N57e: Filtered single-repo bundle enforces PS-MUT-00 on visible Withdraw + Enqueue",
            lambda: verify_history_2050(g0_dig, n57e_ff_pay, n57e_pay_packs, "payroll", wdir),
            "footprint conflict",
        )

        # P15 & N58: Post-revert RedactContent erasure (`PS-MUT-LAND-01`), Shape 3 pure fix-forward retraction,
        #            AgentActor / unenrolled-handle / parent-agent revocation (`PS-WIRE-TOK-01`), role-loss on QueueEntry & pair auto_enqueue block!
        # P15: Selective revert merging cleanly, followed by RedactContent erasing the leaked version -> passes in full store AND payroll-only bundle!
        p15_f0 = b"l1\nl2\nl3\nl4\nl5\nl6\nl7\nl8\n"
        p15_f1 = b"l1\nSECRET=hunter2\nl2\nl3\nl4\nl5\nl6\nl7\nl8\n"
        p15_f2 = b"l1\nSECRET=hunter2\nl2\nl3\nl4\nl5\nl6\nl7-edited\nl8\n"
        p15_f3 = b"l1\nl2\nl3\nl4\nl5\nl6\nl7-edited\nl8\n"
        p15_b0, p15_b1, p15_b2, p15_b3 = [digest_obj(x, 1) for x in (p15_f0, p15_f1, p15_f2, p15_f3)]
        def _mk_pay_t(bid_x: list, raw_x: bytes) -> tuple[bytes, list]:
            tc = cbor_encode([1, False, False, [["bands.txt", [0, [blob_pay_id, blob_pay_id, False, False, len(raw_pay)]]], ["cfg.txt", [0, [bid_x, bid_x, False, False, len(raw_x)]]]]])
            return tc, domain_digest(b"wvn-tree-v1\x00", tc, 1)
        p15_t0_c, p15_t0_id = _mk_pay_t(p15_b0, p15_f0)
        p15_t1_c, p15_t1_id = _mk_pay_t(p15_b1, p15_f1)
        p15_t2_c, p15_t2_id = _mk_pay_t(p15_b2, p15_f2)
        p15_t3_c, p15_t3_id = _mk_pay_t(p15_b3, p15_f3)
        p15_r0_c = cbor_encode([1, "payroll", "chg_p15_0", rev_pay_id, [], [0, CborMap([("cfg.txt", [0, [p15_b0, p15_b0, False, False, len(p15_f0), None, None]])])], p15_t0_id, intent_pay_id, True, 1, None, ["usr_bob", 0, "usr_bob", None, None, "thr_p15_0", None, None], 12_100])
        p15_r0_id = domain_digest(b"wvn-rev-v1\x00", p15_r0_c, 1)
        p15_r1_c = cbor_encode([1, "payroll", "chg_p15_1", p15_r0_id, [], [0, CborMap([("cfg.txt", [0, [p15_b1, p15_b1, False, False, len(p15_f1), None, None]])])], p15_t1_id, intent_pay_id, True, 1, None, ["usr_bob", 0, "usr_bob", None, None, "thr_p15_1", None, None], 12_110])
        p15_r1_id = domain_digest(b"wvn-rev-v1\x00", p15_r1_c, 1)
        p15_r2_c = cbor_encode([1, "payroll", "chg_p15_2", p15_r1_id, [], [0, CborMap([("cfg.txt", [0, [p15_b2, p15_b2, False, False, len(p15_f2), None, None]])])], p15_t2_id, intent_pay_id, True, 1, None, ["usr_bob", 0, "usr_bob", None, None, "thr_p15_2", None, None], 12_120])
        p15_r2_id = domain_digest(b"wvn-rev-v1\x00", p15_r2_c, 1)
        p15_r3_c = cbor_encode([1, "payroll", "chg_p15_rv", p15_r2_id, [], [0, CborMap([("cfg.txt", [0, [p15_b3, p15_b3, False, False, len(p15_f3), None, None]])])], p15_t3_id, intent_pay_id, True, 6, None, ["usr_bob", 0, "usr_bob", None, None, "thr_p15_3", None, None], 12_130])
        p15_r3_id = domain_digest(b"wvn-rev-v1\x00", p15_r3_c, 1)
        p15_dp0_b, _, p15_dp0_m = build_pack("payroll", 2, next_pack_ulid(2), [(p15_b0, 3, p15_f0)])
        p15_dp1_b, _, p15_dp1_m = build_pack("payroll", 2, next_pack_ulid(2), [(p15_b1, 3, p15_f1)])
        p15_dp2_b, _, p15_dp2_m = build_pack("payroll", 2, next_pack_ulid(2), [(p15_b2, 3, p15_f2), (p15_b3, 3, p15_f3)])
        p15_tp_b, _, p15_tp_m = build_pack("payroll", 1, next_pack_ulid(2), [
            (p15_t0_id, 1, p15_t0_c), (p15_t1_id, 1, p15_t1_c), (p15_t2_id, 1, p15_t2_c),
            (p15_r0_id, 6, p15_r0_c), (p15_r1_id, 6, p15_r1_c), (p15_r2_id, 6, p15_r2_c),
        ])
        p15_tp3_b, _, p15_tp3_m = build_pack("payroll", 1, next_pack_ulid(2), [
            (p15_t3_id, 1, p15_t3_c), (p15_r3_id, 6, p15_r3_c),
        ])
        def _mk_pub_land(chg_n: str, rid_x: list, tid_x: list, base_r: list, base_t: list, packs_x: list, clk_x: int, ulid_n: int, ret_x: list | None = None) -> tuple[list, list]:
            pb = [chg_n, rid_x, tid_x, intent_pay_id, [], [rid_x], 1, packs_x, "usr_bob", "usr_bob", f"idem_p_{chg_n}", None, None]
            pb[11] = req_hash_entry("payroll", 10, pb)
            pb[12] = sign_direct_cauth(bob_mldsa, "payroll", 10, "usr_bob", f"idem_p_{chg_n}", pb[11])
            ac = cbor_encode([1, "payroll", chg_n, "main", rid_x, tid_x, base_t, "usr_alice", "usr_alice", 0, f"thr_a_{chg_n}", clk_x])
            sa = [ac, [0, alice_slh.key_id], alice_slh.sign(b"wvn-approval-v1\x00", ac, wdir)]
            wn = ["payroll", "main", base_r, BOOTSTRAP_POLICY_ID, BOOTSTRAP_POLICY_ID, [[chg_n, sa, rid_x, base_r, tid_x, None, intent_pay_id, clk_x + 2, True]], [], [], [], [p15_tp_m], None, ret_x]
            ld = [encode_fixed_ulid(2, ulid_n), wn, "usr_alice", "usr_alice", f"idem_l_{chg_n}", None, None]
            ld[5] = req_hash_entry("payroll", 17, ld)
            ld[6] = sign_direct_cauth(alice_slh, "payroll", 17, "usr_alice", f"idem_l_{chg_n}", ld[5])
            return pb, ld
        p15_p0, p15_l0 = _mk_pub_land("chg_p15_0", p15_r0_id, p15_t0_id, rev_pay_id, tree_pay_id, [p15_dp0_m, p15_tp_m], 12_102, 9300)
        p15_p1, p15_l1 = _mk_pub_land("chg_p15_1", p15_r1_id, p15_t1_id, p15_r0_id, p15_t0_id, [p15_dp1_m], 12_112, 9301)
        p15_p2, p15_l2 = _mk_pub_land("chg_p15_2", p15_r2_id, p15_t2_id, p15_r1_id, p15_t1_id, [p15_dp2_m], 12_122, 9302)
        p15_p3, p15_l3 = _mk_pub_land("chg_p15_rv", p15_r3_id, p15_t3_id, p15_r2_id, p15_t2_id, [p15_tp3_m], 12_132, 9303, ret_x=[p15_r1_id, [p15_r1_id, p15_r2_id], [], True])
        p15_ret_ref1, p15_ret_widx1 = extract_retired_pack_ref(p15_dp1_b, p15_dp1_m)
        p15_rw_tp_b, _, p15_rw_tp_m = build_pack("payroll", 1, next_pack_ulid(2), [(p15_dp1_m[3], 16, p15_ret_widx1)])
        p15_red_vote = sign_op(alice_slh, 2, "usr_alice", "idem_p15_red", 12_140, 20_000, 20, ["payroll", [p15_b1], [p15_rw_tp_m], [p15_ret_ref1], 0])
        p15_fs = list(frames)
        for p15_ent, p15_clk in [
            (["payroll", 10, p15_p0], 12_101), (["payroll", 17, p15_l0], 12_105),
            (["payroll", 10, p15_p1], 12_111), (["payroll", 17, p15_l1], 12_115),
            (["payroll", 10, p15_p2], 12_121), (["payroll", 17, p15_l2], 12_125),
            (["payroll", 10, p15_p3], 12_131), (["payroll", 17, p15_l3], 12_135),
            (["payroll", 20, [[p15_b1], [p15_rw_tp_m], [p15_ret_ref1], 0, [p15_red_vote]]], 12_145),
        ]:
            p15_fs.append(sign_frame(len(p15_fs), p15_fs[-1]["fdig"], 2, "node_standby", p15_clk, [p15_ent], node2_mldsa, wdir, repo_seeds))
        p15_surv = dict(post_red_bytes, **{p15_dp0_m[0]: p15_dp0_b, p15_dp2_m[0]: p15_dp2_b, p15_tp_m[0]: p15_tp_b, p15_tp3_m[0]: p15_tp3_b, p15_rw_tp_m[0]: p15_rw_tp_b})
        res_p15 = verify_history_2050(g0_dig, to_raw_ff(p15_fs), p15_surv, None, wdir)
        assert res_p15["branch_tips"][("payroll", "main")] == p15_r3_id
        # Shape 3 pure fix-forward retraction (expected_tip != revert_rev_id, cand.tree == expected_tip.tree) succeeds; solo-tip no-op rejects!
        p15_rff_c = cbor_encode([1, "payroll", "chg_p15_ff", p15_r2_id, [], [0, CborMap([])], p15_t2_id, intent_pay_id, True, 6, None, ["usr_bob", 0, "usr_bob", None, None, "thr_p15_ff", None, None], 12_130])
        p15_rff_id = domain_digest(b"wvn-rev-v1\x00", p15_rff_c, 1)
        p15_tp_ff_b, _, p15_tp_ff_m = build_pack("payroll", 1, next_pack_ulid(2), [(p15_rff_id, 6, p15_rff_c)])
        p15_pff, p15_lff = _mk_pub_land("chg_p15_ff", p15_rff_id, p15_t2_id, p15_r2_id, p15_t2_id, [p15_tp_ff_m], 12_132, 9304, ret_x=[p15_r1_id, [p15_r1_id, p15_r2_id], [], True])
        p15_ff_fs = list(p15_fs[:-3])
        p15_ff_fs.append(sign_frame(len(p15_ff_fs), p15_ff_fs[-1]["fdig"], 2, "node_standby", 12_131, [["payroll", 10, p15_pff]], node2_mldsa, wdir, repo_seeds))
        p15_ff_fs.append(sign_frame(len(p15_ff_fs), p15_ff_fs[-1]["fdig"], 2, "node_standby", 12_135, [["payroll", 17, p15_lff]], node2_mldsa, wdir, repo_seeds))
        p15_ff_packs = dict(post_red_bytes, **{p15_dp0_m[0]: p15_dp0_b, p15_dp1_m[0]: p15_dp1_b, p15_dp2_m[0]: p15_dp2_b, p15_tp_m[0]: p15_tp_b, p15_tp_ff_m[0]: p15_tp_ff_b})
        verify_history_2050(g0_dig, to_raw_ff(p15_ff_fs), p15_ff_packs, None, wdir)
        # N58a: Solo-tip no-op retraction (expected_tip == revert_rev_id, cand.tree == expected_tip.tree) rejected!
        p15_rno_c = cbor_encode([1, "payroll", "chg_p15_no", p15_r1_id, [], [0, CborMap([])], p15_t1_id, intent_pay_id, True, 6, None, ["usr_bob", 0, "usr_bob", None, None, "thr_p15_no", None, None], 12_120])
        p15_rno_id = domain_digest(b"wvn-rev-v1\x00", p15_rno_c, 1)
        p15_tp_no_b, _, p15_tp_no_m = build_pack("payroll", 1, next_pack_ulid(2), [(p15_rno_id, 6, p15_rno_c)])
        p15_pno, p15_lno = _mk_pub_land("chg_p15_no", p15_rno_id, p15_t1_id, p15_r1_id, p15_t1_id, [p15_tp_no_m], 12_122, 9305, ret_x=[p15_r1_id, [p15_r1_id], [], True])
        n58a_fs = list(p15_fs[:-5])
        n58a_fs.append(sign_frame(len(n58a_fs), n58a_fs[-1]["fdig"], 2, "node_standby", 12_121, [["payroll", 10, p15_pno]], node2_mldsa, wdir, repo_seeds))
        n58a_fs.append(sign_frame(len(n58a_fs), n58a_fs[-1]["fdig"], 2, "node_standby", 12_125, [["payroll", 17, p15_lno]], node2_mldsa, wdir, repo_seeds))
        must_reject(
            "N58a: Solo-tip no-op RetractRecord rejected",
            lambda: verify_history_2050(g0_dig, to_raw_ff(n58a_fs), dict(post_red_bytes, **{p15_dp0_m[0]: p15_dp0_b, p15_dp1_m[0]: p15_dp1_b, p15_tp_m[0]: p15_tp_b, p15_tp_no_m[0]: p15_tp_no_b}), None, wdir),
            "RetractRecord false revert",
        )
        # N58b/c: Revoking an AgentActor (or unenrolled agent handle / parent agent) blocks both new delegated actions AND queued WriterAutonomous CommitLanding!
        enr_agt_e = sign_op(alice_slh, 2, "usr_alice", "idem_enr_agte", 12_102, 20_000, 3, ["agt_e", 2, "usr_bob", None])
        rev_agt_e = sign_op(alice_slh, 2, "usr_alice", "idem_rev_agte", 12_104, 20_000, 8, [[1, "agt_e"], "misbehaves"])
        agte_tid = b"\x77" * 16
        agte_rc = [compute_tok_repo_grant_commit("payroll", agte_tid, [None], [], repo_seeds, 1)]
        agte_tok_c = cbor_encode([1, agte_tid, [], iss_slh.key_id, [agt_mldsa.key_id, agt_mldsa.vk], "agt_e", 0, "usr_bob", "codex", "thr_agte", agte_rc, 0b11111, 12_000, 30_000])
        agte_tok = [agte_tok_c, iss_slh.sign(b"wvn-cap-token-v1\x00", agte_tok_c, wdir)]
        agte_enq = [[0, [1, "main", "chg_pay_2", r_c2_b_land_id, None, None]], "agt_e", "usr_bob", "idem_agte_enq", None, None]
        agte_enq[4] = req_hash_entry("payroll", 16, agte_enq)
        agte_enq[5] = [1, [[agte_tok], [[[None], []]], agt_mldsa.sign(b"wvn-caller-auth-v1\x00", cbor_encode([1, "payroll", 16, "agt_e", "usr_bob", "idem_agte_enq", agte_enq[4]]), wdir)]]
        n58b_f19b = sign_frame(20, p6_f19["fdig"], 2, "node_standby", 12_146, [[None, 3, [enr_agt_e]]], node2_mldsa, wdir, repo_seeds)
        n58b_f20 = sign_frame(21, n58b_f19b["fdig"], 2, "node_standby", 12_148, [[None, 8, [rev_agt_e]]], node2_mldsa, wdir, repo_seeds)
        n58b_f21 = sign_frame(22, n58b_f20["fdig"], 2, "node_standby", 12_150, [["payroll", 16, agte_enq]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N58b: Revoking AgentActor identity blocks delegated Enqueue",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, n58b_f19b, n58b_f20, n58b_f21]), p6_no_rev_packs, None, wdir),
            "revoked token signer key, sponsor, or actor",
        )
        n58c_f20 = sign_frame(21, n58b_f19b["fdig"], 2, "node_standby", 12_148, [["payroll", 16, agte_enq]], node2_mldsa, wdir, repo_seeds)
        n58c_f21 = sign_frame(22, n58c_f20["fdig"], 2, "node_standby", 12_152, [[None, 8, [rev_agt_e]]], node2_mldsa, wdir, repo_seeds)
        n58c_f22 = sign_frame(23, n58c_f21["fdig"], 2, "node_standby", 12_160, [["payroll", 17, land_p2]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N58c: Revoking AgentActor after Enqueue blocks WriterAutonomous CommitLanding",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, n58b_f19b, n58c_f20, n58c_f21, n58c_f22]), p6_no_rev_packs, None, wdir),
            "ERR_QUEUE_CALLER_REVOKED",
        )
        # N58d: Removing queue caller's QueueManage role on repo blocks WriterAutonomous CommitLanding
        rm_bob_role = sign_op(alice_slh, 2, "usr_alice", "idem_rm_bob_pay", 12_152, 20_000, 7, [0, [False, "payroll", "usr_bob", 2]])
        n58d_f21 = sign_frame(21, p6_f20["fdig"], 2, "node_standby", 12_154, [["payroll", 7, [rm_bob_role]]], node2_mldsa, wdir, repo_seeds)
        n58d_f22 = sign_frame(22, n58d_f21["fdig"], 2, "node_standby", 12_160, [["payroll", 17, land_p2]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N58d: Removing queue caller's repository role blocks WriterAutonomous CommitLanding",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, p6_f20, n58d_f21, n58d_f22]), p6_no_rev_packs, None, wdir),
            "ERR_QUEUE_CALLER_REVOKED",
        )
        # N58e: Fixing a Change that was last queued in a CoLandGroupSpec blocks solo WriterAutonomous auto_enqueue!
        r_c2_fix_c = cbor_encode([
            1, "payroll", "chg_pay_2", r_mid_b_id, [r_c2_b_land_id],
            [0, CborMap([("README.md", [0, [pay_readme1_bid, pay_readme1_bid, False, False, len(pay_readme1_raw), None, None]])])],
            pay_t_proj_id, intent_pay_id, True, 2, None,
            ["usr_bob", 0, "usr_bob", None, None, "thr_p2fix", None, None], 12_155,
        ])
        r_c2_fix_id = domain_digest(b"wvn-rev-v1\x00", r_c2_fix_c, 1)
        tp_p2f_b, _, tp_p2f_m = build_pack("payroll", 1, next_pack_ulid(2), [(r_c2_fix_id, 6, r_c2_fix_c)])
        pub_c2_fix = ["chg_pay_2", r_c2_fix_id, pay_t_proj_id, intent_pay_id, [r_c2_b_land_id], [r_c2_fix_id], 1, [tp_p2f_m], "usr_bob", "usr_bob", "idem_p2_fix", None, None]
        pub_c2_fix[11] = req_hash_entry("payroll", 10, pub_c2_fix)
        pub_c2_fix[12] = sign_direct_cauth(bob_mldsa, "payroll", 10, "usr_bob", "idem_p2_fix", pub_c2_fix[11])
        auto_enq_split = [[0, [2, "main", "chg_pay_2", r_c2_fix_id, None, None]], "node_standby", "node_standby", "idem_split_ae", None, None]
        auto_enq_split[4] = req_hash_entry("payroll", 16, auto_enq_split)
        auto_enq_split[5] = [2, []]
        n58e_f22 = sign_frame(23, p7_f21["fdig"], 2, "node_standby", 12_156, [["payroll", 10, pub_c2_fix]], node2_mldsa, wdir, repo_seeds)
        n58e_f23 = sign_frame(24, n58e_f22["fdig"], 2, "node_standby", 12_158, [["payroll", 16, auto_enq_split]], node2_mldsa, wdir, repo_seeds)
        must_reject(
            "N58e: Fixing a Change last queued in a CoLandGroupSpec blocks solo WriterAutonomous auto_enqueue",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, p7_f19b, p7_f20, p7_f21, n58e_f22, n58e_f23]), dict(p7_packs, **{tp_p2f_m[0]: tp_p2f_b}), None, wdir),
            "ERR_AUTO_ENQUEUE_BLOCKED",
        )

        # P16: Conflict eviction (`EvictReason::MergeConflict`) followed by RedactContent erasing TWO versions of the conflicting file
        #      still passes full-store and single-repo bundle verification (`PS-WIRE-LOG-05`).
        p16_fb = b"a\npw = hunter2\nc\n"
        p16_fc = b"a\npw = hunter2 # cand\nc\n"
        p16_fm = b"a\npw = hunter2 # main\nc\n"
        p16_bb, p16_bc, p16_bm = [digest_obj(x, 1) for x in (p16_fb, p16_fc, p16_fm)]
        p16_tb_c, p16_tb_id = _mk_pay_t(p16_bb, p16_fb)
        p16_tc_c, p16_tc_id = _mk_pay_t(p16_bc, p16_fc)
        p16_tm_c, p16_tm_id = _mk_pay_t(p16_bm, p16_fm)
        p16_rb_c = cbor_encode([1, "payroll", "chg_p16_b", rev_pay_id, [], [0, CborMap([("cfg.txt", [0, [p16_bb, p16_bb, False, False, len(p16_fb), None, None]])])], p16_tb_id, intent_pay_id, True, 1, None, ["usr_bob", 0, "usr_bob", None, None, "thr_p16_b", None, None], 12_100])
        p16_rb_id = domain_digest(b"wvn-rev-v1\x00", p16_rb_c, 1)
        p16_rc_c = cbor_encode([1, "payroll", "chg_p16_c", p16_rb_id, [], [0, CborMap([("cfg.txt", [0, [p16_bc, p16_bc, False, False, len(p16_fc), None, None]])])], p16_tc_id, intent_pay_id, True, 1, None, ["usr_bob", 0, "usr_bob", None, None, "thr_p16_c", None, None], 12_110])
        p16_rc_id = domain_digest(b"wvn-rev-v1\x00", p16_rc_c, 1)
        p16_rm_c = cbor_encode([1, "payroll", "chg_p16_m", p16_rb_id, [], [0, CborMap([("cfg.txt", [0, [p16_bm, p16_bm, False, False, len(p16_fm), None, None]])])], p16_tm_id, intent_pay_id, True, 1, None, ["usr_bob", 0, "usr_bob", None, None, "thr_p16_m", None, None], 12_115])
        p16_rm_id = domain_digest(b"wvn-rev-v1\x00", p16_rm_c, 1)
        p16_dpb_b, _, p16_dpb_m = build_pack("payroll", 2, next_pack_ulid(2), [(p16_bb, 3, p16_fb)])
        p16_dpc_b, _, p16_dpc_m = build_pack("payroll", 2, next_pack_ulid(2), [(p16_bc, 3, p16_fc)])
        p16_dpm_b, _, p16_dpm_m = build_pack("payroll", 2, next_pack_ulid(2), [(p16_bm, 3, p16_fm)])
        p16_tp_b, _, p16_tp_m = build_pack("payroll", 1, next_pack_ulid(2), [
            (p16_tb_id, 1, p16_tb_c), (p16_tc_id, 1, p16_tc_c), (p16_tm_id, 1, p16_tm_c),
            (p16_rb_id, 6, p16_rb_c), (p16_rc_id, 6, p16_rc_c), (p16_rm_id, 6, p16_rm_c),
        ])
        p16_pb = ["chg_p16_b", p16_rb_id, p16_tb_id, intent_pay_id, [], [p16_rb_id], 1, [p16_dpb_m, p16_tp_m], "usr_bob", "usr_bob", "idem_p16_pb", None, None]
        p16_pb[11] = req_hash_entry("payroll", 10, p16_pb)
        p16_pb[12] = sign_direct_cauth(bob_mldsa, "payroll", 10, "usr_bob", "idem_p16_pb", p16_pb[11])
        p16_ac_b = cbor_encode([1, "payroll", "chg_p16_b", "main", p16_rb_id, p16_tb_id, tree_pay_id, "usr_alice", "usr_alice", 0, "thr_a_p16_b", 12_102])
        p16_sa_b = [p16_ac_b, [0, alice_slh.key_id], alice_slh.sign(b"wvn-approval-v1\x00", p16_ac_b, wdir)]
        p16_lb = [encode_fixed_ulid(2, 9310), ["payroll", "main", rev_pay_id, BOOTSTRAP_POLICY_ID, BOOTSTRAP_POLICY_ID, [["chg_p16_b", p16_sa_b, p16_rb_id, rev_pay_id, p16_tb_id, None, intent_pay_id, 12_104, True]], [], [], [], [p16_tp_m], None, None], "usr_alice", "usr_alice", "idem_p16_lb", None, None]
        p16_lb[5] = req_hash_entry("payroll", 17, p16_lb)
        p16_lb[6] = sign_direct_cauth(alice_slh, "payroll", 17, "usr_alice", "idem_p16_lb", p16_lb[5])
        p16_pc = ["chg_p16_c", p16_rc_id, p16_tc_id, intent_pay_id, [], [p16_rc_id], 1, [p16_dpc_m], "usr_bob", "usr_bob", "idem_p16_pc", None, None]
        p16_pc[11] = req_hash_entry("payroll", 10, p16_pc)
        p16_pc[12] = sign_direct_cauth(bob_mldsa, "payroll", 10, "usr_bob", "idem_p16_pc", p16_pc[11])
        p16_enq_c = [[0, [1, "main", "chg_p16_c", p16_rc_id, None, None]], "usr_bob", "usr_bob", "idem_p16_ec", None, None]
        p16_enq_c[4] = req_hash_entry("payroll", 16, p16_enq_c)
        p16_enq_c[5] = sign_direct_cauth(bob_mldsa, "payroll", 16, "usr_bob", "idem_p16_ec", p16_enq_c[4])
        p16_pm = ["chg_p16_m", p16_rm_id, p16_tm_id, intent_pay_id, [], [p16_rm_id], 1, [p16_dpm_m], "usr_bob", "usr_bob", "idem_p16_pm", None, None]
        p16_pm[11] = req_hash_entry("payroll", 10, p16_pm)
        p16_pm[12] = sign_direct_cauth(bob_mldsa, "payroll", 10, "usr_bob", "idem_p16_pm", p16_pm[11])
        p16_ac_m = cbor_encode([1, "payroll", "chg_p16_m", "main", p16_rm_id, p16_tm_id, p16_tb_id, "usr_alice", "usr_alice", 0, "thr_a_p16_m", 12_117])
        p16_sa_m = [p16_ac_m, [0, alice_slh.key_id], alice_slh.sign(b"wvn-approval-v1\x00", p16_ac_m, wdir)]
        p16_lm = [encode_fixed_ulid(2, 9311), ["payroll", "main", p16_rb_id, BOOTSTRAP_POLICY_ID, BOOTSTRAP_POLICY_ID, [["chg_p16_m", p16_sa_m, p16_rm_id, p16_rb_id, p16_tm_id, None, intent_pay_id, 12_119, True]], [], [], [], [p16_tp_m], None, None], "usr_alice", "usr_alice", "idem_p16_lm", None, None]
        p16_lm[5] = req_hash_entry("payroll", 17, p16_lm)
        p16_lm[6] = sign_direct_cauth(alice_slh, "payroll", 17, "usr_alice", "idem_p16_lm", p16_lm[5])
        p16_ev = [[2, ["main", "chg_p16_c", 1, [0, [p16_rm_id]]]], "node_standby", "node_standby", "idem_p16_ev", None, None]
        p16_ev[4] = req_hash_entry("payroll", 16, p16_ev)
        p16_ev[5] = [2, []]
        p16_ref_b, p16_widx_b = extract_retired_pack_ref(p16_dpb_b, p16_dpb_m)
        p16_ref_c, p16_widx_c = extract_retired_pack_ref(p16_dpc_b, p16_dpc_m)
        p16_rw_tp_b, _, p16_rw_tp_m = build_pack("payroll", 1, next_pack_ulid(2), [(p16_dpb_m[3], 16, p16_widx_b), (p16_dpc_m[3], 16, p16_widx_c)])
        p16_red_v = sign_op(alice_slh, 2, "usr_alice", "idem_p16_red", 12_128, 20_000, 20, ["payroll", [p16_bb, p16_bc], [p16_rw_tp_m], [p16_ref_b, p16_ref_c], 0])
        p16_fs = list(frames)
        for p16_ent, p16_clk in [
            (["payroll", 10, p16_pb], 12_101), (["payroll", 17, p16_lb], 12_105),
            (["payroll", 10, p16_pc], 12_111), (["payroll", 16, p16_enq_c], 12_112),
            (["payroll", 10, p16_pm], 12_116), (["payroll", 17, p16_lm], 12_120),
            (["payroll", 16, p16_ev], 12_125),
            (["payroll", 20, [[p16_bb, p16_bc], [p16_rw_tp_m], [p16_ref_b, p16_ref_c], 0, [p16_red_v]]], 12_130),
        ]:
            p16_fs.append(sign_frame(len(p16_fs), p16_fs[-1]["fdig"], 2, "node_standby", p16_clk, [p16_ent], node2_mldsa, wdir, repo_seeds))
        p16_surv = dict(post_red_bytes, **{p16_dpm_m[0]: p16_dpm_b, p16_tp_m[0]: p16_tp_b, p16_rw_tp_m[0]: p16_rw_tp_b})
        res_p16 = verify_history_2050(g0_dig, to_raw_ff(p16_fs), p16_surv, None, wdir)
        assert res_p16["changes"][("payroll", "chg_p16_c")]["status"] == 6
        p16_pay_frames = [
            [
                f["hdr_cbor"], f["writer_key_id"], f["writer_sig"],
                [[0, e] if (e[0] is None or e[0] == "payroll") else [1, [f["scope_tags"][i], f["body_digests"][i]]] for i, e in enumerate(f["entries"])],
            ]
            for f in p16_fs
        ]
        res_p16_pay = verify_history_2050(g0_dig, p16_pay_frames, {k: v for k, v in p16_surv.items() if k.startswith("packs/payroll/")}, "payroll", wdir)
        assert res_p16_pay["changes"][("payroll", "chg_p16_c")]["status"] == 6

        # N59: Full rollback (Shape 1) rolling back leak + later edit on same file, followed by RedactContent erasing the leaked version ->
        #      dependent Change naming the rolled-back later Change is STILL refused both before and after erasure!
        n59_rb_c = cbor_encode([1, "payroll", "chg_n59_rb", p15_r2_id, [], [0, CborMap([("cfg.txt", [0, [p15_b0, p15_b0, False, False, len(p15_f0), None, None]])])], p15_t0_id, intent_pay_id, True, 6, None, ["usr_bob", 0, "usr_bob", None, None, "thr_n59_rb", None, None], 12_130])
        n59_rb_id = domain_digest(b"wvn-rev-v1\x00", n59_rb_c, 1)
        n59_d_c = cbor_encode([1, "payroll", "chg_n59_d", n59_rb_id, [], [0, CborMap([])], p15_t0_id, intent_pay_id, True, 1, None, ["usr_bob", 0, "usr_bob", None, None, "thr_n59_d", None, None], 12_140])
        n59_d_id = domain_digest(b"wvn-rev-v1\x00", n59_d_c, 1)
        n59_tp_b, _, n59_tp_m = build_pack("payroll", 1, next_pack_ulid(2), [(n59_rb_id, 6, n59_rb_c)])
        n59_tpd_b, _, n59_tpd_m = build_pack("payroll", 1, next_pack_ulid(2), [(n59_d_id, 6, n59_d_c)])
        n59_prb, n59_lrb = _mk_pub_land("chg_n59_rb", n59_rb_id, p15_t0_id, p15_r2_id, p15_t2_id, [n59_tp_m], 12_132, 9312, ret_x=[p15_r1_id, [p15_r1_id, p15_r2_id], [], True])
        n59_pd = ["chg_n59_d", n59_d_id, p15_t0_id, intent_pay_id, [], [n59_d_id], 1, [n59_tpd_m], "usr_bob", "usr_bob", "idem_n59_pd", None, None]
        n59_pd[11] = req_hash_entry("payroll", 10, n59_pd)
        n59_pd[12] = sign_direct_cauth(bob_mldsa, "payroll", 10, "usr_bob", "idem_n59_pd", n59_pd[11])
        n59_enq = [[0, [1, "main", "chg_n59_d", n59_d_id, "chg_p15_2", None]], "usr_bob", "usr_bob", "idem_n59_eq", None, None]
        n59_enq[4] = req_hash_entry("payroll", 16, n59_enq)
        n59_enq[5] = sign_direct_cauth(bob_mldsa, "payroll", 16, "usr_bob", "idem_n59_eq", n59_enq[4])
        n59_base_fs = list(p15_fs[:-3])
        n59_base_fs.append(sign_frame(len(n59_base_fs), n59_base_fs[-1]["fdig"], 2, "node_standby", 12_131, [["payroll", 10, n59_prb]], node2_mldsa, wdir, repo_seeds))
        n59_base_fs.append(sign_frame(len(n59_base_fs), n59_base_fs[-1]["fdig"], 2, "node_standby", 12_135, [["payroll", 17, n59_lrb]], node2_mldsa, wdir, repo_seeds))
        n59_red_fs = list(n59_base_fs)
        n59_red_fs.append(sign_frame(len(n59_red_fs), n59_red_fs[-1]["fdig"], 2, "node_standby", 12_145, [["payroll", 20, [[p15_b1], [p15_rw_tp_m], [p15_ret_ref1], 0, [p15_red_vote]]]], node2_mldsa, wdir, repo_seeds))
        n59_red_fs.append(sign_frame(len(n59_red_fs), n59_red_fs[-1]["fdig"], 2, "node_standby", 12_148, [["payroll", 10, n59_pd]], node2_mldsa, wdir, repo_seeds))
        n59_red_fs.append(sign_frame(len(n59_red_fs), n59_red_fs[-1]["fdig"], 2, "node_standby", 12_150, [["payroll", 16, n59_enq]], node2_mldsa, wdir, repo_seeds))
        n59_surv = dict(post_red_bytes, **{p15_dp0_m[0]: p15_dp0_b, p15_dp2_m[0]: p15_dp2_b, p15_tp_m[0]: p15_tp_b, n59_tp_m[0]: n59_tp_b, n59_tpd_m[0]: n59_tpd_b, p15_rw_tp_m[0]: p15_rw_tp_b})
        must_reject(
            "N59: Erasing leaked blob after Shape 1 full rollback still refuses dependent Enqueue on rolled-back Change",
            lambda: verify_history_2050(g0_dig, to_raw_ff(n59_red_fs), n59_surv, None, wdir),
            "Enqueue depends_on_change is neither queued nor landed on branch",
        )

        # N60: Fixing a Change that was last queued with depends_on_change != null blocks solo WriterAutonomous auto_enqueue
        #      (matching CoLandGroupSpec protection), while explicit caller solo Enqueue clears the block!
        r_dep_par_c = cbor_encode([
            1, "payroll", "chg_dep_par", r_mid_b_id, [],
            [0, CborMap([("README.md", [0, [pay_readme1_bid, pay_readme1_bid, False, False, len(pay_readme1_raw), None, None]])])],
            pay_t_proj_id, intent_pay_id, True, 1, None,
            ["usr_bob", 0, "usr_bob", None, None, "thr_deppar", None, None], 12_142,
        ])
        r_dep_par_id = domain_digest(b"wvn-rev-v1\x00", r_dep_par_c, 1)
        tp_deppar_b, _, tp_deppar_m = build_pack("payroll", 1, next_pack_ulid(2), [(r_dep_par_id, 6, r_dep_par_c)])
        pub_deppar = ["chg_dep_par", r_dep_par_id, pay_t_proj_id, intent_pay_id, [], [r_dep_par_id], 1, [tp_deppar_m], "usr_bob", "usr_bob", "idem_pub_deppar", None, None]
        pub_deppar[11] = req_hash_entry("payroll", 10, pub_deppar)
        pub_deppar[12] = sign_direct_cauth(bob_mldsa, "payroll", 10, "usr_bob", "idem_pub_deppar", pub_deppar[11])
        enq_deppar = [[0, [1, "main", "chg_dep_par", r_dep_par_id, None, None]], "usr_bob", "usr_bob", "idem_enq_deppar", None, None]
        enq_deppar[4] = req_hash_entry("payroll", 16, enq_deppar)
        enq_deppar[5] = sign_direct_cauth(bob_mldsa, "payroll", 16, "usr_bob", "idem_enq_deppar", enq_deppar[4])
        enq_dep_child = [[0, [2, "main", "chg_pay_2", r_c2_b_land_id, "chg_dep_par", None]], "usr_bob", "usr_bob", "idem_enq_depchild", None, None]
        enq_dep_child[4] = req_hash_entry("payroll", 16, enq_dep_child)
        enq_dep_child[5] = sign_direct_cauth(bob_mldsa, "payroll", 16, "usr_bob", "idem_enq_depchild", enq_dep_child[4])
        auto_enq_dep_drop = [[0, [3, "main", "chg_pay_2", r_c2_fix_id, None, None]], "node_standby", "node_standby", "idem_dep_drop_ae", None, None]
        auto_enq_dep_drop[4] = req_hash_entry("payroll", 16, auto_enq_dep_drop)
        auto_enq_dep_drop[5] = [2, []]
        caller_enq_dep_solo = [[0, [3, "main", "chg_pay_2", r_c2_fix_id, None, None]], "usr_bob", "usr_bob", "idem_dep_solo_clr", None, None]
        caller_enq_dep_solo[4] = req_hash_entry("payroll", 16, caller_enq_dep_solo)
        caller_enq_dep_solo[5] = sign_direct_cauth(bob_mldsa, "payroll", 16, "usr_bob", "idem_dep_solo_clr", caller_enq_dep_solo[4])
        n60_f20 = sign_frame(20, p6_f19["fdig"], 2, "node_standby", 12_146, [["payroll", 10, pub_deppar]], node2_mldsa, wdir, repo_seeds)
        n60_f21 = sign_frame(21, n60_f20["fdig"], 2, "node_standby", 12_148, [["payroll", 16, enq_deppar]], node2_mldsa, wdir, repo_seeds)
        n60_f22 = sign_frame(22, n60_f21["fdig"], 2, "node_standby", 12_150, [["payroll", 16, enq_dep_child]], node2_mldsa, wdir, repo_seeds)
        n60_f23 = sign_frame(23, n60_f22["fdig"], 2, "node_standby", 12_156, [["payroll", 10, pub_c2_fix]], node2_mldsa, wdir, repo_seeds)
        n60_f24_bad = sign_frame(24, n60_f23["fdig"], 2, "node_standby", 12_158, [["payroll", 16, auto_enq_dep_drop]], node2_mldsa, wdir, repo_seeds)
        n60_f24_ok = sign_frame(24, n60_f23["fdig"], 2, "node_standby", 12_158, [["payroll", 16, caller_enq_dep_solo]], node2_mldsa, wdir, repo_seeds)
        n60_packs = dict(p6_no_rev_packs, **{tp_deppar_m[0]: tp_deppar_b, tp_p2f_m[0]: tp_p2f_b})
        must_reject(
            "N60: Fixing a Change last queued with depends_on_change blocks solo WriterAutonomous auto_enqueue",
            lambda: verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, n60_f20, n60_f21, n60_f22, n60_f23, n60_f24_bad]), n60_packs, None, wdir),
            "ERR_AUTO_ENQUEUE_BLOCKED",
        )
        verify_history_2050(g0_dig, to_raw_ff(frames + [p6_f16, p6_f17, p6_f18, p6_f19, n60_f20, n60_f21, n60_f22, n60_f23, n60_f24_ok]), n60_packs, None, wdir)

        summary = {
            "fastcdc_16m_avg_kib": round(avg_kib, 2),
            "merge_vec": {
                "base_id": digest_obj(m_base_raw, 1)[1].hex(),
                "left_id": digest_obj(m_left_raw, 1)[1].hex(),
                "right_id": digest_obj(m_right_raw, 1)[1].hex(),
                "out_id": digest_obj(m_out_raw, 1)[1].hex(),
            },
            "patience_swap_vec": {
                "base_id": digest_obj(swap_base_raw, 1)[1].hex(),
                "left_id": digest_obj(swap_left_raw, 1)[1].hex(),
                "edit_a_id": digest_obj(swap_edita_raw, 1)[1].hex(),
                "edit_b_id": digest_obj(swap_editb_raw, 1)[1].hex(),
                "out_b_id": digest_obj(swap_outb_raw, 1)[1].hex(),
            },
            "fastcdc_300k": {
                "whole_id": whole_300k_id[1].hex(),
                "c0_id": c0_id[1].hex(),
                "c1_id": c1_id[1].hex(),
                "manifest_len": len(manifest_cbor),
                "manifest_cbor": manifest_cbor.hex(),
                "manifest_id": manifest_id[1].hex(),
            },
            "packs_and_trees": {
                "dp2_len": len(dp2_bytes),
                "dp2_footer": dp2_footer.hex(),
                "empty_tree_len": len(empty_tree_cbor),
                "empty_tree_cbor": empty_tree_cbor.hex(),
                "empty_tree_id": empty_tree_id[1].hex(),
                "tree1_len": len(tree1_cbor),
                "tree1_cbor": tree1_cbor.hex(),
                "tree1_id": tree1_id[1].hex(),
                "intent1_len": len(intent1_cbor),
                "intent1_cbor": intent1_cbor.hex(),
                "intent1_id": intent1_id[1].hex(),
                "rev1_len": len(rev1_cbor),
                "rev1_cbor": rev1_cbor.hex(),
                "rev1_id": rev1_id[1].hex(),
                "policy_len": len(policy_cbor),
                "policy_cbor": policy_cbor.hex(),
                "policy_id": policy_id[1].hex(),
                "tp1_len": len(tp1_bytes),
                "tp1_footer": tp1_footer.hex(),
                "ct1_len": len(ct1_cbor),
                "ct1_cbor": ct1_cbor.hex(),
                "ct1_id": ct1_id[1].hex(),
                "ct2_len": len(ct2_cbor),
                "ct2_cbor": ct2_cbor.hex(),
                "ct2_id": ct2_id[1].hex(),
            },
            "genesis_frame_0_digest": g0_dig[1].hex(),
            "frame0_len": len(frames[0]["cbor"]),
            "frame0_hdr_cbor": frames[0]["hdr_cbor"].hex(),
            "frame15_len": len(frames[15]["cbor"]),
            "frame15_hdr_cbor": frames[15]["hdr_cbor"].hex(),
            "frames": [
                {"ordinal": i, "size_bytes": len(f["cbor"]), "hdr_len": len(f["hdr_cbor"]), "frame_digest": f["fdig"][1].hex()}
                for i, f in enumerate(frames)
            ],
            "qt_settlement_len": len(qt_settlement_cbor),
            "qt_settlement_cbor": qt_settlement_cbor.hex(),
            "qt_settlement_id": qt_settlement_id[1].hex(),
        }
        if dump_json is not None:
            dump_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print(
            f"PASS: 16 SignedJournalFrames, 5 CLI store/WVNBNDL1 bundle verifications, "
            f"all 16 .widx kinds 1..16 (flags 0x00/0x01/0x03), 13 complex valid histories, "
            f"and {neg_checks_passed[0]} reason-checked adversarial negative controls verified via OpenSSL ({OPENSSL_BIN})"
        )
        return summary


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--dump-json", type=Path, default=None, help="write computed hex vectors and sizes to JSON")
    ap.add_argument("--export-sample", type=Path, default=None, help="export sample raw store + 4 WVNBNDL1 bundles")
    ap.add_argument("--verify-store", type=Path, default=None, help="verify an arbitrary raw PackStore directory")
    ap.add_argument("--verify-bundle", type=Path, default=None, help="verify an arbitrary WVNBNDL1 PortableBundle file")
    ap.add_argument("--trust-genesis", type=str, default=None, help="hex genesis_frame_0_digest trust anchor")
    ap.add_argument("--expect-tip", type=str, default=None, help="optional hex expected tip_frame_digest")
    args = ap.parse_args()

    if args.verify_store is not None:
        if not args.trust_genesis:
            raise SystemExit("--verify-store requires --trust-genesis <hex>")
        res = verify_store_directory_2050(args.verify_store, args.trust_genesis, args.expect_tip)
        print(json.dumps({"ok": True, "journal_len": res["journal_len"], "tip": res["tip_frame_digest"][1].hex()}))
        return
    if args.verify_bundle is not None:
        if not args.trust_genesis:
            raise SystemExit("--verify-bundle requires --trust-genesis <hex>")
        res = verify_bundle_file_2050(args.verify_bundle, args.trust_genesis, args.expect_tip)
        print(json.dumps({"ok": True, "journal_len": res["journal_len"], "tip": res["tip_frame_digest"][1].hex()}))
        return

    generate_and_verify_all(args.dump_json, args.export_sample)


if __name__ == "__main__":
    main()
