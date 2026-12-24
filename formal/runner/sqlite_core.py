"""Single-log SQLite experiments on disposable WAL views.

The immutable frames in these checks are test inputs outside SQLite. Digest
and signature checks are separate in log_interop. Each test uses fresh files.
The slot, tag and replay order are those of PS-WIRE-JF-01 and PS-MUT-00.
"""

from contextlib import closing, contextmanager
import hashlib
from itertools import product
import sqlite3

from .core_vectors import issue, effect
from .sqlite_tools import pair, ensure
from .wire import encode, decode

M = (1 << 63) - 1
LEASE = 10000
CLOCK_LIMIT = M - 100000000
MAX_JUMP = 86400000
HOST_ERROR = 500
REAL_DRAIN = LEASE + HOST_ERROR
LOCAL_DRAIN = REAL_DRAIN + HOST_ERROR + 1


@contextmanager
def tx(db):
    db.execute("BEGIN IMMEDIATE")
    try:
        yield
        db.execute("COMMIT")
    except BaseException:
        if db.in_transaction:
            db.execute("ROLLBACK")
        raise


def scalar(db, sql, *params):
    return db.execute(sql, params).fetchone()[0]


def bad(fn, exception=sqlite3.IntegrityError):
    try:
        fn()
    except exception:
        return
    raise RuntimeError("Unexpected SQL acceptance")


def init(db):
    db.executescript(f"""
      CREATE TABLE cursor(one INTEGER PRIMARY KEY CHECK(one=1), n INTEGER NOT NULL,
          epoch INTEGER NOT NULL, clock INTEGER NOT NULL,
          long_step INTEGER NOT NULL CHECK(long_step IN (0,1)), CHECK(n>=0 AND n<{M - 1}),
          CHECK(epoch>0 AND epoch<{M}), CHECK(clock>=0 AND clock<{CLOCK_LIMIT})) STRICT;
      INSERT INTO cursor VALUES(1,0,1,0,0);
      CREATE TABLE entries(n INTEGER, slot INTEGER CHECK(slot BETWEEN 0 AND 63),
          tag INTEGER CHECK(tag BETWEEN 0 AND 21), value BLOB NOT NULL,
          PRIMARY KEY(n,slot)) STRICT;
    """)


def tip(db):
    return db.execute("SELECT n,epoch,clock FROM cursor").fetchone()


def autonomous(entry):
    """Classify a well-formed slot before consulting the SQL clock."""
    _, tag, b = entry
    if tag in (1, 13, 14):
        return True
    if tag == 9:
        return not b[5]
    if tag == 10 or tag == 16 and b[0][0] in (0, 2):
        return b[-1] == [2, []]
    if tag == 17:
        return b[6] == [2, []]
    if tag == 18:
        return b[0] == 1
    return tag == 21 and b[0] == "sys.packs" and b[7] is None


def project(db, n, epoch, clock, entries, *, live_admin=False, quorum=False):
    """One full-store transaction. Callers verify signatures against the prior cut.

    live_admin means a root command in this frame has a verified live
    GlobalAdmin signer. quorum represents verified votes by distinct live
    principals over this checkpoint's target clock. Neither bit alone is
    enough to authorize an arbitrary frame.
    """
    ensure(1 <= len(entries) <= 64, "frame size")
    _, old, prior = tip(db)
    ensure(
        0 <= n < M - 2 and 0 <= clock < CLOCK_LIMIT and prior <= clock,
        "clock or ordinal outside admission range",
    )
    tags = [e[1] for e in entries]
    voted = any(t == 9 and b[5] for _, t, b in entries)
    ensure(
        voted == quorum and (not voted or tags == [9] and entries[0][0] is None),
        "AdvanceClock must be a verified singleton",
    )
    admin = live_admin and any(2 <= t <= 8 or t == 20 for t in tags)
    # A short interval is admitted regardless of the slot classification.
    auto = clock - prior > 3600000 and all(map(autonomous, entries))
    ensure(len(entries) == 1 or not {0, 1, 20}.intersection(tags), "singleton required")
    ensure((tags == [0]) == (n == 0), "genesis")
    if tags == [1]:
        ensure(
            epoch == old + 1 == entries[0][2][0] and clock - prior >= LEASE, "bad claim"
        )
    else:
        ensure(epoch == old and clock >= prior, "stale writer")
    ensure(
        db.execute(
            """UPDATE cursor
                  SET n=n+1, epoch=:epoch, clock=:now,
                      long_step=(n>0 AND :now-clock>43200000)
                WHERE n=:n AND clock+10000<:limit
                  AND (n=0 OR :advance OR (
                       :now-clock<=86400000 AND NOT :auto
                       AND (:now-clock<=43200000 OR NOT long_step OR :admin)
                  ))""",
            {
                "n": n,
                "epoch": epoch,
                "now": clock,
                "limit": CLOCK_LIMIT,
                "advance": quorum,
                "auto": auto,
                "admin": admin,
            },
        ).rowcount
        == 1,
        "lost append",
    )
    db.executemany(
        "INSERT INTO entries VALUES(?,?,?,?)",
        ((n, i, e[1], encode(e)) for i, e in enumerate(entries)),
    )


def check_atomic_cursor():
    with pair() as (db, reader, root):
        init(db)
        seq = [issue(name=f"seq/{i}", idem=f"i{i}") for i in range(64)]
        with tx(db):
            project(db, 0, 1, 0, [[None, 0, []]])

        def fail(k, entries, exc=RuntimeError):
            before = tip(reader)

            def run():
                with tx(db):
                    project(db, k, 1, 1, entries)

            bad(run, exc)
            ensure(
                tip(reader) == before
                and scalar(db, "SELECT count(*) FROM entries") == 1,
                "torn append",
            )

        fail(2, seq)
        fail(1, [])
        fail(1, seq + [issue()])
        for t in (0, 1, 20):
            fail(1, [*seq[:-1], ["acme", t, []]])
        fail(1, [*seq[:-1], ["acme", 22, []]], sqlite3.IntegrityError)
        reader.execute("BEGIN")
        before = tip(reader)
        with tx(db):
            project(db, 1, 1, 1, seq)
            ensure(tip(reader) == before, "premature cursor")
        ensure(
            tip(reader) == before
            and scalar(reader, "SELECT count(*) FROM entries") == 1,
            "snapshot tore",
        )
        reader.execute("COMMIT")
        ensure(
            tip(reader) == (2, 1, 1)
            and scalar(reader, "SELECT count(*) FROM entries") == 65,
            "lost group",
        )
        with closing(sqlite3.connect(root / "wal.db", isolation_level=None)) as other:
            other.execute("BEGIN IMMEDIATE")
            project(other, 2, 1, 1, [issue()])
        ensure(tip(db) == (2, 1, 1), "partial third frame survived disconnect")
        for delta in (-1, MAX_JUMP + 1):
            bad(lambda: project(db, 2, 1, 1 + delta, [issue()]), RuntimeError)
        db.execute("UPDATE cursor SET n=?,clock=?", (M - 3, CLOCK_LIMIT - 1 - MAX_JUMP))
        with tx(db):
            project(db, M - 3, 1, CLOCK_LIMIT - 1, [issue()])
        for col, val in (
            ("n", M - 1),
            ("n", M),
            ("epoch", M),
            ("clock", CLOCK_LIMIT),
            ("n", -1),
            ("clock", -1),
        ):
            bad(lambda: db.execute(f"UPDATE cursor SET {col}=?", (val,)))
        ensure(tip(db) == (M - 2, 1, CLOCK_LIMIT - 1), "signed upper bound")
    print(
        "PASS SQLite single-log cursor, 64 ordered slots, disconnect, unknown tag and signed headroom"
    )


def check_clock_authority():
    """The second long jump consults the persisted interval even after restart."""
    from .core_vectors import entries as samples

    frames = list(samples())
    root = next(e for e in frames if e[1] == 8)
    vote = next(e for e in frames if e[1] == 9 and e[2][5])
    heartbeat = next(e for e in frames if e[1] == 9 and not e[2][5])
    landing = next(e for e in frames if e[1] == 17)
    seq = issue()

    with pair() as (db, reader, _):
        init(db)

        def append(delta, rows, *, deny=False, **trusted):
            n, ep, t = tip(reader)
            before = list(reader.execute("SELECT * FROM cursor"))

            def step():
                with tx(db):
                    project(db, n, ep, t + delta, rows, **trusted)
                    ensure(tip(reader)[0] == n, "speculative clock escaped")

            if deny:
                bad(step, RuntimeError)
                ensure(
                    before == list(reader.execute("SELECT * FROM cursor")),
                    "partial clock",
                )
            else:
                step()
                ensure(tip(reader) == (n + 1, ep, t + delta), "wrong clock cut")
                ensure(
                    scalar(reader, "SELECT long_step FROM cursor")
                    == (n > 0 and delta > 43200000),
                    "lost clock history",
                )

        append(MAX_JUMP + 1, [frames[0]])
        append(3600001, [heartbeat], deny=True)
        append(3600000, [heartbeat])
        append(3600001, [heartbeat, seq])
        append(43200000, [seq])
        append(MAX_JUMP, [seq])
        with closing(sqlite3.connect(":memory:", isolation_level=None)) as other:
            db.backup(other)
            bad(
                lambda: project(other, 5, 1, tip(other)[2] + 43200001, [seq]),
                RuntimeError,
            )
            ensure(tip(other) == tip(reader), "restart interval lost")
        append(43200001, [seq], deny=True)
        append(43200001, [landing], live_admin=True, deny=True)
        append(43200001, [root], deny=True)
        append(43200001, [root], live_admin=True)
        append(MAX_JUMP + 1, [root], live_admin=True, deny=True)
        append(MAX_JUMP + 1, [root], quorum=True, deny=True)
        append(0, [vote], deny=True)
        append(MAX_JUMP + 1, [vote, seq], quorum=True, deny=True)
        append(MAX_JUMP + 1, [vote], quorum=True)
        append(43200001, [seq], deny=True)
        append(43200000, [seq])
        append(CLOCK_LIMIT - tip(reader)[2] - 10001, [vote], quorum=True)
        append(1, [seq])
        append(0, [seq], deny=True)
        append(0, [vote], quorum=True, deny=True)
    print(
        "PASS SQLite full-store previous jump, live administrator, voted advance and takeover headroom"
    )


def check_read_lease():
    with pair() as (db, reader, _):
        init(db)
        with tx(db):
            project(db, 0, 1, 0, [[None, 0, []]])
        db.executescript("""
            CREATE TABLE observation(node TEXT PRIMARY KEY,epoch INTEGER,n INTEGER,
              started INTEGER,halted INTEGER) STRICT;
            INSERT INTO observation VALUES('A',1,1,0,0);
        """)

        def serve(c, t, exact):
            return bool(
                scalar(
                    c,
                    """SELECT count(*) FROM observation a,cursor c WHERE NOT a.halted
                AND ? >= a.started AND ?-a.started < 10000
                AND (NOT ? OR (a.epoch=c.epoch AND a.n=c.n))""",
                    t,
                    t,
                    exact,
                )
            )

        def claim(epoch, t):
            with tx(db):
                project(db, 1, epoch, t, [[None, 1, [epoch, "B", "failover"]]])

        for epoch, t in ((2, 9999), (3, 10000), (1, 10000)):
            bad(lambda: claim(epoch, t), RuntimeError)
        reader.execute("BEGIN")
        ensure(serve(reader, 0, True), "valid tip")
        claim(2, 10000)
        with tx(db):
            project(db, 2, 2, 10001, [[None, 8, []]])
        # A long-lived WAL reader cannot itself prove the provider tip is still absent.
        ensure(serve(reader, 3, True), "old snapshot unexpectedly invalidated")
        reader.execute("COMMIT")
        for t in (0, 3, 9999, 10000, 10001):
            ensure(
                serve(reader, t, False) == (t < LEASE) and not serve(reader, t, True),
                "lease gap",
            )
        db.execute("UPDATE observation SET halted=1")
        ensure(not serve(reader, 4, False), "halted reader")
        db.execute("UPDATE observation SET halted=0,n=3,epoch=2,started=9")
        ensure(
            [serve(reader, t, True) for t in (8, 9, 10008, 10009, 10010)]
            == [False, True, True, False, False],
            "lease edge",
        )

        def consume(now, floor, inline, present=True):
            held = scalar(reader, "SELECT n FROM observation")
            if floor >= held or inline or not serve(reader, now, False):
                if not present:
                    return None
                held = tip(reader)[0]
            return held if held > floor else None

        db.execute("UPDATE observation SET n=2,epoch=1")
        ensure(
            consume(10, 1, False) == 2 and consume(10, 2, False) == 3,
            "seen ordinal is inclusive",
        )
        ensure(
            consume(10, 3, False) is None and consume(10, 2, False, False) is None,
            "refresh must reach floor",
        )
        ensure(
            consume(10, 1, True) == 3 and consume(10009, 1, False, False) is None,
            "inline cut unavailable",
        )
        db.execute(
            "CREATE TABLE takeover(node TEXT PRIMARY KEY,started INTEGER NOT NULL) STRICT"
        )
        db.execute("INSERT INTO takeover VALUES (\x27B\x27,90)")
        for elapsed in (
            9999,
            10000,
            10499,
            10500,
            10501,
            10502,
            10999,
            11000,
            11001,
            11002,
        ):
            allowed = bool(
                scalar(
                    reader,
                    "SELECT count(*) FROM takeover WHERE ? > started AND ?-started >= ?",
                    elapsed + 90,
                    elapsed + 90,
                    LOCAL_DRAIN,
                )
            )
            ensure(
                allowed == (elapsed >= 11001), "strict local takeover acknowledgement"
            )
            if allowed:
                ensure(
                    elapsed - HOST_ERROR > REAL_DRAIN,
                    "old lease overlaps acknowledgement",
                )
    print(
        "PASS SQLite strict 10 s read fence, inclusive ordinal refresh, stale snapshot and 11001 ms local drain"
    )


def check_disposable_view():
    with pair() as (db, _, root):
        init(db)
        db.execute("CREATE TABLE ephemeral_uploads(id INTEGER PRIMARY KEY) STRICT")
        db.execute("INSERT INTO ephemeral_uploads VALUES(4)")
        log = [
            [[None, 0, []]],
            [issue()],
            [[None, 1, [2, "B", "restart"]]],
            [issue(v=2, idem="second")],
        ]

        def suffix(c):
            for i in range(tip(c)[0], len(log)):
                with tx(c):
                    project(c, i, 1 + int(i >= 2), 10000 * int(i >= 2) + i, log[i])
            c.execute("DELETE FROM ephemeral_uploads")

        def image(c):
            return tip(c), c.execute("SELECT * FROM entries ORDER BY n,slot").fetchall()

        def restore(file, observed, want):
            if hashlib.sha384(file.read_bytes()).digest() != want:
                return None
            with closing(sqlite3.connect(file, isolation_level=None)) as c:
                if image(c) != observed:
                    return None
                suffix(c)
                ensure(
                    not scalar(c, "SELECT count(*) FROM ephemeral_uploads"),
                    "old lease survived claim",
                )
                return image(c)

        files = [root / f"cut-{i}.db" for i in range(2)]
        for i in range(2):
            with tx(db):
                project(db, i, 1, i, log[i])
        observed = image(db)
        for f in files:
            with closing(sqlite3.connect(f, isolation_level=None)) as dst:
                db.backup(dst)
                dst.execute("PRAGMA journal_mode=DELETE")
        suffix(db)
        direct = image(db)

        def digest(f):
            return hashlib.sha384(f.read_bytes()).digest()

        # A transport digest can faithfully describe a semantically wrong snapshot.
        bad_cut = files[1]
        with closing(sqlite3.connect(bad_cut, isolation_level=None)) as c:
            c.execute("DELETE FROM entries WHERE n=1")
        bad_hash = digest(bad_cut)
        ensure(restore(bad_cut, observed, bad_hash) is None, "trusted transport alone")
        ensure(restore(files[0], observed, bad_hash) is None, "stale file digest")
        ensure(
            restore(files[0], observed, digest(files[0])) == direct, "suffix differs"
        )
        with closing(sqlite3.connect(":memory:", isolation_level=None)) as fresh:
            init(fresh)
            fresh.execute("CREATE TABLE ephemeral_uploads(id INTEGER)")
            suffix(fresh)
            ensure(image(fresh) == direct, "cold rebuild differs")
    print(
        "PASS SQLite authenticated checkpoint bytes, invalid prefix, clean suffix and cold rebuild"
    )


def check_sequence_history():
    """The tag 19 projection starts at zero. Actor replay consumes no ordinal."""
    with pair() as (db, reader, root):

        def create(c):
            init(c)
            c.executescript(f"""
                CREATE TABLE high(repo TEXT,name TEXT,n INTEGER CHECK(n>=1 AND n<{M}),
                  PRIMARY KEY(repo,name)) STRICT;
                CREATE TABLE seen(repo TEXT,actor TEXT,idem TEXT,entry BLOB,ord INTEGER,idx INTEGER,
                  PRIMARY KEY(repo,actor,idem), UNIQUE(ord,idx)) STRICT;
                CREATE TABLE effects(repo TEXT,k BLOB,value BLOB,ord INTEGER,idx INTEGER,
                  PRIMARY KEY(ord,idx)) STRICT;
            """)

        create(db)

        def select_entry(e):
            r, t, (code, x) = decode(encode(e))
            ensure(t == 19 and code in (0, 1), "unexpected entry")
            if code == 0:
                name, n, actor, _, idem, _, _ = x
                return actor, idem, ("seq", r, name), n
            key, eff, _, _, actor, _, idem, _, _ = x
            ensure(key[0] == r, "wrong effect scope")
            return actor, idem, ("effect", r, encode(key)), encode(eff)

        def result(c, e):
            actor, idem, key, _ = select_entry(e)
            old = c.execute(
                "SELECT entry,ord,idx FROM seen WHERE repo=? AND actor=? AND idem=?",
                (key[1], actor, idem),
            ).fetchone()
            if old is not None:
                ensure(decode(old[0])[2][1][-2] == e[2][1][-2], "conflicting request")
                return old[1:]

        def fold(c, ordinal, rows):
            with tx(c):
                if ordinal == 0:
                    project(c, 0, 1, 0, rows)
                    return
                chosen = []
                for e in rows:
                    actor, idem, k, n = select_entry(e)
                    ensure(
                        not result(c, e) and all(z[2] != k for z in chosen),
                        "duplicate footprint",
                    )
                    if k[0] == "seq":
                        last = scalar(
                            c,
                            "SELECT COALESCE(max(n),0) FROM high WHERE (repo,name)=(?,?)",
                            *k[1:],
                        )
                        ensure(last < M - 1 and n == last + 1, "not next")
                    chosen.append((actor, idem, k, n))
                project(c, ordinal, 1, ordinal, rows)
                for i, (actor, idem, k, n) in enumerate(chosen):
                    c.execute(
                        "INSERT INTO seen VALUES(?,?,?,?,?,?)",
                        (k[1], actor, idem, encode(rows[i]), ordinal, i),
                    )
                    if k[0] == "seq":
                        c.execute(
                            """INSERT INTO high VALUES(?,?,?) ON CONFLICT(repo,name)
                            DO UPDATE SET n=excluded.n""",
                            (*k[1:], n),
                        )
                    else:
                        c.execute(
                            "INSERT INTO effects VALUES(?,?,?,?,?)",
                            (*k[1:], n, ordinal, i),
                        )

        a = issue()
        b = issue(repo="other")
        x = effect()
        log = [
            [[None, 0, []]],
            [a, b, x],
            [issue(v=2, idem="second")],
            [effect(idem="later")],
            [issue(v=3, idem="third"), issue(repo="other", v=2, idem="b2")],
        ]
        fold(db, 0, log[0])
        for rows, exc in (
            ([a, issue(v=2, idem="b")], RuntimeError),
            ([a, issue(name="other")], sqlite3.IntegrityError),
            ([issue(v=2)], RuntimeError),
            ([a, effect(idem="key")], sqlite3.IntegrityError),
        ):
            bad(lambda: fold(db, 1, rows), exc)
            ensure(
                tip(reader)[0] == 1 and not result(reader, a), "partial frame visible"
            )
        for ord_, rows in enumerate(log[1:], 1):
            fold(db, ord_, rows)
            for i, e in enumerate(rows):
                ensure(result(reader, e) == (ord_, i), "lost idempotency")
            bad(lambda: fold(db, ord_ + 1, rows), RuntimeError)
        ensure(
            result(reader, a) == (1, 0) and result(reader, x) == (1, 2),
            "original retry",
        )
        ensure(
            result(reader, b) == (1, 1) and not result(reader, issue(repo="unrelated")),
            "scoped retry",
        )
        ensure(result(reader, issue(v=999)) == (1, 0), "reply replaced by draft result")
        bad(
            lambda: result(reader, issue(repo="other", digest=[1, b"!" * 32])),
            RuntimeError,
        )

        def image(c):
            return [
                c.execute(
                    f"SELECT * FROM {table} ORDER BY 1,2,3,4"
                    if table != "high"
                    else "SELECT * FROM high ORDER BY 1,2"
                ).fetchall()
                for table in ("high", "effects", "seen")
            ]

        with closing(sqlite3.connect(root / "fresh", isolation_level=None)) as c:
            create(c)
            for i, rows in enumerate(log):
                fold(c, i, rows)
            ensure(
                image(c) == image(reader) and len(image(c)[1]) == 2, "replay mismatch"
            )
        ensure(
            dict(db.execute("SELECT repo,n FROM high")) == {"r": 3, "other": 2},
            "monotone values",
        )
        db.execute("UPDATE high SET n=? WHERE repo='r'", (M - 2,))
        fold(db, 5, [issue(v=M - 1, idem="near")])
        bad(lambda: fold(db, 6, [issue(v=M, idem="last")]), RuntimeError)
        ensure(
            tip(reader)[0] == 6 and not result(reader, issue(v=M, idem="last")),
            "overflow state",
        )
    print(
        "PASS SQLite tag 19 gapless sequences, repository-scoped actor key, immutable effects, cold replay and overflow"
    )


def check_principal_rotation():
    with pair() as (db, reader, _):
        db.executescript("""
            CREATE TABLE principals(id TEXT PRIMARY KEY,admin INTEGER,revoked INTEGER) STRICT;
            CREATE TABLE keys(id BLOB PRIMARY KEY,p TEXT,active INTEGER) STRICT;
            CREATE VIEW live AS SELECT DISTINCT p.id FROM principals p JOIN keys k ON k.p=p.id
                WHERE p.admin AND NOT p.revoked AND k.active;
            INSERT INTO principals VALUES('alice',1,0),('ben',1,0),('other',0,0);
        """)

        def key(n):
            return encode([1, n.to_bytes(32, "big")])

        for n, p in enumerate(("alice", "ben", "other"), 1):
            db.execute("INSERT INTO keys VALUES(?,?,1)", (key(n), p))

        def post(c):
            return [r[0] for r in c.execute("SELECT id FROM live ORDER BY id")]

        def update(p, signer, add=None, retire=None, deny=()):
            with tx(db):
                ensure(
                    scalar(
                        db,
                        """SELECT count(*) FROM keys k JOIN principals p ON p.id=k.p
                    WHERE k.id=? AND k.active AND NOT p.revoked AND (p.admin OR p.id=?)""",
                        key(signer),
                        p,
                    )
                    == 1,
                    "signer",
                )
                if add is not None:
                    db.execute("INSERT INTO keys VALUES(?,?,1)", (key(add), p))
                if retire is not None:
                    ensure(
                        db.execute(
                            "UPDATE keys SET active=0 WHERE p=? AND id=? AND active",
                            (p, key(retire)),
                        ).rowcount
                        == 1,
                        "retire",
                    )
                db.executemany(
                    "UPDATE principals SET revoked=1 WHERE id=?", [(x,) for x in deny]
                )
                ensure(
                    1
                    <= scalar(db, "SELECT count(*) FROM keys WHERE p=? AND active", p)
                    <= 8,
                    "active keys",
                )
                ensure(post(db), "last root")

        update("alice", 1, 4, 1)
        bad(lambda: update("alice", 1, 5), RuntimeError)
        bad(lambda: update("alice", 4, 1), sqlite3.IntegrityError)
        bad(lambda: update("ben", 3, 6), RuntimeError)
        for i in range(5, 12):
            update("alice", 4, i)
        bad(lambda: update("alice", 2, 12), RuntimeError)
        bad(lambda: update("ben", 2, None, 2), RuntimeError)
        bad(lambda: update("ben", 2, deny=("alice", "ben")), RuntimeError)
        ensure(post(reader) == ["alice", "ben"], "partial admin vote")

        def passes(c, votes):
            q = scalar(c, "SELECT min(2,count(*)) FROM live")
            db_keys = {
                row[0]: row[1]
                for row in c.execute(
                    "SELECT k.id,k.p FROM keys k JOIN live l ON k.p=l.id WHERE active"
                )
            }
            return all(key(k) in db_keys for k in votes) and len(
                {db_keys[key(k)] for k in votes}
            ) >= max(q, 1)

        ensure(
            not passes(reader, [4, 5]) and passes(reader, [4, 2]),
            "one admin multiple keys",
        )
        update("ben", 2, deny=("ben",))
        ensure(
            post(reader) == ["alice"]
            and passes(reader, [4])
            and not passes(reader, [2]),
            "quorum after revoke",
        )
    print(
        "PASS SQLite signer continuity, spent key, eight live keys, post-frame administrators and distinct quorum"
    )


def check_ancestor_access():
    """A complete authenticated parent resolver is supplied to this experiment."""
    with pair() as (db, reader, _):
        db.executescript("""
            CREATE TABLE tokens(id INTEGER PRIMARY KEY,parent INTEGER,ok INTEGER,expires INTEGER) STRICT;
            CREATE TABLE repos(id INTEGER,r TEXT,PRIMARY KEY(id,r)) STRICT;
            CREATE TABLE denied(id INTEGER PRIMARY KEY) STRICT;
        """)
        db.executemany(
            "INSERT INTO tokens VALUES(?,?,1,40)",
            ((i, i - 1 if i else None) for i in range(10)),
        )
        db.executemany("INSERT INTO repos VALUES(?,'acme')", [(i,) for i in range(10)])

        def read(c, t=8, r="acme", now=39):
            return bool(
                scalar(
                    c,
                    """WITH RECURSIVE chain(id,parent,ok,d) AS (
                 SELECT id,parent,ok AND expires>?3,0 FROM tokens WHERE id=?1
                 UNION ALL
                 SELECT t.id,t.parent,t.ok AND t.expires>?3,c.d+1
                 FROM tokens t JOIN chain c ON t.id=c.parent WHERE c.d<8)
               SELECT COALESCE(max(parent IS NULL),0)
                 AND count(*)=count(DISTINCT id)
                 AND min(ok AND id NOT IN denied AND id IN (SELECT id FROM repos WHERE r=?2))
                 FROM chain""",
                    t,
                    r,
                    now,
                )
            )

        ensure(
            read(reader)
            and not read(reader, 9)
            and not read(reader, 8, "other")
            and not read(reader, now=40),
            "authority boundary",
        )
        for sql in (
            "UPDATE tokens SET parent=3 WHERE id=0",
            "DELETE FROM tokens WHERE id=4",
            "UPDATE tokens SET ok=0 WHERE id=7",
            "DELETE FROM repos WHERE id=3",
        ):
            db.execute("SAVEPOINT branch")
            db.execute(sql)
            ensure(not read(db), "broken ancestry")
            db.execute("ROLLBACK TO branch")
            db.execute("RELEASE branch")
        reader.execute("BEGIN")
        ensure(read(reader), "before revoke")
        with tx(db):
            db.execute("INSERT INTO denied VALUES(0)")
            ensure(not read(db) and read(reader), "transaction snapshot")
        ensure(read(reader), "old grant view changed")
        reader.execute("COMMIT")
        ensure(not read(reader), "ancestor denial did not cascade")
    print(
        "PASS SQLite eight parent links, cycle, missing or revoked ancestor, repo scope and fresh authorization cut"
    )


def check_incarnation_custody():
    with pair() as (db, reader, _):
        db.executescript("""
          CREATE TABLE pending(k TEXT PRIMARY KEY,session INTEGER,born INTEGER,expiry INTEGER,writer_epoch INTEGER) STRICT;
          CREATE TABLE catalog(k TEXT PRIMARY KEY) STRICT;
          CREATE TABLE provider(k TEXT PRIMARY KEY,created INTEGER) STRICT;
          CREATE TABLE intents(k TEXT,attempt INTEGER,done INTEGER,PRIMARY KEY(k,attempt)) STRICT;
          CREATE TABLE heads(c TEXT PRIMARY KEY,rev INTEGER) STRICT;
          INSERT INTO heads VALUES('a',1);
        """)

        def reserve(keys, owner, t, expiry):
            with tx(db):
                for k in keys:
                    ensure(
                        t < expiry <= t + 1800000
                        and not scalar(
                            db,
                            """SELECT EXISTS(
                         SELECT k FROM catalog WHERE k=?1 UNION ALL SELECT k FROM intents WHERE k=?1
                         UNION ALL SELECT k FROM provider WHERE k=?1)""",
                            k,
                        ),
                        "dead key",
                    )
                    db.execute(
                        "INSERT INTO pending VALUES(?,?,?,?,1)", (k, owner, t, expiry)
                    )

        def put(k, owner, t):
            ensure(
                db.execute(
                    """INSERT INTO provider SELECT k,?3 FROM pending WHERE k=?1 AND
              session=?2 AND born<=?3 AND ?3<expiry""",
                    (k, owner, t),
                ).rowcount,
                "put without custody",
            )

        def publish(keys, t, old=1, epoch=1):
            with tx(db):
                for k in keys:
                    ensure(
                        db.execute(
                            """INSERT INTO catalog SELECT k FROM pending JOIN provider USING(k)
                        WHERE k=? AND session=1 AND ? BETWEEN created AND expiry-1 AND writer_epoch=?
                        AND k NOT IN (SELECT k FROM intents)""",
                            (k, t, epoch),
                        ).rowcount,
                        "lost key",
                    )
                    db.execute("DELETE FROM pending WHERE k=?", (k,))
                ensure(
                    db.execute("UPDATE heads SET rev=2 WHERE rev=?", (old,)).rowcount,
                    "heads changed",
                )

        def intent(k, t):
            with tx(db):
                db.execute("DELETE FROM pending WHERE expiry<=?", (t,))
                return db.execute(
                    """INSERT INTO intents SELECT k,1,NULL FROM provider
                     WHERE k=? AND ?-created>86400000 AND k NOT IN catalog
                     AND k NOT IN (SELECT k FROM pending)""",
                    (k, t),
                ).rowcount

        keys = ("data", "tree", "intent")
        bad(lambda: reserve(keys, 1, 1, 1800002), RuntimeError)
        reserve(keys, 1, 1, 1800001)
        for k in keys:
            bad(lambda: put(k, 2, 2), RuntimeError)
            put(k, 1, 2)
        for commit in (
            lambda: publish(keys, 3, 7),
            lambda: publish(keys, 1800001),
            lambda: publish(keys, 3, epoch=2),
        ):
            bad(commit, RuntimeError)
            ensure(scalar(reader, "SELECT count(*) FROM catalog") == 0, "partly active")
        publish(keys, 1800000)
        ensure(
            scalar(reader, "SELECT count(*) FROM catalog") == 3
            and scalar(reader, "SELECT rev FROM heads") == 2,
            "mixed heads and Packs",
        )
        reserve(["tree2"], 1, 4, 50)
        put("tree2", 1, 5)
        ensure(
            not intent("tree", 86400006) and not intent("tree2", 86400005),
            "unsafe retirement",
        )
        ensure(
            intent("tree2", 86400006) == 1
            and scalar(reader, "SELECT done FROM intents") is None,
            "missing intent",
        )
        for _ in range(2):
            db.execute("DELETE FROM provider WHERE k='tree2'")
            bad(lambda: reserve(["tree2"], 2, 90000000, 90000001), RuntimeError)
        ensure(
            db.execute("UPDATE intents SET done=1 WHERE attempt=2").rowcount == 0,
            "wrong attempt",
        )
        db.execute("UPDATE intents SET done=1 WHERE attempt=1")
        bad(lambda: reserve(["tree2"], 3, 90000000, 90000001), RuntimeError)
    print(
        "PASS SQLite Tree, Data and IntentRecord custody, failed heads, 24 h strict age and delete retry"
    )


def check_redaction_survival():
    """Mandatory survival is stronger than a join on the member digest alone."""
    with pair() as (db, reader, root):
        db.executescript(f"""
          CREATE TABLE members(k INTEGER,member INTEGER,kind INTEGER,PRIMARY KEY(k,member)) STRICT;
          INSERT INTO members VALUES (1,10,6),(1,20,1),(2,30,3),(2,40,4),(3,30,3);
          CREATE TABLE repo(epoch INTEGER CHECK(epoch>=0 AND epoch<{M})) STRICT;
          INSERT INTO repo VALUES(1);
          CREATE TABLE tomb(member INTEGER PRIMARY KEY) STRICT;
          CREATE TABLE purge(k INTEGER PRIMARY KEY) STRICT;
          CREATE TABLE stored(k INTEGER PRIMARY KEY) STRICT;
          INSERT INTO stored VALUES(1),(2),(3),(4);
          CREATE TABLE checkpoints(n INTEGER PRIMARY KEY) STRICT;
          INSERT INTO checkpoints VALUES(10),(20);
        """)

        def redact(c, keys, copy):
            with tx(c):
                c.execute("INSERT INTO tomb VALUES(30)")
                c.executemany("INSERT INTO purge VALUES(?)", [(k,) for k in keys])
                c.execute(
                    "CREATE TEMP TABLE pre AS SELECT DISTINCT member,kind FROM members WHERE member NOT IN tomb"
                )
                c.execute("DELETE FROM members WHERE k IN purge")
                c.executemany("INSERT INTO members VALUES(?,?,?)", copy)
                ensure(
                    not scalar(
                        c, "SELECT EXISTS(SELECT * FROM members WHERE member IN tomb)"
                    ),
                    "copy survives",
                )
                ensure(
                    not scalar(
                        c,
                        """SELECT EXISTS(SELECT member,kind FROM pre
                                       EXCEPT SELECT member,kind FROM members)""",
                    ),
                    "wrong role",
                )
                c.execute("UPDATE repo SET epoch=epoch+1")
                c.execute("DELETE FROM checkpoints")
                c.execute("DROP TABLE pre")

        for retired, copy in (
            ([2], [(4, 40, 4)]),
            ([2, 3], [(4, 40, 3)]),
            ([2, 3], [(4, 30, 3), (4, 40, 4)]),
        ):
            bad(lambda: redact(db, retired, copy), RuntimeError)
            ensure(
                scalar(reader, "SELECT epoch FROM repo") == 1
                and not scalar(reader, "SELECT count(*) FROM tomb"),
                "partial redaction",
            )
        db.execute("UPDATE repo SET epoch=?", (M - 1,))
        bad(lambda: redact(db, [2, 3], [(4, 40, 4)]))
        db.execute("UPDATE repo SET epoch=1")
        redact(db, [2, 3], [(4, 40, 4)])
        ensure(
            scalar(reader, "SELECT epoch FROM repo") == 2
            and scalar(reader, "SELECT count(*) FROM checkpoints") == 0,
            "stale checkpoint",
        )
        # These rows simulate an external inventory observed on a later pass.
        db.execute("DELETE FROM stored WHERE k=2")
        with closing(sqlite3.connect(root / "wal.db", isolation_level=None)) as c:

            def left():
                return list(c.execute("SELECT k FROM stored JOIN purge USING(k)"))

            ensure(left() == [(3,)], "lost pending removal")
            c.execute("DELETE FROM stored WHERE k IN purge")
            ensure(
                not left()
                and list(c.execute("SELECT k FROM stored ORDER BY k")) == [(1,), (4,)],
                "lost replacement",
            )
    print(
        "PASS SQLite redaction copies, role-sensitive survival, epoch overflow, persistent purge and reopen"
    )


def check_sibling_settlements():
    """Projection of the active plus own evidence rule at journal/6."""
    with pair() as (db, reader, _):
        db.executescript("""
          CREATE TABLE evidence(owner INTEGER,id INTEGER,k INTEGER,PRIMARY KEY(owner,id,k)) STRICT;
          CREATE TABLE needs(slot INTEGER,id INTEGER,k INTEGER,PRIMARY KEY(slot,id,k)) STRICT;
          CREATE TABLE seen(slot INTEGER PRIMARY KEY) STRICT;
        """)
        # Three scopes and two Receipts have distinct roots. Scope 11 is supplied by the fixture.
        rows = [
            (0, 20, 8),
            (0, 21, 9),
            (0, 9, 10),
            (1, 22, 8),
            (1, 23, 9),
            (1, 10, 10),
            (2, 24, 8),
            (2, 11, 10),
        ]
        db.executemany("INSERT INTO needs VALUES(?,?,?)", rows)
        db.execute("INSERT INTO evidence SELECT DISTINCT 0,id,k FROM needs")

        def missing(c):
            return list(
                c.execute("""SELECT DISTINCT slot FROM needs n WHERE NOT EXISTS(
                SELECT 1 FROM evidence e WHERE e.id=n.id AND e.k=n.k AND e.owner IN (-1,n.slot))
                ORDER BY slot""")
            )

        def settle():
            with tx(db):
                ensure(not missing(db), "sibling dependency")
                db.execute("INSERT INTO seen SELECT DISTINCT slot FROM needs")

        ensure(missing(reader) == [(1,), (2,)], "frame 6")
        bad(settle, RuntimeError)
        ensure(not scalar(reader, "SELECT count(*) FROM seen"), "partial settlement")
        db.execute("DELETE FROM evidence")
        db.execute("INSERT INTO evidence SELECT * FROM needs")
        db.execute("UPDATE evidence SET k=9 WHERE owner=2 AND k=8")
        ensure(missing(reader) == [(2,)], "wrong indexed role")
        db.execute("UPDATE evidence SET k=8 WHERE owner=2 AND k=9")
        db.execute("DELETE FROM evidence WHERE k=10 AND id=9")
        db.execute("INSERT INTO evidence VALUES(-1,9,10)")
        settle()
        ensure(
            scalar(reader, "SELECT count(*) FROM seen") == 3, "missing valid sibling"
        )
    print(
        "PASS SQLite isolated settlement roots, roles 8 to 10, prior scope and two inadmissible siblings"
    )


def check_parallel_landing():
    with pair() as (db, reader, _):
        db.executescript("""
          CREATE TABLE tips(r INTEGER,b TEXT,rev INTEGER,PRIMARY KEY(r,b)) STRICT;
          INSERT INTO tips VALUES(0,'main',1);
          CREATE TABLE landed(g INTEGER,r INTEGER,b TEXT,slot INTEGER,rev INTEGER,
               PRIMARY KEY(g,r,b,slot)) STRICT;
        """)

        def land(g, windows):
            with tx(db):
                ensure(1 <= len(windows) <= 16, "windows")
                ensure(
                    len({w[:2] for w in windows}) == len(windows), "duplicate branch"
                )
                for r, b, old, path in windows:
                    prev = db.execute(
                        "SELECT rev FROM tips WHERE (r,b)=(?,?)", (r, b)
                    ).fetchone()
                    ensure(
                        (prev[0] if prev else None) == old and 1 <= len(path) <= 64,
                        "branch CAS",
                    )
                    for i, (base, rev, last) in enumerate(path):
                        ensure(
                            base == old and last == (i == len(path) - 1), "broken chain"
                        )
                        db.execute(
                            "INSERT INTO landed VALUES(?,?,?,?,?)", (g, r, b, i, rev)
                        )
                        old = rev
                    db.execute("INSERT OR REPLACE INTO tips VALUES(?,?,?)", (r, b, old))
                    ensure(
                        not scalar(reader, "SELECT count(*) FROM landed WHERE g=?", g),
                        "torn window",
                    )

        windows = [(0, "main", 1, [(1, 2, False), (2, 3, True)])] + [
            (r, "main", None, [(None, 1, True)]) for r in range(1, 16)
        ]
        for last in (
            (15, "main", 3, [(3, 4, True)]),
            (15, "main", None, [(None, 4, False)]),
            (15, "main", None, [(None, 4, False), (3, 5, True)]),
            windows[0],
        ):
            bad(lambda: land(1, [*windows[:-1], last]), RuntimeError)
            ensure(
                list(reader.execute("SELECT * FROM tips")) == [(0, "main", 1)],
                "first target escaped",
            )
        bad(
            lambda: land(1, [*windows, (16, "main", None, [(None, 1, True)])]),
            RuntimeError,
        )
        reader.execute("BEGIN")
        ensure(scalar(reader, "SELECT count(*) FROM tips") == 1, "initial")
        land(1, windows)
        ensure(
            scalar(reader, "SELECT count(*) FROM tips") == 1, "stale snapshot changed"
        )
        reader.execute("COMMIT")
        ensure(
            scalar(reader, "SELECT count(*) FROM tips") == 16
            and scalar(reader, "SELECT count(*) FROM landed") == 17,
            "missing targets",
        )
        bad(lambda: land(2, windows), RuntimeError)
        path = [(i, i + 1, i == 66) for i in range(3, 67)]
        land(2, [(0, "main", 3, path)])
        ensure(
            scalar(reader, "SELECT rev FROM tips WHERE r=0") == 67, "missing batch tip"
        )
    print(
        "PASS SQLite 16 branch targets, 64 landed items, empty branch, stale expectation and atomic rollback"
    )


def check_queue_period():
    with pair() as (db, reader, _):
        db.executescript("""
          CREATE TABLE queued(r INTEGER,b INTEGER,c INTEGER,admission INTEGER PRIMARY KEY,
            rev INTEGER,candidate INTEGER,check_id INTEGER,spec INTEGER,scope INTEGER,base INTEGER) STRICT;
          INSERT INTO queued VALUES(1,2,3,4,5,6,7,8,9,NULL);
          CREATE TABLE failures(slot INTEGER PRIMARY KEY,admission INTEGER,check_id INTEGER,spec INTEGER,
            scope INTEGER,base INTEGER,attempt INTEGER,UNIQUE(admission,check_id,attempt)) STRICT;
          CREATE VIEW matches AS SELECT f.slot FROM queued q JOIN failures f ON
            (q.admission,q.check_id,q.spec,q.scope,q.base)
            IS (f.admission,f.check_id,f.spec,f.scope,f.base);
        """)
        original = (1, 2, 3, 4, 5, 6, 7, 8, 9, None)

        def record(slot, report, attempt, veto=False):
            # The live CheckSatisfied result and the signed outcome are premises.
            if veto:
                return False
            args = (*report[:5], *report[6:])
            return (
                db.execute(
                    """INSERT INTO failures
               SELECT ?,admission,check_id,spec,scope,base,? FROM queued WHERE
               (r,b,c,admission,rev,check_id,spec,scope,base) IS (?,?,?,?,?,?,?,?,?)
               ON CONFLICT DO NOTHING""",
                    (slot, attempt, *args),
                ).rowcount
                == 1
            )

        for i in range(len(original)):
            if i != 5:
                changed = (*original[:i], 42, *original[i + 1 :])
                ensure(not record(1, changed, 1), "wrong signed target")
        ensure(not record(1, original, 1, True) and record(1, original, 1), "live veto")
        db.execute("UPDATE queued SET candidate=99")
        ensure(
            not record(1, original, 2) and not record(2, original, 1),
            "duplicate attempt",
        )
        ensure(
            record(2, original, 2)
            and scalar(reader, "SELECT count(*) FROM matches") == 2,
            "sibling reset",
        )
        db.execute("UPDATE queued SET base=1")
        ensure(
            not record(3, original, 3)
            and not scalar(reader, "SELECT count(*) FROM matches"),
            "nullable base",
        )
        db.execute("UPDATE queued SET base=NULL,admission=41")
        ensure(
            not record(3, original, 3)
            and not scalar(reader, "SELECT count(*) FROM matches"),
            "late report",
        )
    print(
        "PASS SQLite eleven-field queue target, five-field periods, candidate advance and stale readmission"
    )


def check_taint_cut():
    with pair() as (db, reader, _):
        db.executescript(f"""
          CREATE TABLE epochs(repo INTEGER,scope INTEGER,
                    CHECK(repo>=0 AND repo<{M}),CHECK(scope>=0 AND scope<{M})) STRICT;
          INSERT INTO epochs VALUES(0,0);
          CREATE TABLE valid(id INTEGER PRIMARY KEY,gen INTEGER,settle INTEGER,scope INTEGER,
                    settled_ms INTEGER,age INTEGER,eligible INTEGER) STRICT;
          CREATE TABLE tomb(member INTEGER PRIMARY KEY) STRICT;
          CREATE TABLE members(id INTEGER,kind INTEGER,PRIMARY KEY(id,kind)) STRICT;
          INSERT INTO members VALUES(1,9),(2,8),(3,10),(4,9),(5,8);
          INSERT INTO valid VALUES(1,0,2,3,10,30,1),(4,0,5,3,10,40,0);
        """)

        def ok(c, t):
            return bool(
                scalar(
                    c,
                    f"""SELECT EXISTS(
              SELECT 1 FROM valid v,epochs e
                JOIN members r ON r.id=v.id AND r.kind=9
                JOIN members s ON s.id=v.settle AND s.kind=8
                JOIN members m ON m.id=v.scope AND m.kind=10
               WHERE CASE WHEN e.scope<{M}-e.repo THEN v.gen=e.repo+e.scope ELSE 0 END
                 AND v.eligible AND v.settled_ms<=?1 AND ?1-v.settled_ms<=v.age AND NOT EXISTS(
                    SELECT 1 FROM tomb t WHERE t.member IN (r.id,s.id,m.id)))""",
                    t,
                )
            )

        ensure(
            [ok(reader, t) for t in (9, 10, 39, 40, 41)]
            == [False, True, True, True, False],
            "mixed receipt facts",
        )
        for mid in (1, 2, 3):
            db.execute("INSERT INTO tomb VALUES(?)", (mid,))
            ensure(not ok(reader, 39), "redacted evidence")
            db.execute("DELETE FROM tomb")
        for a, b in product((0, 1, M - 1), repeat=2):
            db.execute("UPDATE epochs SET repo=?,scope=?", (a, b))
            db.execute("UPDATE valid SET gen=?", (min(a + b, M - 1),))
            ensure(ok(reader, 39) == (a + b < M), "taint overflow")
        db.execute("UPDATE epochs SET repo=1,scope=0")
        db.execute("UPDATE valid SET gen=0")
        ensure(not ok(reader, 39), "old evidence survived epoch")
    print(
        "PASS SQLite one evidence row, tombstones, freshness and subtraction-first taint arithmetic"
    )


def check_release_verdict():
    with pair() as (db, reader, root):

        def setup(c):
            c.executescript("""
              CREATE TABLE releases(id TEXT PRIMARY KEY,state INTEGER CHECK(state BETWEEN 0 AND 2)) STRICT;
              CREATE TABLE required(id TEXT,pos INTEGER,k TEXT,PRIMARY KEY(id,pos)) STRICT;
              CREATE TABLE resolved(id TEXT,k TEXT,passed INTEGER,receipt BLOB PRIMARY KEY) STRICT;
              CREATE TABLE verdicts(id TEXT PRIMARY KEY,entry BLOB) STRICT;
              INSERT INTO releases VALUES('a',0),('b',0),('c',0);
              INSERT INTO required VALUES('a',0,'i'),('a',1,'j'),('b',0,'i');
              INSERT INTO resolved VALUES('a','i',1,x'01'),('a','j',1,x'02'),('b','i',1,x'03'),('b','i',0,x'04');
            """)

        def project_verdict(c, raw):
            with tx(c):
                r, tag, (op, (rid, state, ids)) = decode(raw)
                ensure(
                    (r, tag, op) == ("acme", 18, 1)
                    and state in (1, 2)
                    and (0 if state == 1 else 1) <= len(ids) <= 128,
                    "wrong event",
                )
                ensure(
                    c.execute(
                        "UPDATE releases SET state=? WHERE id=? AND state=0",
                        (state, rid),
                    ).rowcount,
                    "late verdict",
                )
                c.execute("INSERT INTO verdicts VALUES(?,?)", (rid, raw))

        # Small symbols name typed ReleaseIds, checks and evidence digests.
        def issue_verdict(rid, state, ids):
            ids = [bytes([i]) for i in ids]
            required = [
                k
                for (k,) in db.execute(
                    "SELECT k FROM required WHERE id=? ORDER BY pos", (rid,)
                )
            ]
            facts = {
                e: k
                for k, e in db.execute(
                    "SELECT k,receipt FROM resolved WHERE id=? AND passed=?",
                    (rid, int(state == 1)),
                )
            }
            if state == 1:
                ensure(
                    [facts.get(e) for e in ids] == required, "misaligned check evidence"
                )
            else:
                ensure(
                    ids and all(facts.get(e) in required for e in ids),
                    "unbound failure",
                )
            event = encode(["acme", 18, [1, [rid, state, ids]]])
            project_verdict(db, event)
            return event

        setup(db)
        for args in (
            ("a", 1, [1, 1]),
            ("a", 1, [2, 3]),
            ("a", 2, [4]),
            ("b", 1, [1]),
            ("a", 1, [2, 1]),
            ("a", 1, []),
            ("a", 1, [1, 2, 1]),
            ("b", 2, []),
            ("c", 2, []),
            ("b", 2, [4, 1]),
            ("c", 1, [3]),
        ):
            bad(lambda: issue_verdict(*args), RuntimeError)
        ensure(
            scalar(reader, "SELECT sum(state) FROM releases") == 0,
            "published result inferred",
        )
        history = [
            issue_verdict("a", 1, [1, 2]),
            issue_verdict("b", 2, [4]),
            issue_verdict("c", 1, []),
        ]
        bad(lambda: issue_verdict("b", 1, [3]), RuntimeError)
        with closing(sqlite3.connect(root / "fresh", isolation_level=None)) as fresh:
            setup(fresh)
            fresh.execute("DELETE FROM resolved")
            for raw in history:
                project_verdict(fresh, raw)

            def states(c):
                return list(c.execute("SELECT * FROM releases ORDER BY id"))

            ensure(
                states(fresh) == states(reader) == [("a", 1), ("b", 2), ("c", 1)],
                "lost verdict",
            )
    print(
        "PASS SQLite ordered release evidence, empty-check promotion, explicit failure and parser-free replay"
    )


def install_job_tables(db):
    db.executescript("""
      CREATE TABLE idempotency(scope TEXT NOT NULL,actor TEXT NOT NULL,idem TEXT NOT NULL,
        binding BLOB NOT NULL,ordinal INTEGER,slot INTEGER,
        PRIMARY KEY(scope,actor,idem), FOREIGN KEY(ordinal,slot) REFERENCES entries(n,slot)) STRICT;
      CREATE TABLE settlements(repo TEXT,id BLOB,kind INTEGER NOT NULL CHECK(kind BETWEEN 0 AND 3),k TEXT NOT NULL,a INTEGER NOT NULL,
        terminal INTEGER NOT NULL CHECK(terminal BETWEEN 0 AND 3),origin BLOB NOT NULL,n INTEGER NOT NULL,
        PRIMARY KEY(repo,id),UNIQUE(repo,kind,k,a)) STRICT;
      CREATE TABLE jobs(repo TEXT,kind INTEGER NOT NULL CHECK(kind BETWEEN 0 AND 3),k TEXT NOT NULL,a INTEGER NOT NULL,origin BLOB NOT NULL,n INTEGER NOT NULL,effect BLOB,
        PRIMARY KEY(repo,kind,k,a), CHECK((kind=3)=(effect IS NOT NULL))) STRICT;
      CREATE TRIGGER prior_effect BEFORE INSERT ON jobs WHEN NEW.kind=3
        AND EXISTS (SELECT 1 FROM jobs AS j WHERE j.repo=NEW.repo AND j.effect=NEW.effect
          AND (j.n>=NEW.n OR NOT EXISTS (
             SELECT 1 FROM settlements AS s WHERE s.repo=j.repo AND s.origin=j.origin
             AND s.terminal=3 AND j.n<s.n AND s.n<NEW.n)))
        BEGIN SELECT RAISE(ABORT,'effect not durably tombstoned'); END;
      CREATE TRIGGER prior_origin BEFORE INSERT ON settlements
        WHEN (NEW.kind>0 OR EXISTS (SELECT 1 FROM jobs AS j
              WHERE (j.repo,j.kind,j.k,j.a)=(NEW.repo,NEW.kind,NEW.k,NEW.a)))
          AND NOT EXISTS (SELECT 1 FROM jobs AS j
              WHERE (j.repo,j.kind,j.k,j.a)=(NEW.repo,NEW.kind,NEW.k,NEW.a)
                AND j.origin=NEW.origin AND j.n<NEW.n)
        BEGIN SELECT RAISE(ABORT,'missing earlier matching dispatch'); END;
      CREATE TRIGGER no_late_dispatch BEFORE INSERT ON jobs
        WHEN EXISTS (SELECT 1 FROM settlements AS s
              WHERE (s.repo,s.kind,s.k,s.a)=(NEW.repo,NEW.kind,NEW.k,NEW.a))
        BEGIN SELECT RAISE(ABORT,'dispatch after settlement'); END;
    """)


def remember_request(c, writer, n, index_entry, entry):
    """Project already authenticated entries under their actual replay identity."""
    repo, tag, b = entry

    def remember(actor, idem, binding):
        c.execute(
            "INSERT INTO idempotency VALUES (?,?,?,?,?,?)",
            (repo or "", actor, idem, binding, n, index_entry),
        )

    if 2 <= tag <= 9 or tag == 20:
        for command, _, _ in b if tag <= 8 else b[-1]:
            actor, idem = decode(command)[2:4]
            remember(actor, idem, command)
    if tag == 21:
        actor = writer if b[7] is None else decode(b[7][0][-1][0])[5]
        remember(actor, b[6], encode([1, repo, *b[:7]]))
    if tag in (10, 11, 15, 16, 17, 19) or tag == 18 and b[0] == 0:
        actor, _, idem, req, _ = (b[1] if tag in (18, 19) else b)[-5:]
        remember(actor, idem, encode(req))
    if tag == 12:
        remember(decode(b[0][0])[7], b[1], encode(b[2]))


def check_effect_custody():
    """Only an earlier committed NeverStarted for *every* attempt permits a retry."""
    from .core_vectors import D

    for outcome in range(4):
        with pair() as (db, reader, _):
            init(db)
            install_job_tables(db)
            op = encode(D)

            def dispatch(attempt, repo="r", effect=op, changed=False):
                origin = [
                    repo,
                    3,
                    "deploy:apply",
                    attempt,
                    "worker",
                    D,
                    D,
                    1 + int(changed),
                ]
                return repo, 13, [origin, effect]

            def settle(row, terminal, key):
                return row[0], 14, [row[2][0], terminal, key]

            def post(*rows):
                with tx(db):
                    n, epoch, clock = tip(db)
                    project(db, n, epoch, clock, [list(row) for row in rows])
                    for r, kind, body in rows:
                        if kind == 13:
                            job, eff = body
                            db.execute(
                                "INSERT INTO jobs VALUES(?,?,?,?,?,?,?)",
                                (r, *job[1:4], encode(job), n, eff),
                            )
                        elif kind == 14:
                            job, status, key = body
                            db.execute(
                                "INSERT INTO settlements VALUES(?,?,?,?,?,?,?,?)",
                                (r, key, *job[1:4], status, encode(job), n),
                            )
                    ensure(tip(reader)[0] == n, "dirty effect read")

            def denied(*rows):
                def state():
                    return [
                        list(reader.execute(f"SELECT * FROM {t} ORDER BY rowid"))
                        for t in ("cursor", "entries", "jobs", "settlements")
                    ]

                before = state()
                bad(lambda: post(*rows))
                ensure(state() == before, "effect check failed to roll back a sibling")

            post([None, 0, []])
            first, second = dispatch(91), dispatch(92)
            closed = settle(first, outcome, b"end")
            denied(closed)
            for a, b in ((first, second), (first, closed)):
                denied(a, b)
                denied(b, a)
            post(first, dispatch(91, repo="other"), dispatch(92, effect=b"distinct"))
            # The next attempt must have its own primary key as well as a fresh cut.
            second = dispatch(93)
            denied(second)
            denied(settle(dispatch(91, changed=True), 3, b"end"))
            denied(settle(first, 4, b"end"))
            denied(closed, second)
            denied(second, closed)
            post(closed)
            denied(settle(first, 3, b"duplicate"))
            if outcome == 3:
                post(second)
                denied(dispatch(94))
                denied(settle(second, 3, b"end"))
                post(settle(second, 3, b"new"))
                post(dispatch(94))
            else:
                denied(second)
    print(
        "PASS SQLite four terminal kinds, wrong origin, both sibling orders and two durable effect retries"
    )


def check_module_replay():
    """Model the actor-or-writer replay table independently of PS-MUT-00."""
    from .core_vectors import CLAIMS, D, SIG, VK
    from .core_wire import entry

    claims = list(CLAIMS)
    claims[4], claims[11] = [D, VK], (1 << 8) | (1 << 10)
    leaf = [encode(claims), SIG]
    auth = [[leaf], [[[None], []]], SIG]
    event = ["r", 21, ["sys.task", 1, "events/one", encode([D]), [], [], "key", auth]]
    autonomous_event = ["r", 21, ["sys.packs", 1, "batch", b"", [], [], "key", None]]
    actor, sponsor = CLAIMS[5], CLAIMS[7]
    replay = issue(actor=actor)
    replay[2][1][3] = sponsor
    replay[2][1][-1] = [1, auth]
    ensure(
        all(map(entry, (event, autonomous_event, replay))), "malformed replay example"
    )
    with pair() as (db, reader, _):
        init(db)
        install_job_tables(db)
        db.execute("PRAGMA foreign_keys=ON")

        def append(*entries, writer="epoch-owner"):
            with tx(db):
                n, ep, t = tip(db)
                if entries[0][1] == 1:
                    ep += 1
                    t += LEASE
                project(db, n, ep, t, list(entries))
                for i, slot in enumerate(entries):
                    remember_request(db, writer, n, i, slot)

        append([None, 0, []])
        for pair_of_entries in ((event, replay), (replay, event), (event, event)):
            bad(lambda entries=pair_of_entries: append(*entries))
            ensure(
                tip(reader)[0] == 1
                and not scalar(reader, "SELECT count(*) FROM idempotency"),
                "same-frame duplicate escaped",
            )
        append(event)
        bad(lambda: append(replay))
        append(issue(actor=sponsor))
        append(issue(actor=actor, repo="other"))
        append(autonomous_event)
        bad(lambda: append(autonomous_event))
        append([None, 1, [2, "new-owner", "failover"]], writer="new-owner")
        append(autonomous_event, writer="new-owner")
        ensure(
            set(reader.execute("SELECT scope,actor FROM idempotency"))
            == {
                ("r", actor),
                ("r", sponsor),
                ("other", actor),
                ("r", "epoch-owner"),
                ("r", "new-owner"),
            },
            "module replay crossed identities",
        )
    print(
        "PASS SQLite delegated ModuleEvent actor, independent sponsor, scoped replay and epoch owner"
    )


def inventory_order(entries, tombs, retired):
    """Match SQLite rows to (ordinal, slot, item) order in the full signed log.

    A digest sort, a key sort or a sort on ordinal alone can permute
    multiple references from the same frame. Both history columns carry
    their input order through filtering. Only active Pack keys are sorted.
    """
    removals = []
    references = []
    for n, _, tag, raw in sorted(entries):
        if tag not in (20, 21):
            continue
        repo, kind, fields = decode(raw, depth_limit=32)
        ensure(tag == kind, "history slot type")
        if tag == 20:
            removals.extend((repo, encode(d), n) for d in fields[0])
        refs = fields[2] if tag == 20 else fields[5]
        for ref in refs:
            ensure(repo == ref[0], "foreign retirement")
            references.append((ref[1], repo, encode(ref), n))
    ensure(sorted(removals) == sorted(tombs), "redaction history differs")
    ensure(sorted(references) == sorted(retired), "retirement history differs")
    return (
        [[r, decode(d), n] for r, d, n in removals],
        [decode(raw, depth_limit=32) for _, _, raw, _ in references],
    )


def check_inventory_order():
    """Observe ordering apart from Pack eligibility and authentication."""
    with pair() as (db, reader, _):
        init(db)
        db.executescript("""
          CREATE TABLE tomb(repo TEXT, mid BLOB, ord INTEGER, PRIMARY KEY(repo,mid)) STRICT;
          CREATE TABLE retired(k TEXT PRIMARY KEY,repo TEXT,reference_bytes BLOB NOT NULL,n INTEGER) STRICT;
        """)
        ids = [[1, bytes([i]) * 32] for i in reversed(range(256))]
        refs = [["a", k, 2, 1, ids[i]] for i, k in enumerate(("z", "x", "y", "b", "a"))]

        def module(k, rs):
            return ["a", 21, ["sys.packs", 1, k, b"", [], rs, k, None]]

        def capture():
            return [
                list(reader.execute("SELECT * FROM " + q))
                for q in (
                    "entries ORDER BY n DESC, slot DESC",
                    "tomb ORDER BY mid",
                    "retired ORDER BY k",
                )
            ]

        def deposit(rs, n):
            db.executemany(
                "INSERT INTO retired VALUES(?,?,?,?)",
                [(r[1], r[0], encode(r), n) for r in rs],
            )

        with tx(db):
            project(db, 0, 1, 0, [[None, 0, []]])
            project(db, 1, 1, 1, [["a", 20, [ids, [], refs[:2], 0, []]]])
            db.executemany(
                "INSERT INTO tomb VALUES('a',?,1)", [(encode(d),) for d in ids]
            )
            deposit(refs[:2], 1)
        expected = [["a", d, 1] for d in ids]
        with tx(db):
            project(db, 2, 1, 2, [module("one", refs[2:4]), module("two", refs[4:])])
            deposit(refs[2:], 2)
            ensure(
                inventory_order(*capture()) == (expected, refs[:2]), "partial history"
            )
        entries, tombs, retired = capture()
        ensure(
            inventory_order(entries, tombs, retired) == (expected, refs),
            "ordered history",
        )
        bad(lambda: inventory_order(entries, tombs[1:], retired), RuntimeError)
        bad(lambda: inventory_order(entries, tombs, retired[1:]), RuntimeError)
        bad(lambda: inventory_order(entries[1:], tombs, retired), RuntimeError)
        wrong = [(k, r, b, n + 1) for k, r, b, n in retired]
        bad(lambda: inventory_order(entries, tombs, wrong), RuntimeError)
    print(
        "PASS SQLite ordered bundle columns with 256 digests, five retirements, co-framed slots and read cuts"
    )


def replay_cuts(raw_frames, page, dispatch_required, idem=None):
    """Project an authenticated history at each possible cut, including 0.

    Caller checks signatures, pack commitments and authorization separately.
    These snapshots are transient test data, including the pre-erasure cuts.
    This covers the event catalog, release, branch, roster and key projections.
    The examples cover the tags exercised by the five signed histories.
    """

    def setup(c):
        init(c)
        install_job_tables(c)
        c.executescript("""
          CREATE TABLE retired(k TEXT PRIMARY KEY,repo TEXT,reference_bytes BLOB NOT NULL,n INTEGER) STRICT;
          CREATE TABLE owners(epoch INTEGER PRIMARY KEY,writer TEXT NOT NULL,claimed INTEGER UNIQUE) STRICT;
          CREATE TABLE policies(repo TEXT,b TEXT,config BLOB,PRIMARY KEY(repo,b)) STRICT;
          CREATE TABLE module_events(repo TEXT,ns TEXT,id TEXT,ordinal INTEGER,body BLOB,PRIMARY KEY(repo,ns,id,ordinal)) STRICT;
          CREATE TABLE live(k TEXT PRIMARY KEY,repo TEXT,meta BLOB NOT NULL) STRICT;
          CREATE TABLE tomb(repo TEXT,mid BLOB,ord INTEGER,PRIMARY KEY(repo,mid)) STRICT;
          CREATE TABLE branches(repo TEXT,b TEXT,rev BLOB,PRIMARY KEY(repo,b)) STRICT;
          CREATE TABLE releases(repo TEXT,id TEXT,rev BLOB,checks BLOB,st INTEGER,PRIMARY KEY(repo,id)) STRICT;
          CREATE TABLE receipts(repo TEXT,id BLOB,k TEXT,n INTEGER,PRIMARY KEY(repo,id)) STRICT;
          CREATE TABLE grants(repo TEXT,p TEXT,kind INTEGER,role INTEGER,PRIMARY KEY(repo,p,kind,role)) STRICT;
          CREATE TABLE votes(repo TEXT,c TEXT,branch TEXT,v BLOB,PRIMARY KEY(repo,c,branch)) STRICT;
          CREATE TABLE qualifications(repo TEXT,k TEXT,id BLOB, PRIMARY KEY(repo,k,id)) STRICT;
          CREATE TABLE signatures(n INTEGER PRIMARY KEY,epoch INTEGER,writer TEXT,k BLOB,s BLOB,header BLOB) STRICT;
          CREATE TABLE keys(id BLOB PRIMARY KEY,p TEXT) STRICT;
          CREATE TABLE repos(id TEXT PRIMARY KEY) STRICT;
          CREATE TABLE primary_branches(repo TEXT PRIMARY KEY,b TEXT NOT NULL,
            FOREIGN KEY(repo,b) REFERENCES branches(repo,b)) STRICT;
          CREATE TABLE roster(repo TEXT,c TEXT,rev BLOB,PRIMARY KEY(repo,c)) STRICT;
          CREATE TABLE catalog_epochs(epoch INTEGER PRIMARY KEY CHECK(epoch BETWEEN 1 AND 9223372036854775806),
            ord INTEGER NOT NULL UNIQUE CHECK(ord BETWEEN 0 AND 9223372036854775804)) STRICT;
        """)

    def image(c):
        return [
            sorted(c.execute(f"SELECT * FROM {t}"))
            for t in (
                "cursor",
                "entries",
                "live",
                "tomb",
                "branches",
                "releases",
                "keys",
                "repos",
                "roster",
                "receipts",
                "jobs",
                "grants",
                "votes",
                "qualifications",
                "signatures",
                "catalog_epochs",
                "retired",
                "owners",
                "idempotency",
                "policies",
                "settlements",
                "module_events",
                "primary_branches",
            )
        ]

    def apply(c, raw):
        header, kid, signature, entries = decode(raw, depth_limit=32)
        _, n, _, epoch, writer, clock, count, _ = decode(header)
        with tx(c):
            ensure(count == len(entries), "incomplete signed frame")
            project(c, n, epoch, clock, entries)
            if n:
                ensure(
                    scalar(
                        c,
                        "SELECT count(*) FROM keys WHERE p=? AND id=?",
                        writer,
                        encode(kid),
                    ),
                    "key before writer",
                )
            c.execute(
                "INSERT INTO signatures VALUES(?,?,?,?,?,?)",
                (n, epoch, writer, encode(kid), encode(signature), header),
            )
            if entries[0][1] in (0, 1):
                owner = entries[0][2][7 if n == 0 else 1]
                ensure(owner == writer, "owner must claim for itself")
                c.execute("INSERT INTO owners VALUES(?,?,?)", (epoch, owner, n))
            ensure(
                scalar(c, "SELECT writer FROM owners WHERE epoch=?", epoch) == writer,
                "not epoch owner",
            )
            # Pre-frame pins cannot be supplied by an earlier sibling.
            for repo, tag, body in entries:
                if tag == 15:
                    pins = body[11]
                    ensure(
                        1 <= len(pins) <= 256
                        and len({m[0] for m in pins}) == len(pins)
                        and all(
                            scalar(
                                c,
                                "SELECT count(*) FROM live WHERE repo=? AND k=? AND meta=?",
                                repo,
                                m[0],
                                encode(m),
                            )
                            for m in pins
                        ),
                        "unverified qualification pin",
                    )
            changed = False
            for index_entry, (repo, tag, b) in enumerate(entries):
                remember_request(c, writer, n, index_entry, (repo, tag, b))
                activate = []
                if tag == 0:
                    c.executemany(
                        "INSERT INTO keys VALUES(?,?)",
                        [(encode(b[i]), b[i - 1 if i != 2 else 0]) for i in [2, 5, 8]],
                    )
                elif tag in (2, 3, 4, 5, 6, 7):
                    code, fields = decode(b[0][0])[-1]
                    ensure(code == tag, "command mismatch")
                    if code == 2:
                        c.execute("INSERT INTO repos VALUES(?)", (fields[0],))
                    elif code == 7 and fields[0] == 2:
                        target, name = fields[1]
                        ensure(target == repo and scalar(
                            c, "SELECT count(*) FROM branches WHERE repo=? AND b=?", repo, name
                        ), "primary selection before landing")
                        ensure(c.execute(
                            "UPDATE primary_branches SET b=? WHERE repo=?", (name, repo)
                        ).rowcount == 1, "primary before first landing")
                    elif code == 7:
                        grant = fields[1]
                        ensure(grant[0] and grant[1] == repo, "test roster")
                        c.execute(
                            "INSERT INTO grants VALUES(?,?,?,?)",
                            (
                                repo,
                                grant[2],
                                fields[0],
                                grant[3] if not fields[0] else -1,
                            ),
                        )
                    else:
                        if code == 3:
                            who, added = fields[0], fields[3]
                        elif code == 4:
                            who, added = fields[0][1], fields[1]
                        elif code == 5:
                            who, added = fields[1][0], fields[1][1:]
                        else:
                            who, added = fields[0], fields[1:3]
                        if added:
                            c.execute(
                                "INSERT INTO keys VALUES(?,?)", (encode(added[0]), who)
                            )
                        if code == 4 and fields[2]:
                            c.execute(
                                "DELETE FROM keys WHERE id=?", (encode(fields[2]),)
                            )
                elif tag == 10:
                    ensure(
                        scalar(c, "SELECT count(*) FROM repos WHERE id=?", repo),
                        "publication before Create",
                    )
                    c.execute(
                        "INSERT INTO roster VALUES(?,?,?)", (repo, b[0], encode(b[1]))
                    )
                    activate = b[7]
                elif tag == 12:
                    app = decode(b[0][0])
                    c.execute(
                        "INSERT INTO votes VALUES(?,?,?,?)",
                        (repo, app[2], app[3], encode(b[0])),
                    )
                elif tag == 13:
                    job = b[0]
                    c.execute(
                        "INSERT INTO jobs VALUES(?,?,?,?,?,?,?)",
                        (
                            repo,
                            *job[1:4],
                            encode(job),
                            n,
                            encode(b[1][8]) if b[1][8] is not None else None,
                        ),
                    )
                elif tag == 14:
                    job = b[1]
                    ensure(
                        scalar(
                            c,
                            "SELECT count(*) FROM grants WHERE repo=? AND p=? AND kind=1",
                            repo,
                            job[4],
                        ),
                        "runner scope",
                    )
                    # Effective strict and duplicate-safe modes were resolved
                    # from indexed signed rows in the independent history fold.
                    if job[1] != 0 or encode(job) in dispatch_required:
                        ensure(
                            scalar(
                                c,
                                "SELECT count(*) FROM jobs WHERE repo=? AND origin=? AND n<?",
                                repo,
                                encode(job),
                                n,
                            ),
                            "missing prior dispatch",
                        )
                    c.execute(
                        "INSERT INTO settlements VALUES(?,?,?,?,?,?,?,?)",
                        (repo, encode(b[0]), *job[1:4], b[2], encode(job), n),
                    )
                    if b[2] == 0:
                        c.execute(
                            "INSERT INTO receipts VALUES(?,?,?,?)",
                            (repo, encode(b[3]), job[2], n),
                        )
                    activate = b[5]
                elif tag == 15:
                    ensure(
                        all(
                            scalar(
                                c,
                                "SELECT count(*) FROM receipts WHERE repo=? AND id=? AND n<?",
                                repo,
                                encode(d),
                                n,
                            )
                            for d in b[6:8]
                        ),
                        "parity receipts",
                    )
                    c.execute(
                        "INSERT INTO qualifications VALUES(?,?,?)",
                        (repo, b[0], encode(b[1])),
                    )
                elif tag == 17:
                    r, branch, prior, before, after, items, *_ = b[1]
                    ensure(before is None, "unexpected bootstrap policy digest")
                    c.execute(
                        "INSERT INTO policies VALUES(?,?,?)",
                        (repo, branch, encode(after)),
                    )
                    ensure(
                        r == repo and prior is None and items[-1][-1],
                        "expected bootstrap",
                    )
                    revision = encode(items[-1][2])
                    ensure(
                        scalar(
                            c,
                            "SELECT count(*) FROM roster WHERE (repo,c,rev)=(?,?,?)",
                            r,
                            items[-1][0],
                            revision,
                        ),
                        "unknown landing",
                    )
                    ensure(
                        scalar(
                            c,
                            "SELECT count(*) FROM votes WHERE (repo,c,branch,v)=(?,?,?,?)",
                            r,
                            items[-1][0],
                            branch,
                            encode(items[-1][1]),
                        ),
                        "wrong vote",
                    )
                    c.execute(
                        "INSERT INTO branches VALUES(?,?,?)", (r, branch, revision)
                    )
                    c.execute(
                        "INSERT INTO primary_branches VALUES(?,?) ON CONFLICT(repo) DO NOTHING",
                        (r, branch),
                    )
                elif tag == 18:
                    if b[0] == 0:
                        bundle = b[1][0]
                        rev = encode(bundle[4])
                        ensure(
                            scalar(
                                c,
                                "SELECT count(*) FROM policies WHERE repo=? AND config=?",
                                repo,
                                encode(bundle[6]),
                            ),
                            "missing release policy",
                        )
                        ensure(
                            scalar(
                                c,
                                "SELECT count(*) FROM branches WHERE repo=? AND rev=?",
                                repo,
                                rev,
                            ),
                            "not landed",
                        )
                        ensure(
                            scalar(
                                c,
                                "SELECT count(*) FROM receipts WHERE repo=? AND id=?",
                                repo,
                                encode(bundle[7]),
                            ),
                            "missing build",
                        )
                        c.execute(
                            "INSERT INTO releases VALUES(?,?,?,?,0)",
                            (repo, bundle[2], rev, encode(bundle[-1])),
                        )
                    else:
                        rel, st, ids = b[1]
                        required = decode(
                            scalar(
                                c,
                                "SELECT checks FROM releases WHERE repo=? AND id=?",
                                repo,
                                rel,
                            )
                        )
                        ensure(
                            st == 1 and len(ids) == len(required), "evidence alignment"
                        )
                        for k, d in zip(required, ids, strict=True):
                            ensure(
                                scalar(
                                    c,
                                    "SELECT count(*) FROM receipts WHERE repo=? AND k=? AND id=? AND n<?",
                                    repo,
                                    k,
                                    encode(d),
                                    n,
                                ),
                                "ordered evidence",
                            )
                        ensure(
                            c.execute(
                                "UPDATE releases SET st=? WHERE repo=? AND id=? AND st=0",
                                (st, repo, rel),
                            ).rowcount
                            == 1,
                            "terminal release",
                        )
                elif tag in (20, 21):
                    if tag == 20:
                        ids, activate, retired = b[:3]
                        c.executemany(
                            "INSERT INTO tomb VALUES(?,?,?)",
                            [(repo, encode(d), n) for d in ids],
                        )
                    else:
                        activate, retired = b[4:6]
                        c.execute(
                            "INSERT INTO module_events VALUES(?,?,?,?,?)",
                            (repo, b[0], b[2], n, encode(b)),
                        )
                    for reference_bytes in retired:
                        scope, k, category, alg, widx_digest = reference_bytes
                        ensure(
                            repo == scope and (tag != 20 or category == 2),
                            "wrong retired role",
                        )
                        meta = decode(
                            scalar(
                                c, "SELECT meta FROM live WHERE repo=? AND k=?", repo, k
                            )
                        )
                        ensure(
                            [widx_digest, category, alg] == meta[3:6],
                            "retirement shape",
                        )
                        c.execute(
                            "INSERT INTO retired VALUES(?,?,?,?)",
                            (k, scope, encode(reference_bytes), n),
                        )
                        ensure(
                            c.execute(
                                "DELETE FROM live WHERE repo=? AND k=?", (repo, k)
                            ).rowcount
                            == 1,
                            "missing retired",
                        )
                    changed |= bool(retired)
                else:
                    ensure(tag == 1, "unreviewed fixture projection")
                changed |= bool(activate) or tag == 20
                for meta in activate:
                    ensure(meta[1] == repo, "foreign catalog")
                    ensure(
                        not scalar(
                            c, "SELECT count(*) FROM retired WHERE k=?", meta[0]
                        ),
                        "retired Pack address reused",
                    )
                    c.execute(
                        "INSERT INTO live VALUES(?,?,?)", (meta[0], repo, encode(meta))
                    )

            # One serial publication cut per atomic catalog transaction.
            if changed:
                c.execute(
                    "INSERT INTO catalog_epochs SELECT IFNULL(MAX(epoch),0)+1, ? FROM catalog_epochs",
                    (n,),
                )

    length = len(raw_frames)
    short = length == 9
    activations = (
        [4, 6] if short else [4, 6, 10, 12, 14] + ({17: [16], 19: [17]}.get(length, []))
    )
    end = decode(decode(raw_frames[-1], depth_limit=32)[0])

    def matched(c):
        ensure(
            list(c.execute("SELECT epoch,ord FROM catalog_epochs ORDER BY epoch"))
            == list(enumerate(activations, 1)),
            "storage epoch order",
        )
        packs, tombs, retired = page[-3:]
        ensure(tip(c) == (length, end[3], end[5]), "journal cursor")
        ensure(
            dict(c.execute("SELECT k,meta FROM live"))
            == {p[0]: encode(p) for p in packs},
            "manifest inventory",
        )
        ensure(
            sorted(c.execute("SELECT * FROM tomb"))
            == sorted((r, encode(m), n) for r, m, n in tombs),
            "manifest tombstones",
        )
        ensure(
            dict(c.execute("SELECT k,reference_bytes FROM retired"))
            == {s[1]: encode(s) for s in retired},
            "manifest retired references",
        )
        ensure(
            {o for (o,) in c.execute("SELECT origin FROM jobs")}
            == {
                encode(b[0])
                for raw in raw_frames
                for _, t, b in decode(raw, depth_limit=32)[-1]
                if t == 13
            }
            and {
                o
                for (o,) in c.execute(
                    "SELECT j.origin FROM jobs j JOIN settlements s ON j.origin=s.origin"
                )
            }
            == dispatch_required,
            "dispatch scope",
        )
        if idem is not None:
            compare = {
                (r or None, a, k)
                for r, a, k in c.execute("SELECT scope,actor,idem FROM idempotency")
            }
            ensure(compare == idem, "committed idempotency table")
        tables = (
            "repos",
            "roster",
            "keys",
            "branches",
            "policies",
            "releases",
            "signatures",
            "receipts",
            "settlements",
            "owners",
        )
        ensure(
            [scalar(c, f"SELECT count(*) FROM {table}") for table in tables]
            == [
                3,
                2,
                8,
                2,
                2,
                int(not short),
                length,
                2 if short else 4,
                3 if short else 5 + int(length == 19),
                1 if short else 2,
            ],
            "projection cardinality",
        )
        if not short:
            ensure(scalar(c, "SELECT st FROM releases") == 1, "explicit promotion")

    with pair() as (db, reader, root):
        setup(db)
        rebuilt = [image(reader)]
        for row in raw_frames:
            apply(db, row)
            rebuilt.append(image(reader))
        final = image(reader)
        observations = []
        matched(reader)
        for i in range(len(raw_frames) + 1):
            with closing(
                sqlite3.connect(root / f"cut-{i}", isolation_level=None)
            ) as prefix:
                setup(prefix)
                for row in raw_frames[:i]:
                    apply(prefix, row)
                with closing(
                    sqlite3.connect(":memory:", isolation_level=None)
                ) as resumed:
                    checkpoint = image(prefix)
                    ensure(rebuilt[i] == checkpoint, "snapshot diverged from fold")
                    prefix.backup(resumed)
                    ensure(image(resumed) == checkpoint, "cut differs before replay")
                    observations.append((checkpoint, rebuilt[i] == checkpoint))
                    for row in raw_frames[i:]:
                        apply(resumed, row)
                    matched(resumed)
                    ensure(image(resumed) == final, "suffix projection mismatch")
        # A failed epoch update must roll back activation of every Pack,
        # even when two Repositories publish in one frame.
        with closing(sqlite3.connect(":memory:", isolation_level=None)) as attempt:
            setup(attempt)
            for raw in raw_frames[:4]:
                apply(attempt, raw)
            before = image(attempt)
            attempt.execute("""CREATE TRIGGER stop_epoch BEFORE INSERT ON catalog_epochs
                    BEGIN SELECT RAISE(ABORT,'epoch'); END""")
            bad(lambda: apply(attempt, raw_frames[4]))
            ensure(image(attempt) == before, "committed activation without epoch")
            attempt.execute("DROP TRIGGER stop_epoch")
            apply(attempt, raw_frames[4])
            ensure(image(attempt) == rebuilt[5], "epoch retry divergence")
        # Inject a real abort on the second landing. Neither branch, signature nor cursor survives.
        with closing(sqlite3.connect(":memory:", isolation_level=None)) as probe:
            setup(probe)
            for raw in raw_frames[:8]:
                apply(probe, raw)
            prior = image(probe)
            probe.execute("""CREATE TRIGGER stop_group BEFORE INSERT ON branches
                    WHEN NEW.repo='payroll' BEGIN SELECT RAISE(ABORT,'second target'); END""")
            bad(lambda: apply(probe, raw_frames[8]))
            ensure(prior == image(probe), "half landing")
            probe.execute("DROP TRIGGER stop_group")
            for raw in raw_frames[8:]:
                apply(probe, raw)
            ensure(image(probe) == final, "retry mismatch")
        with closing(sqlite3.connect(":memory:", isolation_level=None)) as partial:
            setup(partial)
            apply(partial, raw_frames[0])
            before = image(partial)
            for row in (raw_frames[0], raw_frames[2]):
                bad(lambda: apply(partial, row), RuntimeError)
                ensure(image(partial) == before, "failed projection changed cursor")
    return observations


def check_write_drain():
    """Stale views and expired sessions cannot prove absence of pending PUTs.

    The provider and the two drain facts are independent of SQLite.
    A process restart can discard every row. Only a fresh projection, the
    occupied ordinal and a final PUT disposition authorize collection here.
    """
    for winner, elapsed, offer, logical_age in product(
        (10, 1), (599999, 600000), (True, False), (86400000, 86400001)
    ):
        with pair() as (db, reader, _):
            journal = {0: (1, 0, [[None, 0, []]])}
            store = {"blob"}
            session = {"blob"}
            attempts = {}
            init(db)
            db.execute("CREATE TABLE active(k TEXT PRIMARY KEY) STRICT")

            def rebuild():
                with tx(db):
                    while tip(db)[0] in journal:
                        n = tip(db)[0]
                        ep, t, entries = journal[n]
                        project(db, n, ep, t, entries)
                        for repo, tag, k in entries:
                            if tag == 10:
                                db.execute("INSERT INTO active VALUES(?)", (k,))

            def collectible(c):
                return (
                    logical_age > 86400000
                    and not session
                    and not scalar(c, "SELECT count(*) FROM active")
                )

            def start():
                with tx(db):
                    if (
                        tip(db)[0] != len(journal)
                        or 1 not in journal
                        or elapsed < 600000
                        or offer
                        or not collectible(db)
                    ):
                        return False
                    attempts.setdefault(("blob", 1), None)
                    return True

            rebuild()
            reader.execute("BEGIN")
            ensure(tip(reader)[0] == 1, "initial prefix")
            # Offer at ordinal 1 was sent with a live session. Drop volatile
            # memory. Advancing wall time past 24 h cannot settle that offer.
            session.clear()
            ensure(collectible(reader) == (logical_age > 86400000), "strict age")
            ensure(not start(), "unresolved ordinal")
            publication = (1, 100, [["acme", 10, "blob"]])
            claim = (2, 10000, [[None, 1, [2, "standby", "restart"]]])
            journal[1] = publication if winner == 10 else claim
            ensure(not start(), "unprojected winner")
            rebuild()
            ensure(
                collectible(reader) == (logical_age > 86400000),
                "reader snapshot changed",
            )
            reader.execute("ROLLBACK")
            ensure(
                collectible(reader) == (winner == 1 and logical_age > 86400000),
                "activation was not projected",
            )
            can_delete = (
                winner == 1
                and logical_age > 86400000
                and elapsed >= 600000
                and not offer
            )
            ensure(start() == can_delete, "unexpected delete eligibility")
            if can_delete:
                ensure(attempts == {("blob", 1): None}, "intent before call")
                store.remove("blob")
                # Lost outcome, then an exact-key retry with a new attempt.
                ensure(
                    "blob" not in store and attempts[("blob", 1)] is None, "lost reply"
                )
                attempts[("blob", 2)] = None
                outcome = 0 if "blob" in store else 1
                store.discard("blob")
                attempts[("blob", 2)] = outcome
                ensure(
                    attempts == {("blob", 1): None, ("blob", 2): 1},
                    "incorrect attempt reconciliation",
                )
            ensure(("blob" in store) == (not can_delete), "wrong physical outcome")
            ensure(
                not (winner == 10 and "blob" not in store),
                "committed member disappeared",
            )
    print(
        "PASS SQLite 16 publication and takeover cuts, pending offers, stale reader and 600000 ms PUT drain"
    )


def check_epoch_allocation():
    from .core_wire import ulid

    alphabet = "0123456789ABCDEFGHJKMNPQRSTVWXYZ"

    def token(epoch, n):
        v = (epoch << 64) | n
        encoded = "".join(alphabet[(v >> i) & 31] for i in range(125, -1, -5))
        raw = sum(alphabet.index(c) << (i * 5) for i, c in enumerate(reversed(encoded)))
        ensure(divmod(raw, 2**64) == (epoch, n), "128-bit packing")
        return encoded

    maxima = [1, 31, 32, 1024, 2**62, M - 2, M - 1]
    ids = [token(e, n) for e, n in product(maxima, [*maxima, M, M + 1, 2**64 - 1])]
    ensure(all(map(ulid, ids)) and len(set(ids)) == len(ids), "incarnation grammar")
    with pair() as (db, reader, _):
        init(db)
        with tx(db):
            project(db, 0, 1, 0, [[None, 0, []]])
        db.execute(f"""CREATE TEMP TABLE serial(epoch INTEGER PRIMARY KEY,
            x INTEGER NOT NULL CHECK(0<=x AND x<{M})) STRICT""")

        def claim():
            epoch = tip(db)[1] + 1
            with tx(db):
                project(
                    db,
                    tip(db)[0],
                    epoch,
                    tip(db)[2] + 10000,
                    [[None, 1, [epoch, "node", "boot"]]],
                )
                db.execute("INSERT INTO serial VALUES(?,0)", (epoch,))

        def issue_key(e):
            with tx(db):
                row = db.execute(
                    """UPDATE serial SET x=x+1 WHERE epoch=? AND x<?
                     AND epoch=(SELECT epoch FROM cursor) RETURNING x""",
                    (e, M - 1),
                ).fetchone()
                ensure(row, "counter stopped")
            return token(e, row[0])

        claim()
        lost = issue_key(2)
        ensure(issue_key(2) != lost, "lost put reused")
        db.execute("DELETE FROM serial")
        bad(lambda: issue_key(2), RuntimeError)
        claim()
        ensure(issue_key(3) != lost and tip(reader)[1] == 3, "reused epoch")
        db.execute("UPDATE serial SET x=?", (M - 2,))
        ensure(issue_key(3) == token(3, M - 1), "last allowed identifier")
        bad(lambda: issue_key(3), RuntimeError)
        ensure(scalar(db, "SELECT x FROM serial") == M - 1, "integer overflow")
    print(
        "PASS SQLite 70 epoch and counter boundaries, lost response, restart claim and signed stop"
    )


def check_purge_restarts():
    """Rebuild the purge view even after a crash before any intent exists."""
    from .durability_vectors import targets, ticket
    from . import core_wire as w

    def open_view(c, frozen, log, objects):
        # The authoritative freeze comes from RedactContent plus the fenced
        # prefix scan. The WAL cannot supply the closed list after a restore.
        with tx(c):
            c.execute("DROP TABLE IF EXISTS inventory")
            c.execute("""CREATE TABLE inventory(
                k TEXT PRIMARY KEY, target BLOB UNIQUE NOT NULL, attempt TEXT,
                terminal INTEGER CHECK(terminal IN (0,1)),
                CHECK(terminal IS NULL OR attempt IS NOT NULL)) STRICT""")
            c.executemany(
                "INSERT INTO inventory(k,target) VALUES(?,?)",
                [(k, encode(t)) for t, k in frozen],
            )
            for k, (intent, done) in log.items():
                record = w.canonical(intent)
                ensure(w.delete_intent(record), "invalid intent")
                attempt = record[2]
                status = None
                if done is not None:
                    result = w.canonical(done)
                    ensure(
                        w.delete_done(result)
                        and encode(result[1:3]) == encode(record[1:3]),
                        "purge reply identity",
                    )
                    ensure(k not in objects, "terminal delete still present")
                    status = result[3]
                cur = c.execute(
                    "UPDATE inventory SET attempt=?,terminal=? WHERE k=? AND target=?",
                    (attempt, status, k, encode(record[1])),
                )
                ensure(cur.rowcount == 1, "wrong target")

    def finished(c):
        return not scalar(
            c, "SELECT EXISTS(SELECT 1 FROM inventory WHERE terminal IS NULL)"
        )

    def advance(c, frozen, log, objects, pins, lost):
        if any(pin < 5 for pin in pins):
            return False
        for i, (target, key) in enumerate(frozen):
            if key not in log:
                # The confirmed outcome is a second, independent object.
                log[key] = (encode(ticket(target, i + 1)[0]), None)
            elif log[key][1] is not None:
                continue
            else:
                removed = key in objects
                objects.discard(key)
                if lost:
                    return True
                done = ticket(target, i + 1)[1]
                done[3] = 0 if removed else 1
                log[key] = (log[key][0], encode(done))
            open_view(c, frozen, log, objects)
            return True
        return False

    frozen = list(targets())
    unaffected = {"checkpoints/12.db.zst", "cache/web/n/2", "packs/web/new"}
    schedule = (False, True, False) * len(frozen)
    for pos in range(len(schedule) + 1):
        objects = unaffected | {k for _, k in frozen}
        log = {}
        with pair() as (db, reader, root):
            open_view(db, frozen, log, objects)
            ensure(
                not advance(db, frozen, log, objects, [4, 5], False) and not log,
                "old pin admitted",
            )
            for lost in schedule[:pos]:
                ensure(advance(db, frozen, log, objects, [5], lost), "unexpected end")
            ensure(finished(reader) == (pos == len(schedule)), "premature ack")
            # Deliberately lose the projection, including ordinary pending work.
            db.execute("DROP TABLE inventory")
            with closing(
                sqlite3.connect(root / "wal.db", isolation_level=None)
            ) as fresh:
                open_view(fresh, frozen, dict(log), objects)
                ensure(finished(fresh) == (pos == len(schedule)), "bad restart")
                for _ in range(2 * len(frozen) + 1):
                    if not advance(fresh, frozen, log, objects, [], False):
                        break
                ensure(
                    finished(fresh) and objects == unaffected,
                    "lost work or over-delete",
                )
                if pos == len(schedule):
                    ensure(
                        scalar(fresh, "SELECT min(terminal) FROM inventory") == 1,
                        "lost delete replies",
                    )
                k = frozen[0][1]
                wrong = ticket(frozen[0][0], 10)[1]
                bad(
                    lambda: open_view(
                        fresh, frozen, {k: (log[k][0], encode(wrong))}, objects
                    ),
                    RuntimeError,
                )
                bad(lambda: open_view(fresh, frozen, log, objects | {k}), RuntimeError)
                ensure(finished(reader), "failed replay changed the projection")
    print(
        "PASS SQLite 13 purge restart cuts, four targets, pin barrier, lost replies and attempt binding"
    )


CORE_CHECKS = (
    check_atomic_cursor,
    check_clock_authority,
    check_read_lease,
    check_disposable_view,
    check_sequence_history,
    check_principal_rotation,
    check_ancestor_access,
    check_incarnation_custody,
    check_redaction_survival,
    check_sibling_settlements,
    check_effect_custody,
    check_module_replay,
    check_parallel_landing,
    check_queue_period,
    check_taint_cut,
    check_release_verdict,
    check_write_drain,
    check_epoch_allocation,
    check_inventory_order,
    check_purge_restarts,
)
