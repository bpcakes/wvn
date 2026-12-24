"""Stateful queue observations on a disposable projection of admitted slots."""

from contextlib import closing
from itertools import product
import sqlite3

from .sqlite_core import bad, ensure, pair, scalar, tx
from .sqlite_queue import ENQUEUE, queues


def check_permission_replay():
    """Compare the durable withdrawal and the authority behind the current entry."""
    site = ("acme", "main", "child")
    creds = [
        ("principal", "sponsor"), ("principal", "parent-actor"), ("principal", "leaf-actor"),
        ("key", "issuer-key"), ("key", "holder"),
        ("key", "child-key"), ("token", "root"), ("token", "child"), ("issuer", "issuer"),
    ]

    def enter(c, n, *, writer=False, branch="main"):
        if writer and scalar(c, """
            SELECT EXISTS(SELECT 1 FROM blocked WHERE (repo,branch,c)=(?,?,?))
                OR EXISTS(SELECT 1 FROM repair WHERE (repo,c)=(?,?))
        """, "acme", branch, "child", "acme", "child"):
            raise ValueError("blocked")
        c.execute(ENQUEUE, ("acme", branch, "child", n, "rev", None, None, None))
        sponsor = None if writer else ("sponsor" if n == 1 else "new")
        c.execute("INSERT INTO origin VALUES('acme',?,?)", (n, sponsor))
        if not writer:
            c.execute("DELETE FROM blocked WHERE (repo,branch,c)=(?,?,?)", ("acme", branch, "child"))
            c.execute("DELETE FROM repair WHERE (repo,c)=('acme','child')")
            c.executemany("INSERT INTO credentials VALUES('acme',?,?,?)",
                          [(n, kind, key) for kind, key in (creds if n == 1 else [("principal", "new")])])

    def exit_slot(c, action):
        c.execute("""
            INSERT OR IGNORE INTO blocked
            SELECT repo,branch,c FROM queue WHERE (repo,branch,c)=(?,?,?)
        """, site)
        if action == "evict":
            c.execute("INSERT INTO repair VALUES('acme','child')")
        if action == "clear":
            c.execute("DELETE FROM approval WHERE (repo,c)=('acme','child')")
        c.execute("DELETE FROM queue WHERE (repo,branch,c)=(?,?,?)", site)

    def can_land(c, target):
        return bool(scalar(c, """
            SELECT EXISTS(SELECT 1 FROM queue q JOIN origin o USING(repo,n)
              WHERE (q.repo,q.branch,q.c)=(?,?,?) AND q.rev=?
              AND (o.sponsor IS NULL OR EXISTS(
                SELECT 1 FROM roles r WHERE r.pid=o.sponsor AND (
                    (r.scope IS NULL AND r.role=0) OR
                    (r.scope=q.repo AND r.role IN (0,1,2)))))
              AND NOT EXISTS (
                SELECT 1 FROM credentials e JOIN denied d USING(kind,key)
                WHERE (e.repo,e.n)=(q.repo,q.n)))
        """, *site, target))

    for action in ("withdraw", "evict", "clear"):
        with pair() as (db, reader, path):
            queues(db, seed=False)
            db.executescript("""
                CREATE TABLE origin(repo TEXT,n INTEGER,sponsor TEXT,PRIMARY KEY(repo,n)) STRICT;
                CREATE TABLE roles(scope TEXT,pid TEXT NOT NULL,role INTEGER NOT NULL,
                    UNIQUE(scope,pid,role)) STRICT;
                INSERT INTO roles VALUES('acme','sponsor',1),('other','sponsor',1),
                    ('acme','new',2),('acme','sponsor',4);
                CREATE TABLE credentials(repo TEXT,n INTEGER,kind TEXT,key TEXT,
                  PRIMARY KEY(repo,n,kind,key)) STRICT;
                CREATE TABLE denied(kind TEXT,key TEXT,PRIMARY KEY(kind,key)) STRICT;
                CREATE TABLE blocked(repo TEXT,branch TEXT,c TEXT,PRIMARY KEY(repo,branch,c)) STRICT;
                CREATE TABLE repair(repo TEXT,c TEXT,PRIMARY KEY(repo,c)) STRICT;
                INSERT INTO approval VALUES('acme','child');
                INSERT INTO blocked VALUES('acme','next','child');
            """)
            with tx(db):
                exit_slot(db, "clear")
                ensure(not scalar(db, "SELECT count(*) FROM blocked WHERE branch='main'"),
                       "approval withdrawal without live entry")
                db.execute("INSERT INTO approval VALUES('acme','child')")
                enter(db, 1)
            with tx(db):
                db.execute("UPDATE queue SET rev='restacked' WHERE n=1")
            ensure(not can_land(reader, "rev") and can_land(reader, "restacked"), "restacked head")
            for credential in creds:
                db.execute("SAVEPOINT tentative")
                db.execute("INSERT INTO denied VALUES(?,?)", credential)
                ensure(not can_land(db, "restacked") and can_land(reader, "restacked"),
                       "revocation did not gate the initiating credential")
                db.execute("ROLLBACK TO tentative")
                db.execute("RELEASE tentative")
            # Keep the original credentials across automatic restacks. A role
            # in another Repository or an unrelated role here cannot suffice.
            with tx(db):
                db.execute("DELETE FROM roles WHERE scope='acme' AND pid='sponsor' AND role=1")
                ensure(can_land(reader, "restacked") and not can_land(db, "restacked"),
                       "demotion leaked an uncommitted cut")
            with closing(sqlite3.connect(path / "wal.db")) as restarted:
                ensure(not can_land(restarted, "restacked"), "demoted sponsor survived restart")
            for scope in (None, "acme", "other"):
                for k in range(6):
                    db.execute("SAVEPOINT temp_role")
                    db.execute("INSERT OR IGNORE INTO roles VALUES(?,'sponsor',?)", (scope, k))
                    allowed = (scope is None and k == 0) or (scope == "acme" and k <= 2)
                    ensure(can_land(db, "restacked") == allowed, "effective QueueManage role")
                    db.execute("ROLLBACK TO temp_role")
                    db.execute("RELEASE temp_role")
            with tx(db):
                db.execute("INSERT INTO roles VALUES(NULL,'sponsor',0)")
            ensure(can_land(reader, "restacked"), "restored live grant")
            with tx(db):
                db.execute("INSERT INTO denied VALUES('principal','parent-actor')")
            ensure(not can_land(reader, "restacked"), "revoked ancestor after publication")
            db.execute("SAVEPOINT pending")
            exit_slot(db, action)
            db.execute("ROLLBACK TO pending")
            db.execute("RELEASE pending")
            ensure(scalar(reader, "SELECT count(*) FROM queue") == 1, "premature removal")
            with tx(db):
                exit_slot(db, action)
                ensure(scalar(reader, "SELECT count(*) FROM blocked") == 1, "partial stop")
            with closing(sqlite3.connect(path / "wal.db", isolation_level=None)) as reopened:
                ensure(scalar(reopened, "SELECT count(*) FROM blocked") == 2, "lost queue stop")
                ensure(scalar(reopened, "SELECT count(*) FROM approval") == (action != "clear"),
                       "withdrawal changed approval")
                bad(lambda: enter(reopened, 2, writer=True), ValueError)
                if action == "evict":
                    bad(lambda: enter(reopened, 2, writer=True, branch="other"), ValueError)
                ensure(scalar(reopened, "SELECT high FROM counter") == 1, "failed admission allocated")
                # A new caller never clears the separate block on another Branch.
                with tx(reopened):
                    enter(reopened, 2)
                ensure(scalar(reader, "SELECT branch FROM blocked") == "next", "broad unblock")
                with tx(reopened):
                    reopened.execute("DELETE FROM queue WHERE (repo,c)=('acme','child')")
                    reopened.execute("DELETE FROM blocked WHERE (repo,c)=('acme','child')")
                with tx(reopened):
                    enter(reopened, 3, writer=True)
                ensure(can_land(reader, "rev"), "obsolete admission leaked into automatic entry")
                with tx(reopened):
                    exit_slot(reopened, "withdraw")
                    # An authorized manual landing is also a site-specific reset.
                    reopened.execute("DELETE FROM blocked WHERE (repo,branch,c)=(?,?,?)", site)
                ensure(not scalar(reader, "SELECT count(*) FROM blocked"), "landing left a block")
    print("PASS SQLite three queue stops, nine initiating credentials, live sponsor roles and restart")


def check_live_parent():
    """An abandoned follow-up retains the earlier landing. Any landed head prevents Abandon."""
    with pair() as (db, reader, path):
        db.executescript("""
            CREATE TABLE past(repo TEXT,branch TEXT,c TEXT,rev TEXT,live INTEGER,
                PRIMARY KEY(repo,branch,rev), CHECK(live IN(0,1))) STRICT;
            CREATE TABLE revisions(repo TEXT,rev TEXT,base TEXT,writer_parent TEXT,
                PRIMARY KEY(repo,rev)) STRICT;
            CREATE TABLE heads(repo TEXT,c TEXT,rev TEXT,PRIMARY KEY(repo,c,rev)) STRICT;
            CREATE TABLE approvals(repo TEXT,c TEXT,rev TEXT,at_ord INTEGER,PRIMARY KEY(repo,c,rev)) STRICT;
            INSERT INTO past VALUES ('acme','main','A','a1',1),('acme','main','A','a2',1),
                ('acme','next','A','a1',1), ('other','main','B','bad',1);
            INSERT INTO revisions VALUES ('acme','a3','bad',NULL),
                ('acme','a4','a2','a3'),('acme','a5','a1','a4');
            INSERT INTO heads VALUES ('acme','A','a5');
            INSERT INTO approvals VALUES ('acme','A','a2',5);
        """)

        def live(c, branch):
            return bool(scalar(c, """
                SELECT EXISTS(SELECT 1 FROM past WHERE (repo,branch,c,live)=('acme',?,'A',1))
            """, branch))

        def bases(c):
            return bool(scalar(c, """
                WITH RECURSIVE chain(rev) AS (
                    VALUES('a5') UNION
                    SELECT writer_parent FROM revisions JOIN chain USING(rev)
                    WHERE repo='acme' AND writer_parent IS NOT NULL
                )
                SELECT NOT EXISTS(
                    SELECT 1 FROM chain x LEFT JOIN revisions v ON (v.repo,v.rev)=('acme',x.rev)
                    WHERE v.rev IS NULL OR (v.base IS NOT NULL
                    AND NOT EXISTS(SELECT 1 FROM past p WHERE (p.repo,p.rev)=('acme',v.base)))
                ) AND EXISTS(
                    SELECT 1 FROM revisions JOIN chain USING(rev)
                    WHERE repo='acme' AND writer_parent IS NULL
                )
            """))

        def restore(c, cleared):
            return scalar(c, """
                WITH current AS (SELECT * FROM heads WHERE (repo,c)=('acme','A'))
                SELECT CASE
                WHEN EXISTS(SELECT 1 FROM current JOIN past USING(repo,c,rev)) THEN 5
                WHEN (SELECT count(*) FROM current)>1 THEN 2
                WHEN NOT EXISTS(SELECT 1 FROM current) THEN 0
                WHEN EXISTS(SELECT 1 FROM current JOIN approvals USING(repo,c,rev)
                     WHERE at_ord>?) THEN 3
                ELSE 1 END
            """, cleared)

        def abandon(c):
            if scalar(c, """
                SELECT EXISTS(SELECT 1 FROM heads JOIN past USING(repo,c,rev)
                   WHERE (repo,c)=('acme','A'))
            """):
                raise ValueError("landed head")
            c.execute("INSERT INTO abandoned VALUES('acme','A')")

        db.execute("CREATE TABLE abandoned(repo TEXT,c TEXT,PRIMARY KEY(repo,c)) STRICT")
        with tx(db):
            abandon(db)
        ensure(live(reader, "main") and scalar(reader, "SELECT count(*) FROM abandoned"),
               "abandoned follow-up removed an earlier landing")
        with tx(db):
            db.execute("DELETE FROM abandoned")
            db.execute("INSERT INTO heads VALUES('acme','A','a4')")
            ensure(restore(db, 0) == 2, "divergent unlanded heads")
            db.execute("DELETE FROM heads WHERE rev='a4'")
        ensure(live(reader, "main") and restore(reader, 0) == 1, "old revision approved follow-up")
        ensure(not bases(reader), "unlanded caller base behind two writer revisions")
        with tx(db):
            db.execute("UPDATE revisions SET base='a1' WHERE rev='a3'")
            db.execute("UPDATE past SET live=0 WHERE (branch,rev)=('main','a2')")
            db.execute("INSERT INTO approvals VALUES ('acme','A','a5',9)")
        ensure(bases(reader) and live(reader, "main"), "surviving earlier parent")
        ensure(restore(reader, 8) == 3 and restore(reader, 9) == 1, "exact head and approval cut")
        with tx(db):
            db.execute("UPDATE past SET live=0 WHERE branch='main' AND repo='acme'")
            db.execute("INSERT INTO heads VALUES ('acme','A','a2')")
        ensure(restore(reader, 0) == 5, "a divergent sibling concealed a landed head")
        bad(lambda: abandon(db), ValueError)
        with tx(db):
            db.execute("DELETE FROM heads WHERE rev='a5'")
            db.execute("UPDATE revisions SET base=NULL WHERE rev='a3'")
        with closing(sqlite3.connect(path / "wal.db")) as reopened:
            ensure(restore(reopened, 0) == 5, "lost historical head")
            ensure(bases(reopened) and not live(reopened, "main") and live(reopened, "next"),
                   "retracted revision continued to satisfy dependency")
    print("PASS SQLite ever-landed bases, abandoned follow-up, divergent landed head and exact approval")


def check_constraint_stop():
    """Model the two PS-PROJ-06 sets in a disposable WAL projection."""
    main = ("acme", "main", "child")
    nearby = (("acme", "next", "child"), ("other", "main", "child"), ("acme", "main", "peer"))
    constraints = (("parent", None), (None, "pair"), ("parent", "pair"))

    def blocks(c, key=main):
        return c.execute("""
            SELECT EXISTS(SELECT 1 FROM auto_enq_blocked WHERE (repo,b,ch)=(?,?,?)),
                   EXISTS(SELECT 1 FROM constrained_auto_enq_blocked WHERE (repo,b,ch)=(?,?,?))
        """, (*key, *key)).fetchone()

    def enter(c, n, parent=None, group=None, *, automatic=False):
        if automatic and (parent is not None or group is not None or any(blocks(c))):
            raise ValueError("automatic admission blocked")
        c.execute(ENQUEUE, (*main, n, f"rev{n}", parent, group, 2 if group is not None else None))
        if not automatic:
            c.execute("DELETE FROM auto_enq_blocked WHERE (repo,b,ch)=(?,?,?)", main)
            c.execute("""
                INSERT OR IGNORE INTO constrained_auto_enq_blocked
                SELECT repo,branch,c FROM queue WHERE (repo,branch,c)=(?,?,?)
                    AND (parent IS NOT NULL OR g IS NOT NULL)
            """, main)
            c.execute("""
                DELETE FROM constrained_auto_enq_blocked WHERE (repo,b,ch) IN
                    (SELECT repo,branch,c FROM queue WHERE (repo,branch,c)=(?,?,?)
                     AND parent IS NULL AND g IS NULL)
            """, main)

    def publication(c):
        c.execute("DELETE FROM queue WHERE (repo,c)=(?,?)", (main[0], main[2]))
        c.execute("DELETE FROM auto_enq_blocked WHERE (repo,ch)=(?,?)", (main[0], main[2]))

    def landing(c):
        # Apply the local effects of a validated window. If this Change
        # declared a parent, that parent lands first in the same window.
        c.execute("""
            DELETE FROM queue WHERE (repo,branch,c) IN
                (SELECT repo,branch,parent FROM queue WHERE (repo,branch,c)=(?,?,?))
        """, main)
        removed = c.execute("DELETE FROM queue WHERE (repo,branch,c)=(?,?,?)", main)
        ensure(removed.rowcount == 1, "landing needs an admitted test row")
        for table in ("auto_enq_blocked", "constrained_auto_enq_blocked"):
            c.execute(f"DELETE FROM {table} WHERE (repo,b,ch)=(?,?,?)", main)

    for fields, exit_kind, reset in product(
        constraints, ("withdraw", "evict", "clear", "publish"), ("solo", "land")
    ):
        with pair() as (db, reader, path):
            queues(db, seed=False)
            for table in ("auto_enq_blocked", "constrained_auto_enq_blocked"):
                db.execute(f"""CREATE TABLE {table}(
                    repo TEXT,b TEXT,ch TEXT, PRIMARY KEY(repo,b,ch)) STRICT""")
            db.executemany("INSERT INTO constrained_auto_enq_blocked VALUES(?,?,?)", nearby)
            db.execute(ENQUEUE, ("acme", "main", "parent", 1, "base", None, None, None))
            with tx(db):
                enter(db, 2, *fields)
                db.execute("UPDATE queue SET rev='restacked' WHERE n=2")
                ensure(blocks(reader) == (0, 0), "partial constrained admission")
            ensure(blocks(reader) == (0, 1), "automatic revision cleared a constraint")
            if exit_kind != "publish":
                with tx(db):
                    db.execute("DELETE FROM queue WHERE n=2")
                    db.execute("INSERT INTO auto_enq_blocked VALUES(?,?,?)", main)
                    if exit_kind == "clear":
                        db.execute("DELETE FROM approval")
                ensure(blocks(reader) == (1, 1), "queue exit dropped a stop")
            with tx(db):
                publication(db)
            with closing(sqlite3.connect(path / "wal.db", isolation_level=None)) as r:
                ensure(blocks(r) == (0, 1), "publication reopened solo automatic entry")
                bad(lambda: enter(r, 3, automatic=True), ValueError)
                ensure(scalar(r, "SELECT high FROM counter") == 2, "failed entry allocated")
                r.execute("SAVEPOINT tentative")
                enter(r, 3)
                ensure(blocks(r) == (0, 0) and blocks(reader) == (0, 1), "uncommitted reset")
                r.execute("ROLLBACK TO tentative")
                r.execute("RELEASE tentative")
                ensure(blocks(r) == (0, 1), "lost constraint on rollback")
                with tx(r):
                    if reset == "solo":
                        enter(r, 3)
                        ensure(blocks(r) == (0, 0), "explicit solo admission stayed blocked")
                    else:
                        enter(r, 3, *fields)
                        ensure(blocks(r) == (0, 1), "renewed constraint became a solo grant")
                        landing(r)
                        ensure(blocks(r) == (0, 0), "landing kept the stop")
                    publication(r)
                    for invalid in constraints:
                        bad(lambda: enter(r, 4, *invalid, automatic=True), ValueError)
                    enter(r, 4, automatic=True)
                    ensure(blocks(reader) == (0, 1), "dirty read of renewed authority")
                ensure(blocks(reader) == (0, 0) and
                       all(blocks(reader, key) == (0, 1) for key in nearby),
                       "reset changed another Branch, Repository or Change")
                expected = [(4,)] if reset == "land" and fields[0] is not None else [(1,), (4,)]
                ensure(reader.execute("SELECT n FROM queue ORDER BY n").fetchall() == expected,
                       "incorrect parent removal or admission gap")
    print("PASS SQLite dependency, co-landing and combined stops across four exits, restart and two resets")


def check_retraction_rebuild():
    """Rebuild the two indices from immutable Trees at a later erasure cut.

    In one file two separated lines change independently. A later payload
    erasure can excuse a byte comparison during cold inverse verification.
    Release and dependency membership must stay independent of that result.
    """
    pre, bad_tree, tip = ("left", "back"), ("bad", "back"), ("bad", "R")
    inverse = (pre[0], tip[1])
    frame = 20

    def fold(c, lane, tree, last=tip, *, erased_at=None, extra=False, weakened=False):
        # The second path in the multi-path rollback is changed only by
        # the later landing. Its loss cannot be a clean selective inverse.
        full = tree == pre
        fix = tree == last  # The target and last Revision IDs are distinct.
        clean = not extra and (erased_at is None and tree == (pre[0], last[1])
                               or erased_at is not None and erased_at > frame)
        if not (full or clean or fix):
            raise ValueError("no form")
        c.execute("DELETE FROM landed WHERE lane=?", (lane,))
        c.executemany("INSERT INTO landed VALUES(?,?,?,?,?,1,1)", [
            (lane, "acme", "main", 11, "prior"),
            (lane, "acme", "main", 14, "bad"),
            (lane, "acme", "main", 17, "later"),
            (lane, "acme", "next", 17, "later"),
            (lane, "other", "main", 17, "later"),
        ])
        # A negative control alone reintroduces sensitivity to the byte test.
        drop_all = full and not fix and not (weakened and clean)
        c.execute("""
            UPDATE landed SET release_live=0,
              dep_live=CASE WHEN ord=14 OR ? THEN 0 ELSE dep_live END
            WHERE lane=? AND repo='acme' AND b='main' AND ord BETWEEN 14 AND 17
        """, (drop_all, lane))
        c.execute("INSERT INTO landed VALUES(?,'acme','main',20,'revert',1,1)", (lane,))

    def view(c, lane):
        return list(c.execute("""
            SELECT ch,release_live,dep_live FROM landed
            WHERE lane=? AND repo='acme' AND b='main' ORDER BY ord
        """, (lane,)))

    def expected(later):
        return [("prior", 1, 1), ("bad", 0, 0), ("later", 0, int(later)), ("revert", 1, 1)]

    with pair() as (db, reader, path):
        db.executescript("""
            CREATE TABLE landed(lane TEXT,repo TEXT,b TEXT,ord INTEGER,ch TEXT,
                release_live INTEGER NOT NULL CHECK(release_live IN (0,1)),
                dep_live INTEGER NOT NULL CHECK(dep_live IN (0,1)),
                PRIMARY KEY(lane,repo,b,ord)) STRICT;
            CREATE TABLE erasures(repo TEXT,ord INTEGER,member TEXT,
                PRIMARY KEY(repo,member)) STRICT;
        """)
        bad(lambda: fold(db, "invalid", bad_tree), ValueError)
        for t in (frame-1, frame):
            bad(lambda: fold(db, "invalid", inverse, erased_at=t), ValueError)
        ensure(not view(reader, "invalid"), "failed form wrote a suffix")
        cases = (("rollback", pre, tip, False), ("other-path", pre, tip, False),
                 ("inverse", inverse, tip, True), ("fix", tip, tip, True),
                 ("full-and-clean", pre, bad_tree, False), ("unchanged-tip", pre, pre, True))
        with tx(db):
            for name, tree, last, _ in cases:
                fold(db, name, tree, last, extra=name == "other-path")
        with tx(db):
            db.execute("INSERT INTO erasures VALUES('acme',21,'bad')")
            ensure(not scalar(reader, "SELECT count(*) FROM erasures"), "uncommitted erasure")
        with closing(sqlite3.connect(path / "wal.db", isolation_level=None)) as r:
            time = scalar(r, "SELECT ord FROM erasures WHERE (repo,member)=('acme','bad')")
            for name, tree, last, keep in cases:
                old = view(r, name)
                ensure(old == expected(keep), "wrong live suffix")
                with tx(r):
                    fold(r, "rebuilt", tree, last, erased_at=time, extra=name == "other-path")
                ensure(view(reader, "rebuilt") == old, "erasure changed branch membership")
            with tx(r):
                fold(r, "control", pre, erased_at=time, weakened=True)
            ensure(view(reader, "control") != view(reader, "rollback"), "insensitive control")
            ensure(not scalar(reader, """
                SELECT count(*) FROM landed WHERE (repo!='acme' OR b!='main')
                    AND (dep_live=0 OR release_live=0)
            """), "changed unrelated suffix")
    print("PASS SQLite stable Release and dependency membership across six retraction and erasure cuts")


def check_merge_conflict():
    """Observe the queue, tip and file availability at the same WAL cut.

    Entry keys denote complete TreeEntry identities. The `merged` column
    records the independent clean-merge result on available bytes. A null
    payload for a regular file requires a matching tombstone on cold replay.
    """
    with pair() as (db, reader, path):
        db.executescript("""
            CREATE TABLE live(id INTEGER PRIMARY KEY, rev INTEGER NOT NULL, tip INTEGER NOT NULL) STRICT;
            INSERT INTO live VALUES(5, 33, 44);
            CREATE TABLE file(path TEXT, role INTEGER CHECK(role BETWEEN 0 AND 2),
              entry INTEGER, mode INTEGER, payload BLOB, erased INTEGER CHECK(erased IN (0,1)),
              merged INTEGER NOT NULL, PRIMARY KEY(path,role)) STRICT;
            CREATE VIEW conflict AS
              SELECT b.path FROM file b JOIN file a USING(path) JOIN file t USING(path)
              WHERE (b.role,a.role,t.role)=(0,1,2) AND
                b.entry IS NOT a.entry AND b.entry IS NOT t.entry AND a.entry IS NOT t.entry AND
                CASE WHEN b.mode IS NULL OR a.mode IS NULL OR t.mode IS NULL OR
                          b.mode!=a.mode OR b.mode!=t.mode THEN 1
                     WHEN (b.payload IS NULL)!=b.erased OR (a.payload IS NULL)!=a.erased OR
                          (t.payload IS NULL)!=t.erased THEN 0
                     ELSE b.erased OR a.erased OR t.erased OR NOT b.merged END;
        """)

        def observed(c):
            return list(c.execute("SELECT path FROM conflict ORDER BY path"))

        # NULL mode represents entries for which line merging is forbidden.
        specs = {
            "conflict": ((1, 2, 4), (0, 0, 0), 0),
            "deletion": ((1, None, 3), (0, None, 0), 1),
            "chunked": ((1, 2, 3), (0, None, 0), 1),
            "mode": ((1, 2, 3), (0, 1, 0), 1),
            "one-sided": ((5, 5, 3), (0, 0, 0), 0),
            "identical": ((1, 2, 2), (0, 0, 0), 0),
            "clean": ((1, 2, 3), (0, 0, 0), 1),
        }
        blobs = {
            1: b"a\ngap\nb\n", 2: b"A\ngap\nb\n",
            3: b"a\ngap\nB\n", 4: b"x\ngap\nb\n", 5: b"",
        }

        def evict(c, key):
            return c.execute("""
                DELETE FROM live WHERE (id,rev,tip)=(?,?,?) AND EXISTS(SELECT 1 FROM conflict)
                RETURNING id
            """, key).fetchall()

        with tx(db):
            for p, (entries, modes, merged) in specs.items():
                for j, (entry, mode) in enumerate(zip(entries, modes, strict=True)):
                    raw = None if mode is None else blobs[entry]
                    db.execute("INSERT INTO file VALUES(?,?,?,?,?,0,?)", (p, j, entry, mode, raw, merged))
        active = [("chunked",), ("conflict",), ("deletion",), ("mode",)]
        ensure(observed(reader) == active, "live conflict set")
        with tx(db):
            db.execute("UPDATE file SET payload=NULL WHERE path='conflict' AND role<2")
            ensure(observed(db) == active[:1] + active[2:], "omission accepted as erasure")
            db.execute("UPDATE file SET erased=1 WHERE path='conflict' AND role<2")
            ensure(observed(db) == active, "two erased versions lost the conflict")
            db.execute("UPDATE file SET erased=1,payload=NULL WHERE path='clean' AND role=0")
            ensure(observed(reader) == active, "dirty read of redacted path")
            ensure(scalar(reader, """
                SELECT count(*) FROM file WHERE path='one-sided' AND length(payload)=0
            """) == 2, "lost empty bytes")
        with closing(sqlite3.connect(path / "wal.db", isolation_level=None)) as cold:
            ensure(observed(cold) == sorted([*active, ("clean",)]), "cold conflict set")
            with tx(cold):
                for key in ((4, 33, 44), (5, 32, 44), (5, 33, 43)):
                    ensure(not evict(cold, key), "stale eviction")
                ensure(evict(cold, (5, 33, 44)) == [(5,)], "live eviction")
                ensure(scalar(reader, "SELECT count(*) FROM live") == 1, "partial queue decision")
            ensure(not evict(db, (5, 33, 44)), "duplicate removal")
    print("PASS SQLite MergeConflict binds the admission and tip across two erased versions, empty bytes and chunks")
