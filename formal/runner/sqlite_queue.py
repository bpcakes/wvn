"""Repository-local queue projections and the separate authority to land.

The SQL tests operate on authenticated fields. The signed probes in
queue_exit_vectors and the Lean cohort evaluator cover the binding bytes.
"""

from contextlib import closing
from itertools import permutations
import sqlite3

from .sqlite_core import M, bad, ensure, pair, scalar, tx


# A and X form one group. Y depends on A and has its own partner V.
# X and V share a Branch. Removing X must leave all three other rows.
ROWS = (
    ("acme", "main", "A", 1, "a1", None, "g1", 2),
    ("payroll", "main", "X", 1, "x1", None, "g1", 2),
    ("acme", "main", "Y", 2, "y1", "A", "g2", 2),
    ("payroll", "main", "V", 2, "v1", None, "g2", 2),
    ("web", "main", "S", 1, "s1", None, None, None),
    ("tools", "next", "A", 1, "a1", None, None, None),
)
ENQUEUE = "INSERT INTO queue VALUES(?,?,?,?,?,?,?,?)"


def queues(c, scope=None, *, seed=True):
    c.executescript(f"""
        CREATE TABLE queue(repo TEXT,branch TEXT,c TEXT,n INTEGER NOT NULL
            CHECK(n>0 AND n<{M}),rev TEXT NOT NULL,parent TEXT,g TEXT,width INTEGER,
            CHECK((g IS NULL AND width IS NULL) OR
                 (g IS NOT NULL AND width IS NOT NULL AND width BETWEEN 2 AND 16)),
            PRIMARY KEY(repo,branch,c), UNIQUE(repo,c), UNIQUE(repo,n), UNIQUE(repo,g)) STRICT;
        CREATE TABLE counter(repo TEXT PRIMARY KEY,high INTEGER NOT NULL) STRICT;
        CREATE TABLE spent(g TEXT PRIMARY KEY) STRICT;
        CREATE TABLE approval(repo TEXT,c TEXT,PRIMARY KEY(repo,c)) STRICT;
        CREATE TRIGGER monotone BEFORE INSERT ON queue
        WHEN NEW.n<>coalesce((SELECT high FROM counter WHERE repo=NEW.repo),0)+1
          OR NEW.g IN (SELECT g FROM spent)
        BEGIN SELECT RAISE(ABORT,'stale admission or group'); END;
        CREATE TRIGGER allocate AFTER INSERT ON queue
        BEGIN INSERT INTO counter VALUES(NEW.repo,NEW.n)
          ON CONFLICT(repo) DO UPDATE SET high=excluded.high; END;
    """)
    if seed:
        c.executemany(ENQUEUE, [x for x in ROWS if scope in (None, x[0])])
        c.execute("INSERT INTO approval SELECT repo,c FROM queue")


def snapshot(c, scope=None):
    return tuple(
        sorted(row for row in c.execute("SELECT * FROM " + table)
               if scope in (None, row[0]))
        for table in ("queue", "counter", "approval")
    )


def remove(c, row, why, *, writer=False):
    repo, branch, change, admission = row[:4]
    if why == "withdraw" and writer:
        raise ValueError("caller required")
    if why == "clear":
        c.execute("DELETE FROM approval WHERE (repo,c)=(?,?)", (repo, change))
    changed = c.execute(
        "DELETE FROM queue WHERE (repo,branch,c,n)=(?,?,?,?)",
        (repo, branch, change, admission),
    ).rowcount
    if not changed:
        raise ValueError("stale admission")


def check_group_projection():
    """Compare four single-Repository views with the same full cut."""
    scopes = {x[0] for x in ROWS}
    with pair() as (db, reader, path):
        queues(db)
        before = snapshot(reader)
        bad(lambda: remove(db, ROWS[1], "withdraw", writer=True), ValueError)
        for why in ("evict", "withdraw", "abandon", "clear", "publish"):
            for row in ROWS[:2]:
                db.execute("SAVEPOINT offer")
                remove(db, row, why)
                ensure(snapshot(db)[0] == sorted(set(ROWS) - {row}), "nonlocal queue change")
                ensure(snapshot(reader) == before, "uncommitted admission visible")
                for repo in scopes:
                    with closing(sqlite3.connect(":memory:")) as partial:
                        queues(partial, repo)
                        if row[0] == repo:
                            remove(partial, row, why)
                        ensure(snapshot(partial) == snapshot(db, repo), "filter disagreement")
                db.execute("ROLLBACK TO offer")
                db.execute("RELEASE offer")
                ensure(snapshot(reader) == before, "lost queue on rollback")

        # Parent and child can withdraw independently in either order.
        for order in permutations((ROWS[0], ROWS[2])):
            db.execute("SAVEPOINT two")
            for row in order:
                remove(db, row, "withdraw")
            ensure(snapshot(db)[0] == sorted(set(ROWS)-set(order)), "parent withdrawal")
            db.execute("ROLLBACK TO two")
            db.execute("RELEASE two")
        with tx(db):
            remove(db, ROWS[1], "evict", writer=True)
        with closing(sqlite3.connect(path / "wal.db")) as reopened:
            ensure(snapshot(reopened)[0] == sorted(set(ROWS)-{ROWS[1]}), "restart after exit")
        bad(lambda: db.execute(ENQUEUE, ROWS[1]))
        x = (*ROWS[1][:3], 3, *ROWS[1][4:])
        with tx(db):
            db.execute(ENQUEUE, x)
        bad(lambda: remove(db, ROWS[1], "evict"), ValueError)
        ensure(snapshot(reader)[0] == sorted((set(ROWS)-{ROWS[1]}) | {x}), "late failure")
    print("PASS SQLite five local exits, four filtered views, two withdrawal orders, restart and stale admission")


def reserved(db, slots):
    """The two QueueAdmissionFence predicates on the same frozen SQL view.

    A row identifies one local mutation or one landed Change. Other
    PS-MUT-00 predicates are checked separately in FrameSelectors.
    """
    values = ",".join(["(?,?,?,?,?)"] * len(slots))
    return bool(scalar(db, f"""
        WITH offers(op,repo,branch,c,g) AS (VALUES {values}),
        owners AS (
            SELECT repo FROM offers
            GROUP BY repo HAVING sum(op='enter')>0 AND count(*)>1
        ),
        consumed AS (
            SELECT q.g FROM queue q JOIN offers o USING(repo,branch,c)
            WHERE o.op='land' AND q.g IS NOT NULL
        )
        SELECT EXISTS(SELECT 1 FROM owners)
            OR EXISTS(SELECT 1 FROM offers JOIN consumed USING(g) WHERE op='enter')
    """, *(field for slot in slots for field in slot)))


def check_queue_fence():
    """Both orders, before any mutation. A group can be consumed elsewhere."""
    def slot(kind, row):
        return (kind, *row[:3], row[6] if kind == "enter" else None)

    with pair() as (db, reader, _):
        queues(db)
        before = snapshot(reader)
        same = ("enter", "payroll", "next", "B", None)
        foreign = ("enter", "web", "next", "B", None)
        for action in ("enter", "publish", "abandon", "clear", "withdraw", "evict", "land"):
            sibling = slot(action, ROWS[1])
            for incoming, blocked in ((same, True), (foreign, False)):
                for order in permutations((incoming, sibling)):
                    ensure(reserved(db, order) == blocked, "RepoQueueSeq at pre-frame cut")
            if action != "enter":
                for order in permutations((sibling, slot("withdraw", ROWS[3]))):
                    ensure(not reserved(db, order), "two readers of RepoQueueSeq")
        for group in ("g1", "g2", None):
            incoming = (*foreign[:4], group)
            for order in permutations((incoming, slot("land", ROWS[0]), slot("land", ROWS[1]))):
                ensure(reserved(db, order) == (group == "g1"), "global group consumption")
        ensure(snapshot(reader) == before == snapshot(db), "preflight mutated state")
    print("PASS SQLite RepoQueueSeq across seven mutations, shared reads and all six group-consumption orders")


def check_group_reservation():
    """Exercise the old serial ambiguity as a negative control."""
    row = ("payroll", "next", "B", 3, "b1", None, "g1", 2)
    for scope in (None, "payroll"):
        with pair() as (db, reader, _):
            queues(db, scope)
            original = snapshot(reader)
            for reserve in (False, True):
                verdicts = []
                for order in permutations(("leave", "enter")):
                    db.execute("SAVEPOINT batch")
                    try:
                        proposals = {
                            "leave": ("withdraw", *ROWS[1][:3], None),
                            "enter": ("enter", *row[:3], row[6]),
                        }
                        if reserve and reserved(db, [proposals[key] for key in order]):
                            raise sqlite3.IntegrityError("RepoQueueSeq")
                        for op in order:
                            if op == "enter":
                                db.execute(ENQUEUE, row)
                            else:
                                remove(db, ROWS[1], "withdraw")
                        verdicts.append(True)
                    except sqlite3.IntegrityError:
                        verdicts.append(False)
                    finally:
                        db.execute("ROLLBACK TO batch")
                        db.execute("RELEASE batch")
                    ensure(snapshot(reader) == original == snapshot(db), "partial membership change")
                ensure(verdicts == [not reserve, False], "serial or preflight result")
            with tx(db):
                remove(db, ROWS[1], "withdraw")
            with tx(db):
                db.execute(ENQUEUE, row)
            ensure(row in snapshot(reader)[0], "fresh frame after withdrawal")
    print("PASS SQLite S03 group transfer fenced in both orders, next frame accepted")


def check_dependency_reservation():
    """Touch each lookup, including the first absent ancestor."""
    def path(db):
        rows = db.execute("""
            WITH RECURSIVE chain(name, depth) AS (
                VALUES('C',1)
                UNION ALL
                SELECT q.parent, t.depth+1 FROM chain AS t
                JOIN queue AS q ON (q.repo,q.branch,q.c)=('payroll','main',t.name)
                WHERE q.parent IS NOT NULL AND t.depth < 64
            )
            SELECT name FROM chain ORDER BY depth
        """)
        return [r[0] for r in rows]

    def admit(db):
        if "X" in path(db):
            raise ValueError("dependency cycle")
        db.execute(ENQUEUE, ("payroll", "main", "X", 4, "x", "C", None, None))

    for scope in (None, "payroll"):
        with pair() as (db, reader, _):
            queues(db, scope, seed=False)
            # X is the missing ancestor at this cut. B and C stay put.
            chain = [("payroll", "main", c, i, c.lower(), p, None, None)
                     for i, (c, p) in enumerate((("X", None), ("B", "X"), ("C", "B")), 1)]
            with tx(db):
                db.executemany(ENQUEUE, chain)
                if scope is None:
                    db.execute(ENQUEUE, ("acme", "main", "B", 1, "b", "C", None, None))
                db.execute("INSERT INTO approval VALUES('payroll','B')")
                remove(db, chain[0], "withdraw")
            original = snapshot(reader)
            ensure(path(reader) == ["C", "B", "X"], "pre-frame chain")
            for reserve in (False, True):
                verdicts = []
                for order in permutations(("clear", "retry")):
                    db.execute("SAVEPOINT batch")
                    try:
                        proposals = {
                            "retry": ("enter", "payroll", "main", "X", None),
                            "clear": ("clear", *chain[1][:3], None),
                        }
                        if reserve and reserved(db, [proposals[key] for key in order]):
                            raise ValueError("RepoQueueSeq")
                        for op in order:
                            if op == "retry":
                                admit(db)
                            else:
                                remove(db, chain[1], "clear")
                        verdicts.append(True)
                    except ValueError:
                        verdicts.append(False)
                    finally:
                        db.execute("ROLLBACK TO batch")
                        db.execute("RELEASE batch")
                    ensure(snapshot(reader) == original == snapshot(db), "dependency rollback")
                ensure(verdicts == [not reserve, False], "ancestor reservation")
            with tx(db):
                remove(db, chain[1], "clear")
            ensure(path(reader) == ["C", "B"], "first absent ancestor")
            with tx(db):
                admit(db)
            ensure(scalar(reader, "SELECT high FROM counter WHERE repo='payroll'") == 4,
                   "split re-enqueue")
    print("PASS SQLite S03 indirect dependency walk fenced in both orders, split frames")


def check_group_authority():
    """Witnesses bind exact positions. Revision changes require the live row."""
    with pair() as (db, reader, _):
        queues(db)
        db.executescript("""
            CREATE TABLE committed(repo TEXT,branch TEXT,c TEXT,PRIMARY KEY(repo,branch,c)) STRICT;
            CREATE TABLE offered(repo TEXT PRIMARY KEY,branch TEXT,c TEXT,rev TEXT,landing TEXT) STRICT;
            INSERT INTO committed SELECT repo,branch,c FROM queue WHERE g='g1';
            INSERT INTO offered SELECT repo,branch,c,rev,'L' FROM queue WHERE g='g1';
        """)

        def eligible(c):
            return bool(scalar(c, """
                SELECT (SELECT count(*) FROM offered)=2
                    AND (SELECT count(DISTINCT landing) FROM offered)=1
                    AND NOT EXISTS(SELECT * FROM committed EXCEPT SELECT repo,branch,c FROM offered)
                    AND NOT EXISTS(SELECT * FROM spent WHERE g='g1')
                    AND (SELECT count(*) FROM offered o JOIN queue q USING(repo,branch,c,rev)
                         JOIN approval a USING(repo,c) WHERE q.g='g1' AND q.width=2)=2
            """))

        ensure(eligible(reader), "complete roster")
        for mutation in (
            "DELETE FROM offered WHERE repo='payroll'",
            "UPDATE offered SET landing='other' WHERE repo='payroll'",
            "UPDATE offered SET c='V',rev='v1' WHERE repo='payroll'",
            "UPDATE offered SET branch='next' WHERE repo='acme'",
            "UPDATE queue SET width=3 WHERE repo='acme' AND c='A'",
            "DELETE FROM approval WHERE repo='acme' AND c='A'",
        ):
            db.execute("SAVEPOINT wrong")
            db.execute(mutation)
            ensure(not eligible(db), "invalid group admitted")
            db.execute("ROLLBACK TO wrong")
            db.execute("RELEASE wrong")
        with tx(db):
            remove(db, ROWS[1], "withdraw")
        ensure(not eligible(reader) and ("payroll", "X") in snapshot(reader)[2],
               "approval alone conferred autonomous authority")
        with tx(db):
            db.execute(ENQUEUE, (*ROWS[1][:3], 3, *ROWS[1][4:]))
            db.execute("UPDATE queue SET rev='x2' WHERE repo='payroll' AND c='X' AND rev='x1'")
        ensure(not eligible(reader), "old head after automatic revision")
        with tx(db):
            db.execute("UPDATE offered SET rev='x2' WHERE repo='payroll'")
        ensure(eligible(reader), "current head")
        with tx(db):
            db.execute("DELETE FROM queue WHERE g='g1'")
            db.execute("INSERT INTO spent VALUES('g1')")
            ensure(eligible(reader), "partial group commit")
        ensure(not eligible(reader), "group reuse")
        bad(lambda: db.execute(ENQUEUE, (*ROWS[1][:3], 4, *ROWS[1][4:])))
    print("PASS SQLite group roster, local authority, automatic head advance and spent groups")


def check_approval_cut():
    """An earlier logged approval proves time of signing only at its bound target."""
    with pair() as (db, reader, path):
        db.executescript("""
        CREATE TABLE cleared(repo TEXT,c TEXT,n INTEGER,t INTEGER,PRIMARY KEY(repo,c)) STRICT;
        CREATE TABLE approvals(repo TEXT,c TEXT,branch TEXT,rev TEXT,issued INTEGER,at_slot INTEGER,
           valid_from INTEGER,expiry INTEGER,PRIMARY KEY(repo,c,branch,at_slot)) STRICT;
        CREATE TABLE live(repo TEXT,c TEXT,branch TEXT,PRIMARY KEY(repo,c,branch)) STRICT;
        CREATE TABLE policies(repo TEXT,branch TEXT,ordinal INTEGER,target TEXT,role INTEGER,
           PRIMARY KEY(repo,branch,ordinal,target)) STRICT;
        CREATE TABLE selection(repo TEXT PRIMARY KEY,branch TEXT NOT NULL) STRICT;
        CREATE VIEW protects AS
          SELECT * FROM policies p WHERE p.branch=coalesce(
            (SELECT s.branch FROM selection s WHERE s.repo=p.repo),
            (SELECT first.branch FROM policies first WHERE first.repo=p.repo
             ORDER BY first.ordinal LIMIT 1)) AND NOT EXISTS(SELECT 1 FROM policies n
            WHERE (p.repo,p.branch)=(n.repo,n.branch) AND p.ordinal<n.ordinal);
        INSERT INTO approvals VALUES('a','c','main','r1',110,4,100,130);
        INSERT INTO approvals VALUES('b','c','main','r1',110,4,100,130);
        INSERT INTO live VALUES('a','c','main'),('a','c','beta'),('b','c','main');
        INSERT INTO policies VALUES('a','main',4,'beta',3),('a','staging',5,'beta',4),('b','main',4,'beta',5);
        """)

        def permitted(
            conn,
            repo="a",
            branch="main",
            now=140,
            n=6,
            signed=110,
            logged=4,
            valid=True,
        ):
            return scalar(
                conn,
                """
                SELECT EXISTS(SELECT 1 FROM approvals a LEFT JOIN cleared c USING(repo,c)
                WHERE a.repo=? AND a.branch=? AND a.rev='r1' AND a.issued=? AND a.at_slot=?
                  AND a.at_slot>coalesce(c.n,-1) AND a.issued>coalesce(c.t,0) AND a.at_slot<?
                  AND a.valid_from<=a.issued AND a.issued<a.expiry AND a.issued<=? AND ?=1)
            """,
                repo,
                branch,
                signed,
                logged,
                n,
                now,
                valid,
            )

        ensure(
            permitted(reader)
            and not permitted(reader, branch="beta")
            and not permitted(reader, valid=False),
            "approval target or live revocation",
        )

        def blocks(conn):
            return set(
                conn.execute(
                    "SELECT role FROM protects WHERE repo='a' AND target='beta'"
                )
            )

        ensure(blocks(reader) == {(3,)}, "active protecting policy")
        with tx(db):
            db.execute("INSERT INTO cleared VALUES('a','c',6,140)")
            db.execute("DELETE FROM live WHERE repo='a' AND c='c'")
            db.execute("INSERT INTO policies VALUES('a','main',6,'main',0)")
            ensure(
                permitted(reader) and blocks(reader) == {(3,)},
                "partly applied withdrawal",
            )
        ensure(
            not permitted(reader, n=7) and permitted(reader, repo="b", n=7),
            "scope of withdrawal",
        )
        ensure(
            not blocks(reader)
            and scalar(reader, "SELECT count(*) FROM live") == 1,
            "superseded policy or stale branch",
        )
        def move(branch, admin):
            if not admin or not scalar(db,
                "SELECT count(*) FROM policies WHERE repo='a' AND branch=?", branch):
                raise ValueError("primary selection denied")
            db.execute("INSERT OR REPLACE INTO selection VALUES('a',?)", (branch,))

        bad(lambda: move("unlanded", True), ValueError)
        bad(lambda: move("staging", False), ValueError)
        with tx(db):
            move("staging", True)
            ensure(not blocks(reader), "uncommitted primary branch")
        ensure(blocks(reader) == {(4,)}, "explicit primary selection")
        with tx(db):
            db.execute("INSERT INTO policies VALUES('a','staging',7,'beta',1)")
        with closing(sqlite3.connect(path / "wal.db")) as restarted:
            ensure(blocks(restarted) == {(1,)}, "primary policy advancement")
        with tx(db):
            move("main", True)
        ensure(not blocks(reader), "old primary still governs")
        for slot, t, ok in (
            (5, 141, False),
            (6, 141, False),
            (7, 140, False),
            (8, 141, True),
            (9, 150, False),
        ):
            db.execute(
                "INSERT INTO approvals VALUES('a','c','main','r1',?,?,100,150)",
                (t, slot),
            )
            with closing(sqlite3.connect(path / "wal.db")) as restarted:
                ensure(
                    bool(permitted(restarted, n=10, now=170, signed=t, logged=slot))
                    == ok,
                    "ordinal, signed time or expiry",
                )
    print(
        "PASS SQLite branch-bound approvals, withdrawal, expiry, primary branch policy and live revocation"
    )



def check_enqueue_policy():
    """Only a verified BootstrapPolicy gets the implicit branch fallback.

    In a verified candidate row NULL denotes BootstrapPolicy. An absent
    candidate is unknown. A missing branch tip has a bootstrap base.
    """
    for full in (True, False):
        with pair() as (db, reader, path):
            queues(db, seed=False)
            db.executescript("""
                CREATE TABLE candidates(repo TEXT, c TEXT, rev TEXT, policy TEXT,
                    PRIMARY KEY(repo,c,rev)) STRICT;
                CREATE TABLE active(repo TEXT, branch TEXT, policy TEXT,
                    PRIMARY KEY(repo,branch)) STRICT;
                CREATE TABLE configured(repo TEXT, policy TEXT, branch TEXT,
                    PRIMARY KEY(repo,policy,branch)) STRICT;
                INSERT INTO candidates VALUES ('acme','A','a1','compiled'), ('acme','B','b1',NULL);
                INSERT INTO configured VALUES ('acme','compiled','main');
                CREATE TRIGGER branch_guard BEFORE INSERT ON queue
                WHEN NOT EXISTS (
                    SELECT 1 FROM candidates AS c
                    WHERE (c.repo,c.c,c.rev)=(NEW.repo,NEW.c,NEW.rev)
                    AND (c.policy IS NULL OR EXISTS (
                        SELECT 1 FROM configured AS p
                        WHERE (p.repo,p.policy,p.branch)=(c.repo,c.policy,NEW.branch))))
                OR EXISTS (
                    SELECT 1 FROM active AS a
                    WHERE (a.repo,a.branch)=(NEW.repo,NEW.branch) AND a.policy IS NOT NULL
                    AND NOT EXISTS (
                        SELECT 1 FROM configured AS p
                        WHERE (p.repo,p.policy,p.branch)=(a.repo,a.policy,a.branch)))
                BEGIN SELECT RAISE(ABORT,'missing policy branch'); END;
            """)
            if full:
                # The same labels in a partner's projection confer no local permission.
                db.execute("INSERT INTO configured VALUES('payroll','compiled','next')")

            def admit(branch, change, rev, n):
                db.execute(ENQUEUE, ("acme", branch, change, n, rev, None, None, None))

            before = snapshot(reader)
            with tx(db):
                bad(lambda: admit("next", "A", "a1", 1))
                bad(lambda: admit("main", "A", "other", 1))
                ensure(snapshot(db) == before, "rejected Enqueue consumed an admission")
                admit("main", "A", "a1", 1)
                ensure(snapshot(reader) == before, "reader saw partial admission")
            with tx(db):
                # A corrupt active projection must fail closed even when
                # the incoming candidate has the bootstrap exception.
                db.execute("SAVEPOINT missing_rule")
                db.execute("INSERT INTO active VALUES('acme','next','compiled')")
                bad(lambda: admit("next", "B", "b1", 2))
                ensure(scalar(db, "SELECT high FROM counter") == 1, "failed active policy")
                db.execute("ROLLBACK TO missing_rule")
                db.execute("RELEASE missing_rule")
                admit("next", "B", "b1", 2)
            with closing(sqlite3.connect(path / "wal.db")) as restarted:
                ensure(snapshot(restarted) == snapshot(reader), "unstable queue on restart")
                ensure(snapshot(restarted)[1] == [("acme", 2)], "incorrect admission high water")
    print("PASS SQLite active and candidate policy branches, bootstrap, rejected allocation and restart")


def check_branch_admission():
    """The live key excludes the Branch. A withdrawal releases it at commit."""
    original = ROWS[0]
    moved = ("acme", "next", "A", 3, "a1", None, None, None)
    for scope in (None, "acme"):
        with pair() as (db, reader, path):
            queues(db, scope)
            before = snapshot(reader)
            # A different Repository can already have its own Change A.
            if scope is None:
                ensure(ROWS[5] in before[0], "Repository isolation")
            for branch in ("main", "next"):
                retry = (moved[0], branch, *moved[2:])
                bad(lambda: db.execute(ENQUEUE, retry))
                ensure(snapshot(db) == before == snapshot(reader), "active admission replaced")

            with tx(db):
                remove(db, original, "withdraw")
                ensure(snapshot(reader) == before, "uncommitted withdrawal visible")
            after = snapshot(reader)
            ensure(after[0] == sorted(set(before[0]) - {original}), "wrong admission removed")
            ensure(after[1:] == before[1:], "approval or high water lost on withdrawal")
            with closing(sqlite3.connect(path / "wal.db")) as restarted:
                ensure(snapshot(restarted) == after, "withdrawal lost on restart")
                with tx(restarted):
                    restarted.execute(ENQUEUE, moved)
                rows, counts, votes = snapshot(reader)
                ensure(rows == sorted([*after[0], moved]), "branch move did not commit")
                ensure(dict(counts)["acme"] == 3 and votes == before[2], "allocation or votes")
    print("PASS SQLite one active Change per Repository, two branches, withdrawal and restart")
