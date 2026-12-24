"""Cross-domain SQLite experiments on disposable views of a single log.

Additional inputs (an affected set, historical pack membership and a durable
purge inventory) are candidate refinements. A passing SQL transaction does
not imply that their bytes exist in the current wire records.
"""

from contextlib import closing
from itertools import product
import sqlite3

from .sqlite_core import M, LEASE, tx, scalar, ensure, bad, pair


def check_ordinal_floor():
    with pair() as (db, reader, _):
        db.executescript(f"""
            CREATE TABLE prefix(n INTEGER PRIMARY KEY CHECK(n>=0 AND n<{M - 2})) STRICT;
            INSERT INTO prefix VALUES(0),(1);
            CREATE VIEW folded AS SELECT count(*) AS applied_log_len FROM prefix;
        """)
        reader.execute("BEGIN")
        ensure(scalar(reader, "SELECT applied_log_len FROM folded") == 2, "old length")
        db.execute("INSERT INTO prefix VALUES(2)")

        def fences(c, ordinal):
            return c.execute(
                """SELECT ?1>applied_log_len,?1>=applied_log_len,
                EXISTS(SELECT 1 FROM prefix WHERE n=?1) FROM folded""",
                (ordinal,),
            ).fetchone()

        ensure(fences(reader, 2) == (0, 1, 0), "first unseen ordinal")
        ensure(fences(db, 2) == (0, 0, 1), "missing applied ordinal")
        reader.execute("COMMIT")
        ensure(
            fences(reader, 2) == (0, 0, 1) and fences(reader, 3) == (0, 1, 0),
            "new prefix",
        )
        # A requested ordinal beyond a current, confirmed tip cannot be claimed as seen.
        ensure(fences(reader, 4) == (1, 1, 0), "future floor")
        # Compare the strict lease and a deliberately inclusive control. Include
        # the same-tick case and an earlier probe at the previous tick.
        results = []
        for start, loss in product((0, -1), (0, 499, 500)):
            for ack in (10499, 10500, 10501):
                cached, inclusive = db.execute(
                    "SELECT ?1-?2-?3<?4,?1-?2-?3<=?4", (ack, start, loss, LEASE)
                ).fetchone()
                ensure(bool(cached) == (ack - start - loss < 10000), "lease boundary")
                if ack >= 10500 and inclusive:
                    results.append((start, loss, ack))
                ensure(ack < 10500 or not cached, "unsafe extra tick")
        ensure(results == [(0, 500, 10500)], "exact drift case")
    print(
        "PASS SQLite cached length 2 versus observed ordinal 2, future floor and same-tick drain"
    )


def check_stack_limits():
    # One branch within a fresh Repository. The group test checks other branches.
    with pair() as (db, reader, root):
        db.executescript(f"""
            CREATE TABLE stack(serial INTEGER PRIMARY KEY CHECK(serial>0 AND serial<{M}),
                id INTEGER NOT NULL UNIQUE,parent INTEGER,
                state TEXT NOT NULL CHECK(state IN ('Queued','InReview','NeedsRepair'))) STRICT;
            CREATE VIEW closure AS
            WITH RECURSIVE d(id,child,depth) AS (
              SELECT parent,id,1 FROM stack WHERE state='Queued' AND parent IS NOT NULL
              UNION ALL
              SELECT s.parent,d.child,d.depth+1 FROM d JOIN stack s ON d.id=s.id
              WHERE s.parent IS NOT NULL AND s.state='Queued' AND d.depth<=64)
            SELECT * FROM d;
        """)

        def enqueue(serial, child, parent):
            with tx(db):
                ensure(
                    serial == scalar(db, "SELECT coalesce(max(serial),0)+1 FROM stack"),
                    "reused admission",
                )
                if parent is not None:
                    ensure(
                        scalar(
                            db,
                            "SELECT count(*) FROM stack WHERE id=? AND state='Queued'",
                            parent,
                        ),
                        "missing parent",
                    )
                db.execute(
                    "INSERT INTO stack VALUES(?,?,?,'Queued')", (serial, child, parent)
                )
                ensure(
                    not scalar(
                        db,
                        "SELECT EXISTS(SELECT 1 FROM closure WHERE child=? AND (depth>64 OR id=child))",
                        child,
                    ),
                    "stack cap",
                )

        def withdraw_or_evict(target, serial, *, failed=False):
            with tx(db):
                ensure(
                    db.execute(
                        "UPDATE stack SET state=? WHERE id=? AND serial=? AND state='Queued'",
                        ("NeedsRepair" if failed else "InReview", target, serial),
                    ).rowcount == 1,
                    "stale queue admission",
                )

        def counts(c):
            return dict(c.execute("SELECT state,count(*) FROM stack GROUP BY state"))

        for shape in ("chain", "wide"):
            db.execute("DELETE FROM stack")
            enqueue(1, 0, None)
            for i in range(1, 65):
                enqueue(i + 1, i, i - 1 if shape == "chain" else 0)
            if shape == "chain":
                bad(lambda: enqueue(66, 65, 64), RuntimeError)
                enqueue(66, 65, None)
            else:
                enqueue(66, 65, 0)
            ensure(counts(reader) == {"Queued": 66}, "cap scope")
            bad(lambda: withdraw_or_evict(0, 21, failed=True), RuntimeError)
            # A local exit cannot touch any dependent. A trigger on every
            # such write will abort an accidental physical cascade.
            db.execute("""CREATE TRIGGER blocked BEFORE UPDATE ON stack WHEN OLD.id<>0
                        BEGIN SELECT RAISE(ABORT,'collateral change'); END""")
            reader.execute("BEGIN")
            ensure(counts(reader) == {"Queued": 66}, "old snapshot")
            withdraw_or_evict(0, 1, failed=shape == "chain")
            ensure(counts(reader) == {"Queued": 66}, "transaction lost snapshot")
            reader.execute("COMMIT")
            db.execute("DROP TRIGGER blocked")
            result = "NeedsRepair" if shape == "chain" else "InReview"
            expected = {result: 1, "Queued": 65}
            ensure(counts(reader) == expected, "wrong collateral removal")
            descendants = scalar(reader, "SELECT count(*) FROM closure WHERE id=0")
            ensure(descendants == (64 if shape == "chain" else 65), "parent edge lost")
            with closing(sqlite3.connect(root / shape)) as restored:
                db.backup(restored)
                ensure(
                    counts(restored) == expected
                    and scalar(restored, "SELECT max(serial) FROM stack") == 66,
                    "restore lost admission",
                )
            bad(lambda: enqueue(65, 67, None), RuntimeError)
            bad(lambda: enqueue(68, 67, None), RuntimeError)
            bad(lambda: enqueue(67, 67, 0), RuntimeError)
    print(
        "PASS SQLite depth 64, fan-out 65, local exit, blocked descendants and stale admission"
    )


def check_qualification_cut():
    with pair() as (db, reader, _):
        db.executescript(f"""
            CREATE TABLE receipt(id INTEGER PRIMARY KEY,spec INTEGER,tree INTEGER,signer INTEGER,
                 mode INTEGER,gen INTEGER,settled INTEGER,scope INTEGER,env INTEGER) STRICT;
            CREATE TABLE enrolled(signer INTEGER PRIMARY KEY) STRICT;
            CREATE TABLE taint(repo_gen INTEGER CHECK(repo_gen>=0 AND repo_gen<{M}),
                       scope_gen INTEGER CHECK(scope_gen>=0 AND scope_gen<{M})) STRICT;
            CREATE TABLE negative(sid INTEGER PRIMARY KEY,spec INTEGER,tree INTEGER,diagnostic TEXT,signer INTEGER,class INTEGER,mode INTEGER) STRICT;
            CREATE TABLE config(spec INTEGER,env INTEGER,max_age INTEGER,PRIMARY KEY(spec,env)) STRICT;
            CREATE TABLE qual(spec INTEGER PRIMARY KEY,strict INTEGER,parity INTEGER,sid INTEGER,
                     pos INTEGER,neg INTEGER,needle TEXT) STRICT;
            INSERT INTO enrolled VALUES(7),(8),(9);
            INSERT INTO taint VALUES(0,0);
            INSERT INTO receipt VALUES(1,4,10,7,1,0,120,99,6),(2,4,10,8,0,0,121,88,6);
            INSERT INTO negative VALUES(3,4,11,'missing main.rs',9,0,1);
            INSERT INTO qual VALUES(4,1,2,3,10,11,'missing main');
            CREATE VIEW live AS SELECT n.spec,s.settled,c.max_age FROM qual q
                JOIN receipt s ON s.id=q.strict AND s.mode=1 AND s.tree=q.pos AND s.spec=q.spec
                JOIN receipt p ON p.id=q.parity AND p.mode=0 AND p.tree=q.pos AND p.spec=q.spec
                JOIN negative n ON n.sid=q.sid AND n.tree=q.neg AND n.spec=q.spec AND n.class=0
                    AND n.mode=1 AND n.tree!=q.pos AND length(q.needle)>0 AND instr(n.diagnostic,q.needle)>0
                JOIN enrolled a ON a.signer=s.signer JOIN enrolled b ON b.signer=p.signer
                JOIN enrolled d ON d.signer=n.signer
                JOIN config c ON c.spec=s.spec AND c.env=s.env JOIN taint t
                WHERE CASE WHEN t.scope_gen<{M}-t.repo_gen
                    THEN s.gen=t.repo_gen+t.scope_gen AND p.gen=t.repo_gen ELSE 0 END;
        """)

        def usable(c, t):
            return scalar(
                c,
                "SELECT EXISTS(SELECT 1 FROM live WHERE settled<=?1 AND ?1-settled<=max_age)",
                t,
            )

        ensure(not usable(reader, 130), "borrowed policy")
        db.execute("INSERT INTO config VALUES(4,6,10)")
        ensure(usable(reader, 130) and not usable(reader, 131), "inclusive age")
        for mutation in [
            *[f"DELETE FROM enrolled WHERE signer={i}" for i in (7, 8, 9)],
            "UPDATE negative SET class=1",
            "UPDATE negative SET mode=0",
            "UPDATE negative SET tree=10",
            "UPDATE qual SET needle='absent'",
            "UPDATE qual SET strict=2,parity=1",
            "UPDATE taint SET repo_gen=1",
            "UPDATE taint SET scope_gen=1",
            f"UPDATE taint SET repo_gen={M - 1},scope_gen=1",
            "UPDATE config SET env=8",
            "UPDATE receipt SET spec=0 WHERE id=2",
        ]:
            db.execute("BEGIN IMMEDIATE")
            db.execute(mutation)
            ensure(
                not usable(db, 130) and usable(reader, 130),
                "qualified cut not isolated",
            )
            db.execute("ROLLBACK")
        db.execute("BEGIN IMMEDIATE")
        db.execute("UPDATE negative SET tree=10")
        db.execute("UPDATE qual SET neg=10")
        ensure(
            not usable(db, 130) and usable(reader, 130), "negative equals transition"
        )
        db.execute("ROLLBACK")
        with tx(db):
            db.execute("DELETE FROM enrolled WHERE signer=9")
        ensure(not usable(reader, 130), "revoked negative signer")
    print(
        "PASS SQLite policy-owned receipt, inclusive age, three signer grants, taint and distinct strict negative control"
    )


def check_historical_roles():
    """A membership directory retains the original frame and entry of each role."""
    with pair() as (db, reader, root):
        db.executescript("""
          CREATE TABLE packs(k INTEGER PRIMARY KEY, birth INTEGER, slot INTEGER, death INTEGER,
            CHECK(birth < death OR death IS NULL)) STRICT;
          CREATE TABLE witness(k INTEGER, member INTEGER, kind INTEGER, PRIMARY KEY(k,member)) STRICT;
          CREATE TABLE survivors(k INTEGER, member INTEGER, kind INTEGER, PRIMARY KEY(k,member)) STRICT;
          CREATE TABLE tomb(member INTEGER PRIMARY KEY) STRICT;
          INSERT INTO packs VALUES(1,3,1,NULL),(2,4,0,NULL),(3,4,1,NULL);
          INSERT INTO witness VALUES(1,10,3),(2,20,3),(2,21,4),(3,10,4),(3,30,3);
          INSERT INTO survivors SELECT * FROM witness;
        """)

        def eligible(c, table, at=4, own=0):
            return list(
                c.execute(
                    f"""
                SELECT DISTINCT m.member,m.kind FROM {table} AS m JOIN packs USING(k)
                WHERE (birth<?1 OR (birth=?1 AND slot=?2))
                AND (death IS NULL OR death>=?1)
                AND (m.member IN tomb OR EXISTS(
                  SELECT 1 FROM survivors AS s WHERE s.member=m.member AND s.kind=m.kind))
                ORDER BY m.member,m.kind""",
                    (at, own),
                )
            )

        first = [(10, 3), (20, 3), (21, 4)]
        sibling = [(10, 3), (10, 4), (30, 3)]
        ensure(eligible(reader, "survivors") == first, "initial cut")
        ensure(eligible(reader, "survivors", own=1) == sibling, "sibling control")
        for ordinal, old, new in ((6, 2, 4), (9, 4, 5)):
            with tx(db):
                db.execute("UPDATE packs SET death=? WHERE k=?", (ordinal, old))
                db.execute("INSERT INTO packs VALUES(?,?,0,NULL)", (new, ordinal))
                if ordinal == 9:
                    db.execute("INSERT INTO tomb VALUES(21)")
                db.execute(
                    "INSERT INTO witness SELECT ?,member,kind FROM survivors WHERE k=? AND member NOT IN tomb",
                    (new, old),
                )
                db.execute("DELETE FROM survivors WHERE k=?", (old,))
                db.execute(
                    "INSERT INTO survivors SELECT * FROM witness WHERE k=?", (new,)
                )
                ensure(eligible(reader, "witness") == first, "non-atomic directory")
            ensure(
                eligible(reader, "survivors") == [(10, 3)],
                "a retired source must disappear",
            )
            ensure(
                eligible(reader, "witness") == first
                and eligible(reader, "witness", own=1) == sibling,
                "cross-slot borrowing",
            )
        with closing(sqlite3.connect(root / "wal.db", isolation_level=None)) as c:
            ensure(eligible(c, "witness") == first, "lost origin on restart")
            ensure(
                eligible(c, "witness", 5) == sorted(set(first + sibling)),
                "next cut cannot see prior slots",
            )
            ensure(
                eligible(c, "witness", 10) == [(10, 3), (10, 4), (20, 3), (30, 3)],
                "tombstone injected into a fresh cut",
            )
            c.execute("DELETE FROM witness WHERE k=2")
            ensure(
                eligible(c, "witness") == [(10, 3)],
                "a current copy or tombstone forged original eligibility",
            )
    print(
        "PASS SQLite historical roles, two rewrites, same digest in another slot, tombstone and missing directory"
    )


def check_purge_recovery():
    """Model object inventory and durable store records as external relations.

    The three addresses can have the same number. Presence and confirmation
    remain distinct across physical deletion and process loss.
    """
    with pair() as (db, reader, root):
        db.executescript("""
          CREATE TABLE inventory(class INTEGER CHECK(class BETWEEN 0 AND 2), k INTEGER, PRIMARY KEY(class,k)) STRICT;
          CREATE TABLE present(class INTEGER,k INTEGER,PRIMARY KEY(class,k)) STRICT;
          CREATE TABLE intent(class INTEGER,k INTEGER,PRIMARY KEY(class,k)) STRICT;
          CREATE TABLE done(class INTEGER,k INTEGER,outcome INTEGER CHECK(outcome IN(0,1)), PRIMARY KEY(class,k)) STRICT;
          CREATE TABLE pins(epoch INTEGER PRIMARY KEY) STRICT;
          INSERT INTO pins VALUES (6),(7);
          INSERT INTO inventory VALUES (0,1),(1,1),(2,1);
          INSERT INTO present VALUES (0,2),(1,2),(2,2);
          CREATE VIEW pending AS SELECT * FROM inventory EXCEPT SELECT class,k FROM done;
          CREATE VIEW leaked AS SELECT * FROM inventory INTERSECT SELECT * FROM present;
        """)
        start = """INSERT OR IGNORE INTO intent SELECT * FROM inventory
                   WHERE class=? AND NOT EXISTS(SELECT 1 FROM pins WHERE epoch<7)"""
        purge = """DELETE FROM present WHERE class=? AND (class,k) IN
                   (SELECT class,k FROM intent)"""
        finish = """INSERT INTO done SELECT class,k,?2 FROM pending
                    WHERE class=?1 AND (class,k) IN (SELECT * FROM intent)
                    AND (class,k) NOT IN (SELECT * FROM present)"""
        db.execute("INSERT INTO present SELECT * FROM inventory")
        ensure(db.execute(start, (0,)).rowcount == 0, "intent before drain")
        ensure(db.execute(purge, (0,)).rowcount == 0, "delete before intent")
        db.execute("DELETE FROM pins WHERE epoch=6")
        db.execute(start, (0,))
        ensure(db.execute(finish, (0, 1)).rowcount == 0, "false absence")
        db.execute(purge, (0,))
        bad(lambda: db.execute(finish, (0, 2)))
        # Every class can independently crash before intent, before deletion,
        # between deletion and confirmation, or after confirmation.
        for phases in product(range(4), repeat=3):
            with tx(db):
                db.execute("DELETE FROM done")
                db.execute("DELETE FROM intent")
                db.execute("INSERT OR IGNORE INTO present SELECT * FROM inventory")
                for i, stage in enumerate(phases):
                    if stage >= 1:
                        db.execute(start, (i,))
                    if stage >= 2:
                        db.execute(purge, (i,))
                    if stage >= 3:
                        db.execute(finish, (i, 0))
            with closing(sqlite3.connect(root / "wal.db", isolation_level=None)) as c:
                ensure(
                    scalar(c, "SELECT count(*) FROM pending") == 3 - phases.count(3),
                    "unconfirmed deletion acknowledged",
                )
                ensure(
                    scalar(c, "SELECT count(*) FROM leaked")
                    == sum(s < 2 for s in phases),
                    "wrong physical state",
                )
                with tx(c):
                    for i in range(3):
                        c.execute(start, (i,))
                        observed = c.execute(purge, (i,)).rowcount
                        c.execute(finish, (i, 1 - observed))
                ensure(
                    list(c.execute("SELECT outcome FROM done ORDER BY class"))
                    == [(int(s == 2),) for s in phases],
                    "restart outcome",
                )
                ensure(
                    not scalar(reader, "SELECT count(*) FROM pending")
                    and not scalar(reader, "SELECT count(*) FROM leaked")
                    and scalar(reader, "SELECT count(*) FROM present WHERE k=2") == 3,
                    "partial purge or wrong target",
                )
    print(
        "PASS SQLite 64 purge restart cuts, reader drain, distinct pack/checkpoint/cache and durable confirmation"
    )


EXTRA_CHECKS = (
    check_ordinal_floor,
    check_stack_limits,
    check_qualification_cut,
    check_historical_roles,
    check_purge_recovery,
)
