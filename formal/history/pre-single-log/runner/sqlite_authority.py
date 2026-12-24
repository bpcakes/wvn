"""Cross-entry control, Repository and recovery decision experiments."""
from contextlib import closing
import sqlite3

from . import protocol_vectors as v
from .sqlite_wave1 import ensure, pair
from .wire import encode, decode


def check_control_history():
    """Global selectors span enrollment kinds. Last-admin safety needs the post-frame view."""
    with pair() as (db, observer, root):
        db.executescript("""
            CREATE TABLE ids(name TEXT PRIMARY KEY, category TEXT) STRICT;
            CREATE TABLE keys(pk BLOB PRIMARY KEY CHECK(length(pk)=32), owner TEXT UNIQUE) STRICT;
            CREATE TABLE roles(actor TEXT, role INTEGER CHECK(role BETWEEN 0 AND 5),
                               PRIMARY KEY(actor,role)) STRICT;
            CREATE TABLE denied(actor TEXT PRIMARY KEY) STRICT;
            CREATE VIEW live AS SELECT actor FROM roles JOIN ids ON name=actor JOIN keys ON owner=actor
                WHERE role=0 AND category='root' AND actor NOT IN denied;
            CREATE TABLE head(n INTEGER); INSERT INTO head VALUES (0);
        """)

        def spend(name, kind, key):
            db.execute("INSERT INTO ids VALUES(?,?)", (name, kind))
            if key is not None:
                db.execute("INSERT INTO keys VALUES(?,?)", (key, name))

        genesis = v.auxiliary()[0][0]
        _, shard, n, prev, _, _, entries = decode(genesis)
        (tag, (actor, kind, auth, issuer, pub)), = entries
        ensure((shard, n, prev, tag, kind) == ([0, []], 0, None, 0, 0), "Expected actual bootstrap")
        db.execute("BEGIN IMMEDIATE")
        spend(actor, "root", auth)
        spend(issuer, "issuer", pub)
        db.execute("INSERT INTO roles VALUES(?,0)", (actor,))
        db.execute("UPDATE head SET n=1")
        ensure(observer.execute("SELECT COUNT(*) FROM live").fetchone() == (0,), "Genesis leaked")
        db.execute("COMMIT")
        ensure(observer.execute("SELECT actor FROM live").fetchall() == [(actor,)], "Missing root")
        db.execute("BEGIN IMMEDIATE")
        spend("ds", "repository", None)
        spend("second", "root", v.HASH)
        db.execute("INSERT INTO roles VALUES('second',0)")
        db.execute("UPDATE head SET n=4")
        db.execute("COMMIT")
        with closing(sqlite3.connect(root / "cut.db")) as cut:
            db.backup(cut)
        for records in (
            [("runner", "runner", pub)], [("runner", "runner", auth)], [("ds", "issuer", bytes(32))],
            [("new", "root", bytes(32)), ("new", "issuer", v.SIG[:32])],
            [("new", "issuer", bytes(32)), ("x", "runner", bytes(32))],
        ):
            db.execute("BEGIN IMMEDIATE")
            try:
                for record in records:
                    spend(*record)
            except sqlite3.IntegrityError:
                db.execute("ROLLBACK")
            else:
                raise RuntimeError("Cross-kind identity reuse admitted")
            ensure(db.execute("SELECT COUNT(*) FROM ids").fetchone() == (4,), "Partial history")
        live = "SELECT actor FROM live ORDER BY actor"
        admins = observer.execute(live).fetchall()
        ensure(len(admins) == 2, "Need two administrators")
        for a, in admins:
            ensure(db.execute("SELECT count(*) FROM live WHERE actor<>?", (a,)).fetchone() == (1,),
                   "Individual removal would fail")
        db.execute("BEGIN IMMEDIATE")
        db.execute("DELETE FROM roles WHERE role=0")
        ensure(db.execute(live).fetchall() == [] and observer.execute(live).fetchall() == admins,
               "Expected vacuous survivor set only inside group")
        db.execute("ROLLBACK")
        db.execute("BEGIN IMMEDIATE")
        db.execute("DELETE FROM roles WHERE actor='second'")
        db.execute("INSERT INTO denied VALUES ('second')")
        ensure(db.execute(live).fetchall() == [(actor,)], "Wrong surviving root")
        db.execute("COMMIT")
        ensure(db.execute("INSERT OR IGNORE INTO keys VALUES(?,?)", (v.HASH, "later")).rowcount == 0,
               "Spent key recycled")
        with closing(sqlite3.connect(root / "cut.db")) as cut:
            cut.backup(db)
        ensure(observer.execute("SELECT COUNT(*) FROM ids").fetchone() == (4,), "Lost pre-cut identities")
    print("PASS SQLite actual GenesisBootstrap, cross-kind history, simultaneous self-removal and survivor guard")


def check_shared_request_keys():
    """Replay one canonical mixed frame, preserving ordinal and entry_index separately."""
    sequence = [4, ["counter", "a", "k", v.HASH, 1]]
    valid_claim = [5, ["evt", "actor", "root", "thr", "k", bytes(32), "task", "T", 1, 1, "legacy-1"]]
    with pair() as (db, observer, root):
        db.executescript("""
            CREATE TABLE ledger(repo TEXT, actor TEXT, idem TEXT, request_hash BLOB, n INTEGER,
                 idx INTEGER CHECK(idx>=0 AND idx<32), answer BLOB,
                 PRIMARY KEY(repo,actor,idem), UNIQUE(repo,n,idx)) STRICT;
            CREATE TABLE applied(repo TEXT PRIMARY KEY, cursor INTEGER) STRICT;
            INSERT INTO applied VALUES ('ds',0);
            CREATE TABLE high(name TEXT PRIMARY KEY, value INTEGER) STRICT;
            CREATE TABLE claims(task TEXT PRIMARY KEY, actor TEXT, gen INTEGER, fence INTEGER) STRICT;
            CREATE TABLE seen(event TEXT PRIMARY KEY, imported TEXT, gen INTEGER, UNIQUE(imported,gen)) STRICT;
        """)
        with closing(sqlite3.connect(root / "cut.db")) as cut:
            db.backup(cut)

        def apply(raw):
            _, (_, repo), n, _, _, _, entries = decode(raw)
            db.execute("BEGIN IMMEDIATE")
            if db.execute("UPDATE applied SET cursor=cursor+1 WHERE repo=? AND cursor=?", (repo, n)).rowcount != 1:
                db.execute("ROLLBACK")
                return False
            try:
                for slot, (tag, payload) in enumerate(entries):
                    if tag == 4:
                        name, actor, idem, digest, supplied = payload
                        ensure(supplied == 1, "Bad genesis issue")
                        db.execute("INSERT INTO high VALUES(?,?)", (name, supplied))
                        reply = encode(supplied)
                    elif tag == 5:
                        event, actor, _, _, idem, digest, task, _, gen, fence, imported = payload
                        db.execute("INSERT INTO seen VALUES(?,?,?)", (event, imported, gen))
                        db.execute("INSERT INTO claims VALUES(?,?,?,?)", (task, actor, gen, fence))
                        # Opaque comparable replies for this experiment, pending exact Claim reply schema.
                        reply = encode([gen, fence])
                    else:
                        raise RuntimeError("Unexpected projection")
                    db.execute("INSERT INTO ledger VALUES(?,?,?,?,?,?,?)", (repo, actor, idem, digest, n, slot, reply))
            except sqlite3.IntegrityError:
                db.execute("ROLLBACK")
                return False
            ensure(observer.execute("SELECT cursor FROM applied").fetchone() == (n,), "Early cursor")
            db.execute("COMMIT")
            return True

        def frame(*entries):
            return encode(v.journal(True, list(entries), ordinal=0))

        same = v.change(valid_claim, (1, 1), "a")
        same_source = v.change(valid_claim, (1, 0), "evt2")
        for idx, value in ((6, "next"), (7, "T2"), (4, "k2")):
            same_source[1][idx] = value
        ensure(not apply(frame(sequence, same)), "Actor idempotency split across verbs")
        ensure(not apply(frame(valid_claim, same_source)), "Duplicate Format-1 source accepted")
        for table in ("ledger", "high", "claims", "seen"):
            ensure(observer.execute(f"SELECT count(*) FROM {table}").fetchone() == (0,), "Partial frame visible")
        record = frame(sequence, valid_claim)
        ensure(apply(record) and not apply(record), "Repeated projection")
        before = observer.execute("SELECT * FROM ledger ORDER BY n,idx").fetchall()
        ensure([row[4:6] for row in before] == [(0, 0), (0, 1)], "Ordinal-only key")
        with closing(sqlite3.connect(root / "cut.db")) as cut:
            cut.backup(db)
        ensure(apply(record) and observer.execute("SELECT * FROM ledger ORDER BY n,idx").fetchall() == before,
               "Post-cut replay lost replies")
        # Key-level positive control. A distinct external generation is independent.
        db.execute("INSERT INTO seen VALUES('e2','legacy-1',2)")
        db.executemany("INSERT INTO seen VALUES(?,NULL,1)", [("native1",), ("native2",)])
        ensure(observer.execute("SELECT count(*) FROM seen").fetchone() == (4,), "Format-1 alias")
    print("PASS SQLite SequenceIssue and ClaimTake, actor key, Format-1 key, mixed entry indexing and rollback")


def check_retract_epoch():
    """Proposed signed scalar is the sum of the Repository and per-digest counters."""
    with pair() as (db, observer, root):
        db.executescript("""
            CREATE TABLE state(repo TEXT PRIMARY KEY, n INTEGER, epoch INTEGER, tip INTEGER) STRICT;
            CREATE TABLE digests(repo TEXT, d INTEGER, g INTEGER, PRIMARY KEY(repo,d)) STRICT;
            INSERT INTO state VALUES ('r',4,0,1),('other',10,1,1);
            INSERT INTO digests VALUES ('r',1,3),('r',2,0),('other',1,2);
            CREATE VIEW effective AS
              SELECT repo,d,n,tip,CASE WHEN g>=0 AND epoch>=0 AND g<9223372036854775807-epoch
                THEN g+epoch ELSE NULL END AS signed_generation FROM state JOIN digests USING(repo);
        """)
        sql = "SELECT * FROM effective ORDER BY repo,d"
        prior = observer.execute(sql).fetchall()
        with closing(sqlite3.connect(root / "cut.db")) as cut:
            db.backup(cut)

        def land(ordinal, width, commit):
            db.execute("BEGIN IMMEDIATE")
            won = db.execute("""
                UPDATE state SET n=n+1,tip=tip+1,epoch=epoch+?1
                WHERE n=?2 AND repo='r' AND n<9223372036854775806 AND NOT EXISTS (
                 SELECT 1 FROM effective WHERE repo='r' AND (signed_generation IS NULL OR signed_generation>n))
            """, (width > 65536, ordinal)).rowcount
            if won and width <= 65536:
                db.execute("UPDATE digests SET g=g+1 WHERE repo='r' AND d=1")
            if ordinal == 4:
                ensure(observer.execute(sql).fetchall() == prior, "Uncommitted epoch visible")
            db.execute("COMMIT" if commit else "ROLLBACK")
            return won

        ensure(land(4, 65536, False) and observer.execute(sql).fetchall() == prior,
               "Rollback did not restore counters")
        for trial in range(2):
            ensure(land(4, 65536, True) and land(5, 65537, True) and not land(5, 65537, True),
                   "Retract ordinal advanced twice")
            rows = observer.execute(sql).fetchall()
            ensure(rows == [prior[0], ("r", 1, 6, 3, 5), ("r", 2, 6, 3, 1)], "Wrong effective generation")
            if trial == 0:
                with closing(sqlite3.connect(root / "cut.db")) as cut:
                    cut.backup(db)
        db.execute("UPDATE digests SET g=? WHERE repo='r' AND d=1", (v.M-1,))
        ensure(not land(6, 65537, True), "Overflowing epoch and delta admitted")
    print("PASS SQLite epoch plus scope generation, 65536/65537, rollback, replay and overflow")


def check_lease_drain():
    """sharded MUT-COORD-01. A live Deployment owns the gate even after the last expiry."""
    m = (1 << 63)-1
    with pair() as (db, observer, root):
        db.executescript("""
          CREATE TABLE cut(gen INTEGER NOT NULL, granted INTEGER NOT NULL) STRICT;
          INSERT INTO cut VALUES(3,1);
          CREATE TABLE locks(env TEXT PRIMARY KEY, phase TEXT) STRICT;
          CREATE TABLE leases(resource TEXT PRIMARY KEY, env TEXT, gen INTEGER, fence INTEGER,
             actor TEXT, acquired INTEGER, expires INTEGER, CHECK(acquired < expires)) STRICT;
          INSERT INTO leases VALUES('smoke','test',3,5,'worker',11,13),
              ('lint',NULL,3,7,'worker',11,15), ('side','test',3,8,'worker',11,16);
        """)

        def renew(c, name, key, now, new):
            return c.execute("""UPDATE leases SET expires=:later WHERE resource=:res
                AND gen=:gen AND actor=:owner AND fence=:fence
                AND EXISTS (SELECT 1 FROM cut c WHERE c.gen=leases.gen AND granted=1)
                AND acquired<=:now AND :now<expires AND expires<=:later AND :later<:m
                AND NOT EXISTS (SELECT 1 FROM locks l WHERE l.env=leases.env)""",
                dict(later=new, res=name, gen=key[0], fence=key[1], owner=key[2], now=now, m=m)).rowcount

        def deploy(now):
            return db.execute("""UPDATE locks SET phase='deploy' WHERE phase='drain'
                AND NOT EXISTS (SELECT 1 FROM leases r, cut c WHERE r.env=locks.env
                                AND c.gen=r.gen AND r.expires>?)""", (now,)).rowcount

        def acquire_other():
            return db.execute("""INSERT INTO leases SELECT 'extra','test',gen,9,'other',14,17
                  FROM cut WHERE granted=1 AND NOT EXISTS(SELECT 1 FROM locks WHERE env='test')""").rowcount

        key = (3, 5, "worker")
        ensure(renew(db, "smoke", key, 11, 13), "Equal expiry rejected")
        for now, later in ((10, 15), (13, 16), (12, 12), (11, m)):
            ensure(not renew(db, "smoke", key, now, later), "Invalid heartbeat")
        for other in ((4, 5, "worker"), (3, 6, "worker"), (3, 5, "other")):
            ensure(not renew(db, "smoke", other, 11, 16), "Partial token")
        db.execute("UPDATE cut SET granted=0")
        ensure(not renew(db, "smoke", key, 11, 16), "Denied heartbeat")
        db.execute("UPDATE cut SET granted=1")
        with closing(sqlite3.connect(root / "wal.db", isolation_level=None)) as other:
            other.execute("BEGIN")
            ensure(other.execute("SELECT * FROM locks").fetchone() is None, "Premature lock")
            db.execute("INSERT INTO locks VALUES('test','drain')")
            try:
                renew(other, "smoke", key, 12, 16)
            except sqlite3.OperationalError as exc:
                ensure(exc.sqlite_errorcode == sqlite3.SQLITE_BUSY_SNAPSHOT, "Wrong lock failure")
            else:
                raise RuntimeError("Stale WAL lock view")
            other.execute("ROLLBACK")
            ensure(not renew(other, "smoke", key, 12, 16) and not acquire_other(), "Drain ignored")
            ensure(renew(other, "lint", (3, 7, "worker"), 12, 17), "Unbound resource blocked")
        ensure(not deploy(13), "Forgot the second fixture")
        db.execute("DELETE FROM leases WHERE resource='side'")
        ensure(deploy(13) and not acquire_other(), "Last expiry reopened an active Deployment")
        db.execute("DELETE FROM locks")
        ensure(acquire_other(), "Held past completion")
        db.execute("UPDATE cut SET gen=4")
        ensure(not renew(db, "extra", (3, 9, "other"), 15, 18), "Restored authorization")
        ensure(observer.execute("SELECT expires FROM leases WHERE resource='extra'").fetchone() == (17,),
               "Old generation updated restored row")
    print("PASS SQLite half-open renewal, restore, WAL lock race and drain through Deployment completion")
