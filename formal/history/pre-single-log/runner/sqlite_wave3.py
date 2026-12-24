"""Wave 3 WAL experiments. Statements below run only in temporary test databases."""
from contextlib import closing
from itertools import product
import sqlite3

from . import wave3_vectors as w
from .pack_vectors import incarnation_name
from .sqlite_wave1 import ensure, pair
from .wire import decode, encode

M = 2**63-1


def check_runner_ledger():
    """sharded MUT-CHK-03. No signed report escapes before the durable result."""
    with pair() as (db, observer, root):
        db.execute("""CREATE TABLE attempts(
            repo TEXT NOT NULL, kind INTEGER NOT NULL, job TEXT NOT NULL, attempt INTEGER NOT NULL,
            origin BLOB NOT NULL, state TEXT NOT NULL CHECK(state IN ('Running','NeverStarted','Failed')),
            PRIMARY KEY(repo,kind,job,attempt)) STRICT""")

        def insert(conn, job, state):
            return conn.execute("INSERT INTO attempts VALUES(?,?,?,?,?,?) "
                                "ON CONFLICT(repo,kind,job,attempt) DO NOTHING",
                                (*job[:4], encode(job), state)).rowcount

        def lookup(conn, job):
            return conn.execute("SELECT state FROM attempts WHERE (repo,kind,job,attempt)=(?,?,?,?)",
                                job[:4]).fetchone()

        failed = w.FAIL[1]
        never = w.RECOVER[1]
        ensure(failed == never, "Reassess the history conflict for the two published attempts")
        path = root / "wal.db"
        with closing(sqlite3.connect(path, isolation_level=None)) as other:
            other.execute("PRAGMA synchronous=FULL")
            other.execute("BEGIN")
            ensure(lookup(other, never) is None, "Prior execution")
            db.execute("BEGIN IMMEDIATE")
            ensure(insert(db, failed, "Running") and not lookup(observer, never), "Leaked launch")
            db.execute("COMMIT")
            try:
                insert(other, never, "NeverStarted")
            except sqlite3.OperationalError as exc:
                ensure(exc.sqlite_errorcode == sqlite3.SQLITE_BUSY_SNAPSHOT, "Wrong conflict")
            else:
                raise RuntimeError("Stale absence allowed a tombstone")
            other.execute("ROLLBACK")
            ensure(not insert(other, never, "NeverStarted"), "Committed launch overwritten")
            ensure(db.execute("UPDATE attempts SET state='Failed' WHERE origin=? AND state='Running'",
                              (encode(failed),)).rowcount == 1, "Lost signed failure")
            ensure(lookup(other, never) == ("Failed",), "Terminal launch disappeared")

        fresh = w.change(never, [3], 5)
        with closing(sqlite3.connect(path, isolation_level=None)) as interrupted:
            interrupted.execute("BEGIN IMMEDIATE")
            ensure(insert(interrupted, fresh, "NeverStarted") and lookup(observer, fresh) is None,
                   "Uncommitted NeverStarted eligible to sign")
        ensure(lookup(observer, fresh) is None, "Lost query became durable")
        db.execute("BEGIN IMMEDIATE")
        ensure(insert(db, fresh, "NeverStarted") and lookup(observer, fresh) is None,
               "Tombstone visible before commit")
        db.execute("COMMIT")
        with closing(sqlite3.connect(path, isolation_level=None)) as reopened:
            ensure(lookup(reopened, fresh) == ("NeverStarted",), "No durable tombstone")
            for index, value in ((4, "other"), (5, bytes(32)), (6, w.REV), (7, 2)):
                ensure(not insert(reopened, w.change(fresh, [index], value), "Running"),
                       "Late lease reused the local key")
            for index, value in ((0, "dt"), (1, 1), (2, "compile"), (3, 6)):
                ensure(insert(reopened, w.change(fresh, [index], value), "Running"), "Independent attempt blocked")
            ensure(not insert(reopened, never, "NeverStarted"), "Tombstone displaced Failed")
    print("PASS SQLite four-field attempt key, stale WAL snapshot, pre-sign commit and late lease on reopen")


def check_issued_target():
    """Proposed persisted issue association for sharded MUT-QUE-03. A receipt may match multiple heads."""
    with pair() as (db, observer, root):
        db.executescript("""
          CREATE TABLE issued(origin BLOB PRIMARY KEY, target BLOB NOT NULL, tree BLOB NOT NULL) STRICT;
          CREATE TABLE current(target BLOB PRIMARY KEY) STRICT;
          CREATE TABLE passed(origin BLOB PRIMARY KEY, target BLOB NOT NULL) STRICT;
        """)
        job = encode(w.PASS[1])
        q = w.change(w.BINDING, [8], w.PASS[1][3])
        old = encode(q)
        new = encode(w.change(q, [3], q[3]+1))
        db.execute("INSERT INTO issued VALUES(?,?,?)", (job, old, w.TREE))
        db.execute("INSERT INTO current VALUES(?)", (old,))

        def record(conn, body):
            # Two signature checks and issuance of the target are premises.
            _, origin, (outcome, (receipt, _)) = decode(body)
            fields = decode(receipt)
            ensure(outcome == 0 and origin[:3] == [fields[1], 0, fields[3]] and origin[5] == fields[2],
                   "Unexpected settlement")
            return conn.execute("""
                INSERT INTO passed SELECT origin,i.target FROM issued i JOIN current c USING(target)
                WHERE origin=? AND tree=? ON CONFLICT(origin) DO NOTHING
            """, (encode(origin), fields[8])).rowcount

        raw = encode(w.PASS)
        db.execute("BEGIN IMMEDIATE")
        ensure(record(db, raw) == 1 and not record(db, raw), "Expected one accepted Pass")
        ensure(not observer.execute("SELECT 1 FROM passed").fetchone(), "Early Pass")
        db.execute("ROLLBACK")
        db.execute("UPDATE current SET target=?", (new,))
        with closing(sqlite3.connect(root / "wal.db", isolation_level=None)) as reopened:
            ensure(not record(reopened, raw), "Carried the old Pass over readmission")
            ensure(reopened.execute("SELECT target FROM issued WHERE tree=?", (w.TREE,)).fetchone() == (old,),
                   "Issued target no longer recoverable")
            ensure(reopened.execute("SELECT count(*) FROM passed").fetchone() == (0,),
                   "Veto altered the current failure period")
    print("PASS SQLite supplied issue-to-target association, rollback and same-head readmission")


def check_receipt_selection():
    """Check all eleven predicates against one typed row and one decision cut."""
    with pair() as (db, observer, _):
        db.executescript("""
          CREATE TABLE receipts(idx INTEGER PRIMARY KEY, verified INTEGER, repo TEXT, signer BLOB, chk TEXT,
            spec BLOB, tier INTEGER, platform TEXT, variant TEXT, tree BLOB, scope BLOB, base_scope BLOB,
            strict INTEGER, taint INTEGER, env BLOB, code INTEGER, clean INTEGER, complete INTEGER,
            tests INTEGER, started INTEGER, settled INTEGER) STRICT;
          CREATE TABLE enrolled(pk BLOB PRIMARY KEY) STRICT;
          CREATE TABLE denied(pk BLOB PRIMARY KEY) STRICT;
          CREATE TABLE variants(name TEXT PRIMARY KEY) STRICT;
          CREATE TABLE envs(id BLOB PRIMARY KEY) STRICT;
        """)

        def eligible(repo, spec, policy, cut):
            now, ceiling, epoch, local, tree, base, scope, prior, allowed, denied, qualified = cut
            ensure(now <= ceiling < M and 0 <= local < M-epoch, "Invalid eligibility snapshot")
            checksum, platform, tier, variants, envs, age, minimum = policy
            expected = (scope if base == tree else prior) if spec[4] else None
            for table, rows in (("enrolled", allowed), ("denied", denied), ("variants", variants), ("envs", envs)):
                db.execute(f"DELETE FROM {table}")
                db.executemany(f"INSERT INTO {table} VALUES(?)", ((v,) for v in rows))
            return set(db.execute("""
                SELECT idx FROM receipts WHERE
                    verified AND code=0 AND clean AND complete AND tests>=coalesce(:minimum,0)
                AND signer IN enrolled AND signer NOT IN denied
                AND repo=:repo AND chk=:name AND spec=:checksum
                AND tier=:tier AND platform=:platform AND variant IN variants
                AND strict=:strict AND scope=:scope AND base_scope IS :expected
                AND taint=:epoch+:local AND env IN envs
                AND settled<=:now AND (:age IS NULL OR :now-settled<=:age)
                AND (tree=:tree OR (:strict AND :qualified))
                """, {"repo": repo, "name": spec[1], "checksum": checksum, "tier": tier, "platform": platform,
                      "minimum": minimum, "strict": spec[3], "scope": scope, "expected": expected,
                      "epoch": epoch, "local": local, "now": now, "age": age, "tree": tree, "qualified": qualified}))

        count = 0
        db.execute("BEGIN IMMEDIATE")
        for _, args, expected in w.decisions():
            if expected is None:
                continue  # invalid outer shape or configuration
            repo, raw_spec, raw_policy, narrow, left, right, examples, _ = args
            spec, policy = decode(raw_spec), decode(raw_policy)
            db.execute("SAVEPOINT sample")
            for i, (outer, verified) in enumerate(examples):
                body, sig = decode(outer)
                fields = decode(body)
                valid = verified and len(sig) == 64 and fields[0] == 1 and fields[20] <= fields[21]
                db.execute("INSERT INTO receipts VALUES("+",".join("?"*21)+")",
                           (i, valid, *fields[1:18], *fields[20:]))
            first = eligible(repo.decode(), spec, policy, left)
            last = eligible(repo.decode(), spec, policy, right)
            actual = [bool(first), bool(last), narrow and spec[3] and bool(first),
                      narrow and spec[3] and left[10] and right[10] and bool(first & last)]
            ensure(actual == expected, f"SQLite and Lean eligibility diverged at {count}")
            db.execute("ROLLBACK TO sample")
            db.execute("RELEASE sample")
            count += 1
        db.execute("COMMIT")
        ensure(count >= 50 and not observer.execute("SELECT 1 FROM receipts").fetchone(), "Receipt isolation")
    print(f"PASS SQLite {count} paired eleven-condition receipt decisions and single-row bisection")


def check_async_retention():
    """sharded WIRE-CHK-04 and sharded MUT-REL-01. Same outcomes under two dispatch rules."""
    with pair() as (db, observer, root):
        db.executescript("""
          CREATE TABLE jobs(origin BLOB PRIMARY KEY, dispatch INTEGER, settled INTEGER,
            CHECK(settled IS NULL OR (dispatch IS NOT NULL AND settled>dispatch))) STRICT;
          CREATE TABLE checks(release TEXT, name TEXT, origin BLOB UNIQUE, current INTEGER,
            PRIMARY KEY(release,name)) STRICT;
          CREATE TABLE releases(release TEXT PRIMARY KEY, track TEXT, status TEXT) STRICT;
          CREATE TABLE latest(track TEXT PRIMARY KEY, release TEXT) STRICT;
          CREATE TABLE retained(origin BLOB PRIMARY KEY, receipt BLOB, physical_key TEXT) STRICT;
          INSERT INTO releases VALUES('rel','ios','PendingChecks');
        """)
        release_job = encode(w.PASS[1])
        ordinary = encode(w.origin(10, 0x51))
        second = encode(w.origin(11, 0x52, 0, "test"))
        db.executemany("INSERT INTO jobs(origin,dispatch) VALUES(?,?)",
                       [(release_job, None), (ordinary, None), (second, 2)])
        db.executemany("INSERT INTO checks VALUES('rel',?,?,1)", [(w.CHECK, release_job), ("test", second)])

        def retain(job, ordinal, receipt, pack):
            db.execute("SAVEPOINT item")
            changes = db.execute("""
                UPDATE jobs SET settled=? WHERE origin=? AND dispatch IS NOT NULL
                  AND settled IS NULL AND dispatch<?
                """, (ordinal, job, ordinal)).rowcount
            if changes and pack:
                db.execute("INSERT INTO retained VALUES(?,?,?)", (job, receipt, pack))
            else:
                db.execute("ROLLBACK TO item")
            db.execute("RELEASE item")
            return bool(changes and pack)

        def promote():
            updated = db.execute("""
              UPDATE releases SET status='Verified' WHERE status='PendingChecks'
                AND NOT EXISTS(SELECT 1 FROM checks c LEFT JOIN retained r ON r.origin=c.origin
                  WHERE c.release=releases.release AND (r.receipt IS NULL OR NOT c.current))
              RETURNING track,release
            """).fetchall()
            db.executemany("INSERT OR REPLACE INTO latest VALUES(?,?)", updated)
            return len(updated)

        def status(conn):
            return conn.execute("SELECT status FROM releases").fetchone()[0], conn.execute(
                "SELECT * FROM latest").fetchall()

        initial = status(observer)
        db.execute("BEGIN IMMEDIATE")
        ensure(not retain(second, 2, w.EX_PARITY, "other") and not retain(second, 3, w.EX_PARITY, None),
               "Same ordinal or missing Pack")
        ensure(retain(second, 3, w.EX_PARITY, "other"), "Stateful settlement")
        ensure(not retain(release_job, 5, w.RECEIPT_ID, "p") and not promote(),
               "A null dispatch unexpectedly admitted a retained settlement")
        db.execute("ROLLBACK")
        # Independent alternative. Require pre-dispatch for retained work only.
        db.execute("BEGIN IMMEDIATE")
        db.execute("UPDATE jobs SET dispatch=1 WHERE origin=?", (release_job,))
        ensure(retain(release_job, 3, w.RECEIPT_ID, "p") and not promote(), "Partial promotion")
        ensure(not retain(release_job, 4, w.RECEIPT_ID, "p"), "Repeated settlement")
        # Directly observe the omitted dependency in sharded MUT-CHK-02.
        # Both entries have one common checked prefix. The prior check
        # relies on a different signer from this final settlement.
        ordered = []
        for reverse in (False, True):
            db.execute("SAVEPOINT candidate")
            for settle in (not reverse, reverse):
                if settle:
                    ensure(retain(second, 4, w.EX_PARITY, "other"), "Final retained receipt missing")
                    promote()
                else:
                    db.execute("UPDATE checks SET current=0 WHERE name=?", (w.CHECK,))
            ordered.append(status(db))
            ensure(status(observer) == initial, "Leaked uncommitted frame")
            db.execute("ROLLBACK TO candidate")
            db.execute("RELEASE candidate")
        ensure(ordered == [("Verified", [("ios", "rel")]), ("PendingChecks", [])],
               "Promotion dependency was not exercised")
        db.execute("UPDATE checks SET current=0 WHERE name=?", (w.CHECK,))
        ensure(retain(second, 4, w.EX_PARITY, "other") and not promote(), "Stale evidence")
        db.execute("UPDATE checks SET current=1")
        ensure(promote() == 1 and not promote() and status(observer) == initial, "Non-atomic promotion")
        ensure(db.execute("SELECT dispatch FROM jobs WHERE origin=?", (ordinary,)).fetchone() == (None,),
               "Ordinary Check dispatch changed")
        db.execute("COMMIT")
        with closing(sqlite3.connect(root / "wal.db")) as reopened:
            ensure(status(observer) == status(reopened) == ("Verified", [("ios", "rel")]),
                   "Release or pointer missing on reopen")
    print("PASS SQLite null dispatch blocks retention, alternative pre-dispatch, both signer orders and track update")


def check_qualification():
    """All three signer identities and both passing generation observations remain live."""
    with pair() as (db, observer, root):
        db.executescript("""
          CREATE TABLE denial(signer BLOB PRIMARY KEY) STRICT;
          CREATE TABLE signers(pk BLOB PRIMARY KEY) STRICT;
          CREATE TABLE taint(scope BLOB PRIMARY KEY, g INTEGER NOT NULL CHECK(g>=0)) STRICT;
          CREATE TABLE repository(epoch INTEGER NOT NULL CHECK(epoch>=0)) STRICT;
          CREATE TABLE proof(role INTEGER PRIMARY KEY CHECK(role BETWEEN 0 AND 2),
            signer BLOB NOT NULL, scope BLOB, generation INTEGER, body BLOB NOT NULL) STRICT;
          INSERT INTO repository VALUES(0);
          CREATE VIEW usable AS SELECT count(*)=3 AND coalesce(min(
             (p.signer IN signers AND p.signer NOT IN denial) AND (p.role=2 OR
             (p.generation IS NOT NULL AND t.g IS NOT NULL AND t.g<9223372036854775807-epoch
              AND p.generation=t.g+epoch))),0) FROM proof p LEFT JOIN taint t USING(scope),repository;
        """)
        keys = [bytes([v])*32 for v in (1, 2, 3)]
        db.executemany("INSERT INTO signers VALUES(?)", ((v,) for v in keys))
        db.executemany("INSERT INTO taint VALUES(?,0)", [(w.SCOPE_ID,), (w.PARITY_SCOPE_ID,)])
        # Independent signer variation on the signed-envelope fixtures.
        samples = (w.change(w.RECEIPT, [2], keys[0]), w.change(w.PARITY, [2], keys[1]),
                   w.change(w.NEG, [1, 5], keys[2]))

        def usable(conn):
            return conn.execute("SELECT * FROM usable").fetchone() == (1,)

        db.execute("BEGIN IMMEDIATE")
        for i, body in enumerate(samples):
            db.execute("INSERT INTO proof VALUES(?,?,?,?,?)",
                       (i, keys[i], body[9] if i < 2 else None,
                        body[12] if i < 2 else None, w.envelope(body)))
            ensure(usable(db) == (i == 2) and not usable(observer), "Incomplete scope qualification")
        db.execute("COMMIT")
        ensure(usable(observer), "Qualification lost")
        for statement, values in [
                *(("INSERT INTO denial VALUES(?)", (pk,)) for pk in keys),
                *(("DELETE FROM signers WHERE pk=?", (pk,)) for pk in keys),
                ("UPDATE taint SET g=g+1 WHERE scope=?", (w.SCOPE_ID,)),
                ("UPDATE taint SET g=g+1 WHERE scope=?", (w.PARITY_SCOPE_ID,)),
                ("UPDATE repository SET epoch=epoch+1", ()),
                ("DELETE FROM proof WHERE role=2", ()),
                ("DELETE FROM taint", ())]:
            db.execute("BEGIN IMMEDIATE")
            db.execute(statement, values)
            ensure(not usable(db) and usable(observer), "Stale qualification or uncommitted withdrawal")
            db.execute("ROLLBACK")
        db.execute("INSERT INTO denial VALUES(?)", (keys[2],))
        with closing(sqlite3.connect(root / "wal.db")) as reopened:
            ensure(not usable(reopened), "Retired negative driver requalified on restart")
    print("PASS SQLite three distinct qualification signers, strict and parity scope, epoch and retirement")


def check_regression_recovery():
    """sharded MUT-REL-02. Test one atomic terminal publication with original indices."""
    revs = [bytes([i])*32 for i in range(5)]
    tips = [0, 2, 4]
    with pair() as (db, observer, root):
        db.executescript("""
          CREATE TABLE bisect_sessions(id TEXT PRIMARY KEY, body BLOB NOT NULL) STRICT;
          CREATE TABLE ttl_roots(id TEXT, rev BLOB, PRIMARY KEY(id,rev)) STRICT;
          CREATE TABLE event_outbox(id TEXT PRIMARY KEY, verdict BLOB NOT NULL) STRICT;
        """)

        def view(conn, key):
            return conn.execute("SELECT body,verdict FROM bisect_sessions LEFT JOIN event_outbox "
                                "USING(id) WHERE id=?", (key,)).fetchone()

        def publish(conn, key, initial, terminal, event):
            if not conn.execute("UPDATE bisect_sessions SET body=? WHERE id=? AND body=?",
                                (terminal, key, initial)).rowcount:
                return False
            conn.execute("INSERT INTO event_outbox VALUES(?,?)", (key, event))
            return True

        # A pinned history and a fixed policy evaluation are inputs. The
        # model retains the roots through publication, without assuming
        # a particular release time or an automatic inverse CommitLanding.
        for n, (mid, changed, auto) in enumerate(product(
                product((True, False, None), repeat=3), (False, True), (False, True))):
            key = f"{n:026d}"
            results = [True, *mid, False]
            lo, hi, outer, inner = w.probe_path(tips, results)
            observed = [True, None, None, None, False]
            start = [1, key, "ds", "main", w.CHECK, revs[-1], changed, revs, tips, observed, 0, 0, 4, 0]
            initial = encode(start)
            db.execute("BEGIN IMMEDIATE")
            db.execute("INSERT INTO bisect_sessions VALUES(?,?)", (key, initial))
            db.executemany("INSERT INTO ttl_roots VALUES(?,?)", ((key, r) for r in revs))
            ensure(view(observer, key) is None, "Partial pin")
            db.execute("COMMIT")
            for i in outer + inner:
                observed[i] = results[i]
            terminal = encode([*start[:10], 2, lo, hi, len(outer)+len(inner)])
            event = encode([0, [hi, revs[hi], f"c{hi}", auto and not changed]] if hi == lo+1 else
                           [1, [lo+1, hi, revs[lo+1:hi+1]]])
            with closing(sqlite3.connect(root / "wal.db", isolation_level=None)) as interrupted:
                interrupted.execute("BEGIN IMMEDIATE")
                ensure(publish(interrupted, key, initial, terminal, event), "Lost attempt")
                ensure(view(observer, key) == (initial, None), "Premature publication")
            ensure(view(db, key) == (initial, None), "Interrupted verdict survived rollback")
            db.execute("BEGIN IMMEDIATE")
            ensure(publish(db, key, initial, terminal, event), "Lost retry")
            ensure(not publish(db, key, initial, terminal, b"stale"), "Stale retry published twice")
            db.execute("COMMIT")
            snapshot, out = view(observer, key)
            tag, detail = decode(out)
            row = decode(snapshot)
            ensure(row[10:] == [2, lo, hi, len(outer)+len(inner)] and
                   row[9][lo] is True and row[9][hi] is False, "Unproven endpoints")
            ensure((tag == 0 and hi == lo+1 and detail == [hi, revs[hi], f"c{hi}", auto and not changed])
                   or (tag == 1 and hi > lo+1 and detail == [lo+1, hi, revs[lo+1:hi+1]]),
                   "Automatic revert or original indices")
            pinned = observer.execute("SELECT rev FROM ttl_roots WHERE id=? ORDER BY rev", (key,))
            ensure([r for r, in pinned] == revs, "Early unpin")
        with closing(sqlite3.connect(root / "wal.db")) as reopened:
            ensure(reopened.execute("SELECT count(*) FROM event_outbox").fetchone() == (108,),
                   "Verdict missing on reopen")
    print("PASS SQLite 108 regression histories, pinned roots, interrupted terminal session and outbox")


def check_resampled_landing():
    """sharded MUT-LAND-02. Replace the serialized row together with the local cut."""
    with pair() as (db, observer, root):
        db.executescript("""
          CREATE TABLE holds(repo TEXT, landing_id INTEGER, checked INTEGER, body BLOB,
             PRIMARY KEY(repo,landing_id)) STRICT;
          CREATE TABLE tips(repo TEXT, branch TEXT, rev BLOB, ordinal INTEGER,
             PRIMARY KEY(repo,branch)) STRICT;
          CREATE TABLE cursors(repo TEXT PRIMARY KEY, applied INTEGER) STRICT;
          INSERT INTO cursors VALUES('ds',2);
        """)
        hold = w.RESERVATION
        db.execute("INSERT INTO holds VALUES('ds',1,2,?)", (encode(hold),))
        db.executemany("INSERT INTO tips VALUES(?,?,?,?)", hold[10])
        db.execute("UPDATE tips SET ordinal=6, rev=? WHERE repo='lib' AND branch='main'", (w.TREE,))

        def load(conn):
            checked, body = conn.execute("SELECT checked,body FROM holds").fetchone()
            return checked, decode(body)

        def replace(conn, proposed):
            sample = [list(row) for row in conn.execute("SELECT * FROM tips ORDER BY repo,branch")]
            # Caller already supplied the revalidated grant, Checks and remaining L2 guards.
            if proposed[10] != sample or proposed[:10] != hold[:10] or proposed[13] != hold[13]+1:
                return False
            return conn.execute("""UPDATE holds SET checked=?,body=? WHERE repo='ds' AND landing_id=1
                AND checked=2 AND body=? AND (SELECT applied FROM cursors WHERE repo='ds')=?""",
                (proposed[14], encode(proposed), encode(hold), proposed[14])).rowcount

        snapshot = [["lib", "dev", None, 4], ["lib", "main", w.TREE, 6]]
        retry = [*hold[:10], snapshot, 1400, 1600, 1, 3]
        ensure(not replace(db, retry), "No durable Project")
        with closing(sqlite3.connect(root / "wal.db", isolation_level=None)) as interrupted:
            interrupted.execute("BEGIN IMMEDIATE")
            interrupted.execute("UPDATE cursors SET applied=3 WHERE repo='ds'")
            ensure(replace(interrupted, retry), "Unrelated winner could not be projected")
            ensure(load(observer) == (2, hold), "Retry visible before durable rebind")
        ensure(load(db) == (2, hold) and not replace(db, retry), "Rolled back rebind exposed")
        db.execute("BEGIN IMMEDIATE")
        db.execute("UPDATE cursors SET applied=3 WHERE repo='ds'")
        for col, value in ((10, hold[10]), (10, snapshot[::-1]), (13, 0), (5, [])):
            ensure(not replace(db, w.change(retry, [col], value)), "Stale retry body")
        ensure(replace(db, retry), "Fresh snapshot rejected")
        db.execute("COMMIT")
        ensure(not db.execute("DELETE FROM holds WHERE checked=2").rowcount, "Stale expiry removed retry")
        ensure(load(observer) == (3, retry), "Lost rechecked consumers")
    print("PASS SQLite two downstream branches, null tip and crash during journal projection and rebind")


def check_promotion_clock():
    """sharded MUT-REL-01. Use the same retained records at every backup cut.

    All non-time predicates hold in this fixture. The Lean evaluation of
    these same bytes verifies their physical closure and eligibility.
    """
    from . import promotion_vectors
    data, _ = promotion_vectors.known_answers()
    _, _, checks, policy, pairs, resampled, first, _, store = data
    frames = [decode(raw) for a, b, _ in pairs for raw in (a, b)]
    packs = {k.decode(): data for k, data, _ in store}

    def observe(conn):
        return tuple(conn.execute(sql).fetchall() for sql in (
            "SELECT cursor,status,decided FROM image",
            "SELECT * FROM latest",
            "SELECT * FROM pending ORDER BY ordinal",
            "SELECT * FROM passed ORDER BY name",
        ))

    def project(conn, f, use_later=False):
        ordinal, now = f[2], f[5]
        if use_later:
            now = resampled
        tag, body = f[6][0]
        origin = body[0]
        conn.execute("BEGIN IMMEDIATE")
        changed = conn.execute("UPDATE image SET cursor=cursor+1 WHERE cursor=?", (ordinal,)).rowcount
        if not changed:
            conn.execute("ROLLBACK")
            return False
        if tag == 8:
            conn.execute("INSERT INTO pending VALUES(?,?)", (encode(origin), ordinal))
        else:
            ensure(tag == 9 and body[1] == 0, "Unexpected promotion event")
            ensure(conn.execute("DELETE FROM pending WHERE origin=? AND ordinal<?",
                                (encode(origin), ordinal)).rowcount == 1, "Missing dispatch")
            rid, _, (pin,) = body[2]
            contents = packs[pin[0]][3:pin[6]]
            signed, _ = decode(contents)
            receipt = decode(signed)
            ensure(receipt[3] == origin[2] and receipt[2] == origin[5], "Wrong result")
            conn.execute("INSERT INTO passed VALUES(?,?,?,?)", (receipt[3], rid, pin[0], receipt[-1]))
            if conn.execute("""
                UPDATE image SET status='Verified', decided=? WHERE status='PendingChecks'
                AND NOT EXISTS (SELECT 1 FROM required r LEFT JOIN passed p USING(name)
                  WHERE p.name IS NULL OR p.stamp>? OR ?-p.stamp>r.age)
            """, (now, now, now)).rowcount:
                conn.execute("INSERT INTO latest VALUES('ios','rel')")
        return True

    with pair() as (db, observer, root):
        db.executescript("""
          CREATE TABLE image(cursor INTEGER NOT NULL, status TEXT NOT NULL, decided INTEGER) STRICT;
          CREATE TABLE latest(track TEXT PRIMARY KEY, release TEXT NOT NULL) STRICT;
          CREATE TABLE pending(origin BLOB PRIMARY KEY, ordinal INTEGER NOT NULL UNIQUE) STRICT;
          CREATE TABLE required(name TEXT PRIMARY KEY, age INTEGER NOT NULL) STRICT;
          CREATE TABLE passed(name TEXT PRIMARY KEY, rid BLOB NOT NULL UNIQUE,
                              physical_key TEXT NOT NULL, stamp INTEGER NOT NULL) STRICT;
        """)
        db.execute("INSERT INTO image VALUES(?,'PendingChecks',NULL)", (first,))
        for key, p in zip(checks, policy, strict=True):
            db.execute("INSERT INTO required VALUES(?,?)", (key.decode(), decode(p[2])[5]))

        def checkpoint(pos):
            with closing(sqlite3.connect(root / f"cut-{pos}.db")) as saved:
                db.backup(saved)

        checkpoint(0)
        ensure(not project(db, frames[1]), "Accepted a gap")
        for idx, f in enumerate(frames, 1):
            prior = observe(observer)
            ensure(project(db, f) and observe(observer) == prior, "Uncommitted promotion escaped")
            db.execute("ROLLBACK")
            ensure(observe(db) == prior and project(db, f), "Torn promotion after rollback")
            db.execute("COMMIT")
            ensure(not project(db, f), "Projected twice")
            checkpoint(idx)
        target = observe(observer)
        ensure(target[0] == [(10, "Verified", 1500)] and target[1] == [("ios", "rel")]
               and not target[2] and len(target[3]) == 2, "Unexpected decision cut")
        for pos in range(len(frames)+1):
            for later in (False, True):
                with closing(sqlite3.connect(root / f"cut-{pos}.db")) as saved, \
                        closing(sqlite3.connect(":memory:", isolation_level=None)) as live:
                    saved.backup(live)
                    for f in frames[pos:]:
                        ensure(project(live, f, later), "Could not apply contiguous suffix")
                        live.execute("COMMIT")
                    outcome = observe(live)
                    if later and pos < len(frames):
                        ensure(outcome[0] == [(10, "PendingChecks", None)] and not outcome[1]
                               and outcome[2:] == target[2:], "Failed to isolate the clock dependency")
                    else:
                        ensure(outcome == target, "Historical projection changed across restore")
    print("PASS SQLite five promotion cuts, one-tick expiry, atomic retained pins and historical pointer")


def check_release_owners():
    """Two Repository writers. Compare history alone with a committed allocation."""
    with pair() as (db, observer, root):
        db.executescript("""
          CREATE TABLE published(repo TEXT PRIMARY KEY, id BLOB NOT NULL) STRICT;
          CREATE TABLE cursor(k INTEGER PRIMARY KEY CHECK(k=0), gen INTEGER NOT NULL,
              hi INTEGER NOT NULL CHECK(0<=hi AND hi<9223372036854775807)) STRICT;
          CREATE TABLE owners(id BLOB PRIMARY KEY, repo TEXT NOT NULL, gen INTEGER NOT NULL) STRICT;
          INSERT INTO cursor VALUES(0, 1, 0);
        """)

        def reserve(c, repo, generation):
            stamp = c.execute("UPDATE cursor SET hi=hi+1 WHERE k=0 AND gen=? "
                              "AND hi<9223372036854775806 RETURNING gen,hi", (generation,)).fetchone()
            if stamp is None:
                return None
            value = incarnation_name(*stamp)
            c.execute("INSERT INTO owners VALUES(?,?,?)", (value, repo, generation))
            return value

        def owner(c, identity):
            return c.execute("SELECT repo FROM owners WHERE id=?", (identity,)).fetchone()

        def seen(c, identity):
            return c.execute("SELECT count(*) FROM published WHERE id=?", (identity,)).fetchone()[0]

        # Each provider key is unique in its own shard. Checking even the
        # full published history before both PUTs loses an outstanding offer.
        shared = incarnation_name(1, 1)
        ensure(not seen(db, shared) and not seen(observer, shared), "Nonempty starting history")
        db.executemany("INSERT INTO published VALUES(?,?)", [("a", shared), ("b", shared)])
        ensure(seen(observer, shared) == 2, "Expected independent slot wins")
        db.execute("DELETE FROM published")

        with closing(sqlite3.connect(root / "cut.db", isolation_level=None)) as cut:
            db.backup(cut)
            db.execute("BEGIN IMMEDIATE")
            first = reserve(db, "a", 1)
            ensure(first == shared and owner(observer, first) is None, "Premature publication")
            db.execute("COMMIT")
            ensure(owner(observer, first) == ("a",), "Wrong first owner")
            db.execute("BEGIN IMMEDIATE")
            abandoned = reserve(db, "b", 1)
            db.execute("ROLLBACK")
            ensure(owner(observer, abandoned) is None, "Uncommitted reservation survived")
            with closing(sqlite3.connect(root / "wal.db", isolation_level=None)) as reboot:
                reboot.execute("BEGIN IMMEDIATE")
                second = reserve(reboot, "b", 1)
                reboot.execute("COMMIT")
            ensure(second != first and owner(observer, second) == ("b",), "Restart reused an ID")
            # Serial 1 can return only after generation changes. Both
            # old offers can still win after an older image installation.
            with closing(sqlite3.connect(root / "reopened.db", isolation_level=None)) as live:
                cut.backup(live)
                live.execute("BEGIN IMMEDIATE")
                live.execute("UPDATE cursor SET gen=2,hi=0 WHERE k=0")
                ensure(reserve(live, "z", 1) is None, "Old writer issued after restore")
                third = reserve(live, "c", 2)
                live.execute("COMMIT")
                ensure(incarnation_name(2, 1) == third, "New generation not encoded")
                for repo, identity in (("b", second), ("a", first), ("c", third)):
                    live.execute("INSERT INTO published VALUES(?,?)", (repo, identity))
                ensure(live.execute("SELECT count(DISTINCT id) FROM published").fetchone() == (3,),
                       "Late arrival reused a Release identity")
                live.execute("UPDATE cursor SET hi=? WHERE k=0", (M-1,))
                ensure(reserve(live, "d", 2) is None, "Serial exhausted")
    print("PASS SQLite two Release owners, independent slot wins, shared allocation and late arrivals")
