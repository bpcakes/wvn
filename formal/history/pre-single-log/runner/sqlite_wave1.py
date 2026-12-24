"""Wave 1 WAL experiments, including regressions and explicit negative controls."""
from contextlib import closing, contextmanager
from pathlib import Path
import sqlite3
import tempfile

from . import protocol_vectors as vectors
from .wire import decode, encode


def ensure(ok, message):
    if not ok:
        raise RuntimeError(message)


@contextmanager
def pair():
    with tempfile.TemporaryDirectory(prefix="wvn-protocol-") as work:
        path = Path(work) / "wal.db"
        with closing(sqlite3.connect(path, isolation_level=None)) as db, \
                closing(sqlite3.connect(path, isolation_level=None)) as observer:
            ensure(db.execute("PRAGMA journal_mode=WAL").fetchone() == ("wal",), "WAL required")
            db.execute("PRAGMA synchronous=FULL")
            observer.execute("PRAGMA query_only=ON")
            yield db, observer, Path(work)


def check_export_commit():
    with pair() as (db, observer, root):
        db.executescript("""
          CREATE TABLE reader_pins(pin_id INTEGER PRIMARY KEY, pinned_epoch INTEGER, expires_at INTEGER);
          CREATE TABLE segments(k TEXT PRIMARY KEY, state TEXT);
          INSERT INTO segments VALUES ('p','active'), ('q','retired');
          CREATE TABLE authority(path TEXT PRIMARY KEY, allowed INTEGER, sponsor INTEGER,
                                 token INTEGER, issuer INTEGER);
          INSERT INTO authority VALUES ('a',1,1,1,1);
          INSERT INTO reader_pins VALUES (9,3,100);
        """)
        # A real dedicated WAL snapshot, followed by a publication.
        observer.execute("BEGIN DEFERRED")
        observer.execute("SELECT 1 FROM sqlite_schema").fetchone()
        db.execute("INSERT INTO segments VALUES ('r','active')")
        staging, finished = root / "staging", root / "complete"
        staging.mkdir()
        finished.mkdir()
        tmp = staging / vectors.ULID
        tmp.mkdir()
        with closing(sqlite3.connect(tmp / "backup.db")) as copy:
            observer.backup(copy)
            keys = copy.execute("SELECT k FROM segments WHERE state='active' ORDER BY k").fetchall()
            ensure(keys == [("p",)], "Export list is not the active set from the pinned cut")
        observer.execute("COMMIT")
        statement = "UPDATE reader_pins SET expires_at=?2 WHERE pin_id=?1 AND expires_at>?3"
        read = "SELECT allowed AND sponsor AND token AND issuer FROM authority WHERE path='a'"
        expiry = "SELECT expires_at FROM reader_pins WHERE pin_id=?"
        pin = 9
        for event in ("expire", "revoke", "deny", "token", "issuer", "cancel", "io", "rollback", "ok"):
            start = 100 if event == "expire" else 99
            db.execute("BEGIN IMMEDIATE")
            db.execute("SAVEPOINT reader")
            count = db.execute(statement, (pin, 170, start)).rowcount
            db.execute("RELEASE reader")
            ensure(count == int(start < 100), "Wrong half-open renewal result")
            if event in ("deny", "revoke", "token", "issuer"):
                db.execute("SAVEPOINT sibling")
                db.execute("UPDATE authority SET allowed=?,sponsor=?,token=?,issuer=?",
                           tuple(event != bad for bad in ("deny", "revoke", "token", "issuer")))
                db.execute("RELEASE sibling")
            ensure(observer.execute(expiry, (pin,)).fetchone() == (100,), "SAVEPOINT escaped the group")
            candidate = count == 1 and db.execute(read).fetchone() == (1,)
            committed = event != "rollback"
            db.execute("COMMIT" if committed else "ROLLBACK")
            post = observer.execute(read).fetchone() == (1,)
            released = candidate and committed and post and event not in ("io", "cancel")
            ensure(released == (event == "ok"), "Released with stale expiry, authority or outcome")
            if not released:
                db.execute("DELETE FROM reader_pins WHERE pin_id=?", (pin,))
                ensure(db.execute(statement, (pin, 180, 99)).rowcount == 0, "Closed pin renewed")
                # Independent trials at the same epoch with fresh pins.
                pin += 1
                db.execute("INSERT INTO reader_pins VALUES (?,3,100)", (pin,))
                db.execute("UPDATE authority SET allowed=1,sponsor=1,token=1,issuer=1")
            else:
                ensure(observer.execute(expiry, (pin,)).fetchone() == (170,), "No durable renewal")
        # Model only the visibility boundary here. Flush ordering is not inferred
        # from a successful rename on the test host.
        complete = finished / vectors.ULID
        (tmp / "p").write_bytes(b"pack")
        tmp.rename(complete)
        ensure(not tmp.exists() and {p.name for p in complete.iterdir()} == {"p", "backup.db"},
               "Wrong export image")
        db.execute("DELETE FROM reader_pins WHERE pin_id=?", (pin,))
        # Reopening sees a staging-only residue while a committed copy survives.
        residue = staging / ('0' * 26)
        residue.mkdir()
        for path in staging.iterdir():
            path.rmdir()
        ensure((complete / 'p').read_bytes() == b'pack' and not list(staging.iterdir()),
               'Completed export inside the sweep')
        # Negative control with an overlapping single directory grammar.
        db.executescript("""
          CREATE TABLE dirs(name TEXT PRIMARY KEY, complete INTEGER);
          INSERT INTO dirs VALUES ('export.b.COMPLETE',1),('export.tmp.a.COMPLETE',1),
                                  ('export.tmp.stage',0);
        """)
        alias = db.execute("""SELECT 'export.' || ? || '.COMPLETE' = 'export.tmp.' || ?,
                                     'export.' || ? || '.COMPLETE' GLOB 'export.tmp.*'""",
                           ("tmp.a", "a.COMPLETE", "tmp.a")).fetchone()
        ensure(alias == (1, 1), "Expected overlapping export names")
        matched = db.execute("SELECT name FROM dirs WHERE name GLOB 'export.tmp.*' AND complete").fetchall()
        ensure(matched == [("export.tmp.a.COMPLETE",)], "Startup sweep did not select completed output")
    print("PASS SQLite active snapshot, sibling denial at COMMIT, rollback, closed pin and disjoint exports")


def check_global_enrollment():
    with pair() as (db, observer, _):
        db.executescript("""
          CREATE TABLE by_shard(repo TEXT, key BLOB, runner TEXT, PRIMARY KEY(repo, key)) STRICT;
          CREATE TABLE history(repo TEXT, key BLOB PRIMARY KEY, runner TEXT UNIQUE, revoked INTEGER) STRICT;
          CREATE TABLE cursors(n INTEGER); INSERT INTO cursors VALUES (3);
        """)
        first = ("a", vectors.HASH, "r")
        fixtures = [(("b", vectors.HASH, "s"), False), (("a", bytes(32), "r"), False),
                    (("b", bytes(32), "s"), True)]
        for second, expected in fixtures:
            db.execute("BEGIN IMMEDIATE")
            db.executemany("INSERT INTO by_shard VALUES (?,?,?)", (first, second))
            ensure(db.execute("SELECT COUNT(*) FROM by_shard").fetchone() == (2,),
                   "Scoped admission did not admit two writes")
            db.execute("SAVEPOINT frame")
            try:
                db.executemany("INSERT INTO history VALUES (?,?,?,0)", (first, second))
                db.execute("UPDATE cursors SET n=n+1")
                admitted = True
            except sqlite3.IntegrityError:
                db.execute("ROLLBACK TO frame")
                admitted = False
            db.execute("RELEASE frame")
            ensure(admitted == expected, "Global history or runner guard")
            ensure(observer.execute("SELECT COUNT(*) FROM history").fetchone() == (0,),
                   "Provisional history visible")
            ensure(db.execute("SELECT n FROM cursors").fetchone() == (3+int(expected),),
                   "Non-atomic history and cursor")
            db.execute("COMMIT" if expected else "ROLLBACK")
        db.execute("UPDATE history SET revoked=1")
        for r, k, runner in (("x", first[1], "fresh"), ("y", b"\x99"*32, first[2])):
            ensure(db.execute("INSERT OR IGNORE INTO history VALUES (?,?,?,0)", (r, k, runner)).rowcount == 0,
                   "Revocation released a spent identity")
    print("PASS SQLite two scoped writes, global signer and Runner history, revocation and rollback")


def check_actor_replay():
    with pair() as (db, observer, root):
        db.executescript("""
          CREATE TABLE replies(repo TEXT, actor TEXT, idem TEXT, digest BLOB, n INTEGER,
                               slot INTEGER CHECK(slot BETWEEN 0 AND 31), value INTEGER,
                               UNIQUE(repo,n,slot),
                               PRIMARY KEY(repo,actor,idem)) STRICT;
          CREATE TABLE history(n INTEGER, slot INTEGER, body BLOB, PRIMARY KEY(n,slot)) STRICT;
          CREATE TABLE high(name TEXT PRIMARY KEY, value INTEGER) STRICT;
          CREATE TABLE cursor(n INTEGER); INSERT INTO cursor VALUES(0);
        """)
        first = ["x", "a", "k", vectors.HASH, 1]
        second = ["y", "b", "k", bytes(32), 1]
        with closing(sqlite3.connect(root / "cut.db")) as cut:
            db.backup(cut)

        def project(payload, slot):
            tag, (name, actor, key, digest, value) = decode(payload)
            ensure(tag == 4, 'Expected SequenceIssue')
            old = db.execute("SELECT value FROM high WHERE name=?", (name,)).fetchone()
            ensure(value == (old or (0,))[0] + 1 and value < vectors.M, "Bad issue")
            db.execute("INSERT INTO replies VALUES ('ds',?,?,?,0,?,?)", (actor, key, digest, slot, value))
            db.execute("INSERT INTO history VALUES (0,?,?)", (slot, payload))
            db.execute("INSERT OR REPLACE INTO high VALUES (?,?)", (name, value))

        for actor in ("a", "b"):
            db.execute("BEGIN IMMEDIATE")
            project(encode([4, first]), 0)
            try:
                project(encode([4, vectors.change(second, (1,), actor)]), 1)
            except sqlite3.IntegrityError:
                ensure(actor == "a", "Independent actor rejected")
                db.execute("ROLLBACK")
                ensure(db.execute("SELECT COUNT(*) FROM high").fetchone() == (0,), "Partial frame")
                continue
            ensure(actor == "b", "Conflicting same-actor replay admitted")
            db.execute("UPDATE cursor SET n=1")
            db.execute("COMMIT")
        stored = observer.execute("SELECT body,slot FROM history ORDER BY n,slot").fetchall()
        ensure(len(stored) == 2 and observer.execute("SELECT COUNT(DISTINCT n) FROM history").fetchone() == (1,),
               "Two entries require an entry index within one ordinal")
        with closing(sqlite3.connect(root / "cut.db")) as cut:
            cut.backup(db)
        ensure(observer.execute("SELECT n FROM cursor").fetchone() == (0,), "Wrong restore image")
        db.execute("BEGIN IMMEDIATE")
        for row in stored:
            project(*row)
        db.execute("UPDATE cursor SET n=1")
        db.execute("COMMIT")
        ensure(observer.execute("SELECT actor,n,slot FROM replies ORDER BY slot").fetchall() ==
               [("a", 0, 0), ("b", 0, 1)], "Wrong coordinates after replay")
        for actor, digest, expected in (("a", first[3], "hit"), ("b", first[3], "conflict"),
                                        ("a", second[3], "conflict"), ("c", first[3], "new")):
            row = observer.execute("SELECT digest,value FROM replies WHERE repo='ds' AND actor=? AND idem='k'",
                                   (actor,)).fetchone()
            result = "new" if not row else "hit" if row == (digest, 1) else "conflict"
            ensure(result == expected, "Wrong actor replay")
    print("PASS SQLite actor-qualified SequenceIssue, one ordinal with two slots and post-cut replay")


def check_seal_keys():
    """Recover the tagged vector from precisely the SQLite backup image."""
    with pair() as (db, observer, root):
        db.executescript("""
          CREATE TABLE journal_shard_cursors(shard_id TEXT PRIMARY KEY, n INTEGER) STRICT;
          INSERT INTO journal_shard_cursors VALUES ('control',4),('repo:ds',0),('repo:control',1);
        """)
        db.execute("INSERT INTO journal_shard_cursors VALUES(?,2)", ("repo:" + "x"*128,))
        with closing(sqlite3.connect(root / "backup.db")) as cut:
            observer.backup(cut)
            keys = cut.execute("SELECT shard_id,n FROM journal_shard_cursors ORDER BY shard_id").fetchall()
            tagged = {(0, ()) if k == "control" else (1, k.removeprefix("repo:")): n for k, n in keys}
            encoded = encode(tagged)
            pairs = decode(encoded).items
            ensure(pairs == (([0, []], 4), ([1, "ds"], 0), ([1, "control"], 1), ([1, "x"*128], 2)),
                   "Wrong backup roster, tag order or cursor")
            rows = {("control" if k[0] == 0 else "repo:" + k[1]): n for k, n in pairs}
            ensure(rows == dict(keys), "Lost named Repository during restore")
            collapsed = {k.removeprefix("repo:"): n for k, n in keys}
            ensure(len(collapsed) < len(rows), "Text-only control should lose a cursor")
    print("PASS SQLite tagged ShardId, control Repository, full-length name and zero cursor")


def check_landing_owner():
    """Only an unexpired in-process owner can persist a retry over Other."""
    with pair() as (db, observer, root):
        db.executescript("""
          CREATE TABLE reservation(repo TEXT, landing_id INTEGER, checked INTEGER, decided INTEGER,
             due INTEGER, retries INTEGER, revisions BLOB, grant_claims_cbor BLOB, relied_receipt_ids BLOB,
             PRIMARY KEY(repo,landing_id)) STRICT;
          CREATE TABLE cursor(repo TEXT PRIMARY KEY, n INTEGER) STRICT;
          CREATE TABLE committed(repo TEXT, n INTEGER, effect TEXT, PRIMARY KEY(repo,n)) STRICT;
          CREATE TABLE published(repo TEXT PRIMARY KEY, signer INTEGER, tip INTEGER) STRICT;
        """)
        hold = ("ds", 5, 0)
        read = """SELECT checked,decided,due,retries,revisions,grant_claims_cbor,relied_receipt_ids
                  FROM reservation WHERE repo='ds' AND landing_id=5"""
        claims = [1, bytes(16), vectors.ISSUER, "agent", 0, "lead", "agy", "t", "ds", 32,
                  [], [], [], [], [], 0, 0, 101]
        frozen = encode(vectors.COMMIT[6]), encode(claims), encode([vectors.HASH])
        update = """UPDATE reservation SET checked=1, decided=?4, due=?4+8, retries=retries+1
                    WHERE repo=?1 AND landing_id=?2 AND checked=?3 AND retries<8 AND
                        ?4>=decided AND ?4<due AND NOT ?5 AND ?6 AND ?7 AND
                        (SELECT n FROM cursor WHERE repo='ds')=1 AND
                        (SELECT signer AND tip=0 FROM published WHERE repo='ds')"""
        clear = """DELETE FROM reservation WHERE repo=? AND landing_id=? AND checked=?
                   AND checked < (SELECT n FROM cursor WHERE repo='ds')"""
        for boot, owner, before, due, now, effect, expected in (
            (False, False, 0, 101, 100, "Other", False),
            (True, False, 0, 101, 100, "Other", False),
            (True, True, 0, 101, 100, "Other", False),
            (False, True, 0, 101, 100, "Other", True),
            (False, True, 7, 101, 100, "Other", True),
            (False, True, 8, 101, 100, "Other", False),
            (False, True, 0, 100, 100, "Other", False),
            (False, True, 0, 120, 101, "Other", False),
            (False, True, 0, 101, 100, "SyncControl", False),
            (False, True, 0, 101, 100, "Barrier", False),
        ):
            db.executescript("""
              DELETE FROM reservation; DELETE FROM cursor; DELETE FROM committed; DELETE FROM published;
              INSERT INTO cursor VALUES ('ds',0);
              INSERT INTO published VALUES ('ds',1,0);
            """)
            initial = (0, 99, due, before, *frozen)
            db.execute("INSERT INTO reservation VALUES ('ds',5,?,?,?,?,?,?,?)", initial)
            db.execute("INSERT INTO committed VALUES ('ds',0,?)", (effect,))
            saved = observer.execute(read).fetchone()
            granted = decode(saved[5])
            ensure(granted == claims and decode(saved[6]) == [vectors.HASH], "L1 lost inputs")
            check = now-98 <= 2 and now <= 120 and now < granted[17] and bool(granted[9] & 32)
            args = (*hold, now, boot, owner, check)
            ensure(db.execute(clear, hold).rowcount == 0 and db.execute(update, args).rowcount == 0,
                   "Compared against an unprojected winner")
            if effect == "Barrier":
                ensure(observer.execute(read).fetchone() == initial, "Barrier lost the freeze")
                continue
            db.execute("BEGIN IMMEDIATE")
            if effect == "SyncControl":
                db.execute("UPDATE published SET signer=0 WHERE repo='ds'")
            ensure(db.execute("UPDATE cursor SET n=1 WHERE repo='ds' AND n=0").rowcount == 1, "Gap")
            db.execute("COMMIT")
            for commit in (False, True):
                db.execute("BEGIN IMMEDIATE")
                rebound = db.execute(update, args).rowcount == 1
                ensure(rebound == expected, "Unexpected retry decision")
                if not rebound:
                    ensure(db.execute(clear, hold).rowcount == 1, "Projected hold did not clear")
                ensure(observer.execute(read).fetchone() == initial, "Rebind visible before commit")
                db.execute("COMMIT" if commit else "ROLLBACK")
                durable = observer.execute(read).fetchone()
                want = (1, now, now+8, before+1, *frozen) if expected else None
                ensure(durable == (want if commit else initial), "Retry or rejection mismatch")
                if commit:
                    ensure(db.execute(clear, hold).rowcount == 0 and db.execute(update, args).rowcount == 0,
                           "Old inspector changed a successor")
                    with closing(sqlite3.connect(root / "wal.db")) as reboot:
                        ensure(reboot.execute(read).fetchone() == want, "Reopen lost the hold decision")
        # A caller and Sponsor alone fail to select one of two grants.
        # The authenticated token identity in grant_claims_cbor disambiguates.
        db.executescript("""
          CREATE TABLE grant_view(token BLOB PRIMARY KEY CHECK(length(token)=16), actor TEXT,
             sponsor TEXT, expires INTEGER, active INTEGER CHECK(active IN (0,1))) STRICT;
          CREATE TABLE selected(repo TEXT, landing_id INTEGER, actor TEXT, sponsor TEXT,
             token BLOB, PRIMARY KEY(repo,landing_id)) STRICT;
        """)
        grants = [(bytes([i])*16, "agent", "lead", 100+i, 1) for i in (0, 1)]
        db.executemany("INSERT INTO grant_view VALUES(?,?,?,?,?)", grants)
        unbound = "SELECT ? < expires AND active FROM grant_view WHERE actor='agent' AND sponsor='lead'"
        ensure(observer.execute(unbound, (99,)).fetchall() == [(1,), (1,)] and
               sorted(observer.execute(unbound, (100,)).fetchall()) == [(0,), (1,)],
               "Expected identical L1 authority and two incompatible retry results")
        bound = """SELECT ? < expires AND active FROM selected
                   JOIN grant_view USING(token,actor,sponsor) WHERE repo='ds' AND landing_id=5"""
        for index, (token, actor, sponsor, _, _) in enumerate(grants):
            db.execute("INSERT OR REPLACE INTO selected VALUES ('ds',5,?,?,?)", (actor, sponsor, token))
            ensure(observer.execute(bound, (99,)).fetchall() == [(1,)], "L1 grant lost")
            with closing(sqlite3.connect(root / "wal.db")) as reopened:
                ensure(reopened.execute(bound, (100,)).fetchall() == [(index,)],
                       "Collision changed the selected grant")
            db.execute("BEGIN IMMEDIATE")
            db.execute("UPDATE grant_view SET active=0 WHERE token=?", (token,))
            ensure(db.execute(bound, (99,)).fetchone() == (0,), "Private revocation lost")
            ensure(observer.execute(bound, (99,)).fetchone() == (1,), "Early revocation visible")
            db.execute("COMMIT")
            ensure(observer.execute(bound, (99,)).fetchone() == (0,), "Stale grant active after COMMIT")
    print("PASS SQLite actual projected suffix, recovery owners, retry cap, stale compare, saved claims and expiry")


def check_attempt_veto():
    """sharded MUT-QUE-03. Read actual CBOR and arbitrate on committed WAL snapshots.

    Issuance, the signature decision and Complete Pass payload decoding are
    premises. The competing Receipt comes from another admission and matches
    the current base and candidate at the decision instant.
    """
    raw = vectors.auxiliary()[0][4]
    qb = tuple(vectors.QB)
    with pair() as (db, observer, work):
        db.executescript("""
            CREATE TABLE queue_entries(repo TEXT, branch TEXT, c TEXT, adm INTEGER,
              head BLOB, parent TEXT, PRIMARY KEY(repo,branch,c), UNIQUE(repo,adm)) STRICT;
            CREATE TABLE branches(repo TEXT, branch TEXT, tip BLOB, PRIMARY KEY(repo,branch)) STRICT;
            CREATE TABLE queue_attempt_ledger(repo TEXT, branch TEXT, c TEXT, adm INTEGER, head BLOB,
              base BLOB, check_id TEXT, spec BLOB, attempt INTEGER, passed INTEGER NOT NULL,
              commit_seq INTEGER NOT NULL UNIQUE CHECK(commit_seq BETWEEN 1 AND 9223372036854775806),
              PRIMARY KEY(repo,check_id,attempt), CHECK(attempt BETWEEN 1 AND 9223372036854775806))
              STRICT;
            CREATE TABLE event_outbox(repo TEXT, branch TEXT, c TEXT, status TEXT, blocked INTEGER,
              PRIMARY KEY(repo,branch,c)) STRICT;
            CREATE TRIGGER notify AFTER DELETE ON queue_entries BEGIN
              INSERT INTO event_outbox VALUES(old.repo,old.branch,old.c,
                CASE WHEN old.c='chg_1' THEN 'NeedsRepair' ELSE 'Approved' END,old.c<>'chg_1');
            END;
            CREATE TABLE verified_receipts(repo TEXT, check_id TEXT, spec BLOB, base BLOB, candidate BLOB,
                qualified INTEGER) STRICT;
        """)
        db.execute("INSERT INTO branches VALUES('ds','main',?)", (qb[5],))
        db.executemany("INSERT INTO queue_entries VALUES(?,?,?,?,?,?)",
                       [(*qb[:5], None), ("ds", "main", "c2", 8, bytes(32), "chg_1"),
                        ("ds", "main", "c3", 9, bytes(32), "c2"),
                        ("ds", "main", "c4", 10, bytes(32), None),
                        ("ds", "dev", "c5", 11, bytes(32), "chg_1"),
                        ("other", "main", "c6", 12, bytes(32), "chg_1")])
        db.execute("INSERT INTO queue_attempt_ledger VALUES(?,?,?,?,?,?,?,?,?,?,1)", (*qb[:8], 1, 0))

        def state(con):
            return tuple(con.execute(f"SELECT * FROM {table} ORDER BY rowid").fetchall()
                         for table in ("queue_attempt_ledger", "queue_entries", "event_outbox"))

        def attempt(body=raw, *, veto=True, passed=False, verified=True, fresh=True):
            version, origin, outcome = decode(body)
            v, key, code, clean, complete, kind, _, _ = outcome[1]
            # Failure origin for attempts 1 and 2. A verified Pass below
            # is supplied directly as a separate projection for attempt 3.
            fields = (*qb[:8], 3) if passed else tuple(key)
            if not passed and (not verified or (version, outcome[0], v) != (1, 1, 1) or
                               not 0 < code < 2**32 or not (clean and complete) or kind or
                               [fields[0], 0, fields[6], fields[8]] != origin[:4] or
                               origin[4:] != vectors.ORIGIN[4:] or fields[8] not in (1, 2)):
                return 0
            if fields[6:8] != qb[6:8]:
                return 0
            if not fresh and not passed:
                return 0
            # Match the SQL target on (admission, head, branch, predecessor),
            # the signed check on all eight context fields and distinct PKs.
            new = db.execute("""
                INSERT INTO queue_attempt_ledger
                SELECT ?1,?2,?3,?4,?5,?6,?7,?8,?9,?10,
                       (SELECT coalesce(max(commit_seq),0)+1 FROM queue_attempt_ledger)
                FROM queue_entries q JOIN branches b USING(repo,branch)
                WHERE (q.repo,q.branch,q.c,q.adm,q.head,b.tip)=(?1,?2,?3,?4,?5,?6)
                 AND (?10 OR NOT ?11 OR NOT EXISTS(SELECT 1 FROM verified_receipts
                    WHERE (repo,check_id,spec,base,candidate,qualified)=(?1,?7,?8,?6,?5,1)))
                ON CONFLICT(repo,check_id,attempt) DO NOTHING
            """, (*fields, passed, veto)).rowcount
            if not new or passed or not fresh:
                return 0
            return len(db.execute("""
                WITH RECURSIVE blocked(repo,branch,c) AS (
                    SELECT q.repo,q.branch,q.c FROM queue_entries q JOIN branches b USING(repo,branch)
                     WHERE (q.repo,q.branch,q.c,q.adm,q.head,b.tip)=(?1,?2,?3,?4,?5,?6)
                       AND (SELECT count(*)>=2 FROM queue_attempt_ledger
                            WHERE (repo,branch,c,adm,head,base,check_id,spec)=(?1,?2,?3,?4,?5,?6,?7,?8)
                              AND passed=0 AND commit_seq>coalesce((SELECT max(commit_seq)
                                FROM queue_attempt_ledger WHERE passed=1 AND
                                (repo,branch,c,adm,head,base,check_id,spec)=(?1,?2,?3,?4,?5,?6,?7,?8)),0))
                    UNION
                    SELECT q.repo,q.branch,q.c FROM queue_entries q JOIN blocked x
                      ON (q.repo,q.branch,q.parent)=(x.repo,x.branch,x.c)
                ) DELETE FROM queue_entries WHERE (repo,branch,c) IN (SELECT * FROM blocked) RETURNING c
            """, fields[:8]).fetchall())

        start = state(observer)
        db.execute("BEGIN IMMEDIATE")
        db.execute("SAVEPOINT edit")
        for i, replacement in enumerate(vectors.MUTATIONS):
            mutated = vectors.change(vectors.BODY, [2, 1, 1, i], replacement)
            ensure(attempt(encode(mutated)) == 0 and state(db) == start, "Mutated queue binding admitted")
            if i in (0, 6, 8):
                mutated[1][{0: 0, 6: 2, 8: 3}[i]] = replacement
                ensure(attempt(encode(mutated)) == 0 and state(db) == start,
                       "Matching outer origin bypassed the admission or duplicate test")
        for i, value in ((2, 0), (3, False), (4, False), (5, 1)):
            ensure(attempt(encode(vectors.change(vectors.BODY, [2, 1, i], value))) == 0
                   and state(db) == start, "Invalid failure affected the ledger")
        ensure(attempt(verified=False) == 0 and state(db) == start, "Unverified report counted")
        ensure(attempt(fresh=False) == 0 and state(db) == start, "No fresh T_0")
        db.execute("ROLLBACK TO edit")
        ensure(attempt(passed=True) == 0, "Pass evicted")
        prior = state(db)
        ensure(len(prior[0]) == 2 and not db.execute("SELECT 1 FROM verified_receipts").fetchall(),
               "Expected a Passed row without a live Receipt")
        ensure(attempt() == 0 and len(state(db)[0]) == 3 and not state(db)[2],
               "Post-Pass failure vetoed or pre-Pass failure resurrected")
        observed = state(db)
        ensure([row[-1] for row in observed[0]] == [1, 2, 3], "Wrong commit_seq")
        ensure(attempt() == 0 and state(db) == observed, "Repeat changed post-Pass count")
        db.execute("ROLLBACK TO edit")
        db.execute("INSERT INTO verified_receipts VALUES(?,?,?,?,?,1)", (qb[0], qb[6], qb[7], qb[5], qb[4]))
        ensure(attempt() == 0 and state(db) == start, "Failed to honor CheckSatisfied")
        ensure(attempt(veto=False) == 3, "Omitting the veto failed to expose a false eviction")
        ensure(state(observer) == start, "Queue removal visible before group commit")
        db.execute("ROLLBACK TO edit")
        ensure(attempt() == 3, "Distinct current attempts did not evict")
        after = state(db)
        ensure(sorted(row[2:] for row in after[2]) ==
               [("c2", "Approved", 1), ("c3", "Approved", 1), ("chg_1", "NeedsRepair", 0)]
               and len(after[1]) == 3, "Non-atomic descendant projection")
        ensure(attempt(passed=True) == attempt() == 0 and state(db) == after, "Post-retirement mutation")
        db.execute("RELEASE edit")
        ensure(state(observer) == start, "SAVEPOINT release leaked the eviction")
        db.execute("COMMIT")
        with closing(sqlite3.connect(work / "wal.db")) as reboot:
            ensure(state(observer) == after == state(reboot), "Lost eviction on reopen")
    print("PASS SQLite signed attempt keys, races, pre-store veto, atomic stack and no-op outbox")


def check_live_pass():
    """sharded MUT-QUE-03. Order by committed insertion, never by attempt ID.

    Assume one matched live admission, base and Repository.
    Vary Check and spec independently.
    A usable Receipt includes all other predicates as an external input here.
    """
    with pair() as (db, observer, _):
        db.executescript("""
          CREATE TABLE audit(pos INTEGER PRIMARY KEY, check_id INTEGER, spec INTEGER,
            attempt INTEGER, passed INTEGER, UNIQUE(check_id, attempt)) STRICT;
          CREATE TABLE queued(id INTEGER PRIMARY KEY, state TEXT) STRICT;
          CREATE TABLE evidence(check_id INTEGER, spec INTEGER, through_ms INTEGER) STRICT;
          CREATE TABLE outbox(id INTEGER PRIMARY KEY, outcome TEXT) STRICT;
          INSERT INTO queued VALUES(3,'Queued'), (4,'Queued'), (5,'Queued');
          INSERT INTO audit VALUES(1,11,17,90,0),(2,11,17,7,1),(3,12,17,8,1),
            (4,11,18,24,1);
          INSERT INTO evidence VALUES(11,17,104),(11,18,106),(12,17,106);
        """)

        def state(con):
            return tuple(con.execute(f"SELECT * FROM {table} ORDER BY 1").fetchall()
                         for table in ("audit", "queued", "outbox"))

        def failure(attempt, now):
            db.execute("SAVEPOINT report")
            stored = db.execute("""
                INSERT INTO audit(check_id,spec,attempt,passed)
                SELECT 11,17,?,0 WHERE EXISTS(SELECT 1 FROM queued WHERE id=3 AND state='Queued')
                    AND NOT EXISTS(SELECT 1 FROM evidence WHERE check_id=11 AND spec=17 AND through_ms>=?)
                ON CONFLICT(check_id,attempt) DO NOTHING
            """, (attempt, now)).rowcount
            if stored:
                count = db.execute("""
                    SELECT count(*) FROM audit WHERE check_id=11 AND spec=17 AND passed=0
                      AND pos > coalesce((SELECT max(pos) FROM audit WHERE check_id=11
                                         AND spec=17 AND passed=1),0)
                """).fetchone()[0]
                if count >= 2:
                    db.execute("UPDATE queued SET state=CASE WHEN id=3 THEN 'NeedsRepair' ELSE 'Approved' END")
                    db.execute("INSERT INTO outbox SELECT id,state FROM queued")
            db.execute("RELEASE report")
            return stored

        before = state(observer)
        ensure(not failure(1, 104) and not failure(90, 105) and state(observer) == before,
               "Pass interval or durable attempt reservation lost")
        ensure(failure(1, 105) and not state(observer)[2], "Count crossed a matching Pass")
        db.execute("INSERT INTO audit(check_id,spec,attempt,passed) VALUES(11,18,25,1),(12,17,9,1)")
        one = state(observer)
        db.execute("BEGIN IMMEDIATE")
        ensure(failure(2, 106) and len(state(db)[2]) == 3 and state(observer) == one,
               "Wrong check veto or escaped savepoint")
        db.execute("ROLLBACK")
        ensure(state(observer) == one and failure(2, 106), "Aborted delivery did not roll back")
        result = state(observer)
        expect = [(3, "NeedsRepair"), (4, "Approved"), (5, "Approved")]
        ensure(result[1] == result[2] == expect and result[0][:4] == before[0],
               "Lost an audit row, outcome or event")
        ensure(not failure(2, 106) and not failure(3, 106) and state(observer) == result,
               "Late delivery changed durable state")
    print("PASS SQLite A03 live veto, ordered attempt history, rollback and stack delta")


def check_export_allocation():
    """sharded WIRE-HOLD-01. Simulate put_if_absent outside the restorable WAL."""
    with pair() as (db, observer, root), \
            closing(sqlite3.connect(root / "store.db", isolation_level=None)) as store, \
            closing(sqlite3.connect(root / "old.db", isolation_level=None)) as before:
        store.execute("CREATE TABLE objects(key TEXT PRIMARY KEY, body BLOB) STRICT")
        db.executescript("""
            CREATE TABLE roles(scope TEXT, sponsor TEXT, role INTEGER) STRICT;
            INSERT INTO roles VALUES(NULL,'admin',0),('ds','worker',1);
            CREATE TABLE denied(kind INTEGER, subject BLOB) STRICT;
            CREATE TABLE pins(id INTEGER PRIMARY KEY, expires INTEGER) STRICT;
            INSERT INTO pins VALUES(1,111);
            CREATE TABLE exported(id TEXT PRIMARY KEY) STRICT;
        """)
        db.backup(before)

        def reserve(name, paid_at):
            path = f"authority/exports/{name}.alloc.cbor"
            raw = encode([1, name, "admin", paid_at])
            return store.execute("INSERT INTO objects VALUES(?,?) ON CONFLICT(key) DO NOTHING",
                                 (path, raw)).rowcount

        name = vectors.ULID
        ensure(reserve(name, 100), "Fresh allocation refused")
        db.execute("INSERT INTO exported VALUES(?)", (name,))
        before.backup(db)
        ensure(not observer.execute("SELECT id FROM exported").fetchall(), "Old cut retained a later id")
        ensure(not reserve(name, 101), "Reused allocation before staging")
        record, = store.execute("SELECT body FROM objects").fetchone()
        ensure(decode(record) == [1, name, "admin", 100], "Retry overwrote durable allocation")
        ensure(reserve("0"*26, 101), "Distinct export blocked")
        active = """SELECT EXISTS(SELECT 1 FROM roles WHERE scope IS NULL AND sponsor=? AND role=0)
                  AND NOT EXISTS(SELECT 1 FROM denied WHERE (kind,subject) IN
                      (VALUES(1,?),(3,?),(4,?)))"""
        subjects = (b"admin", bytes(16), vectors.ISSUER)
        for event in ("role", "sponsor", "token", "issuer", "unrelated"):
            db.execute("BEGIN IMMEDIATE")
            db.execute("SAVEPOINT reader")
            ensure(db.execute("UPDATE pins SET expires=120 WHERE id=1 AND expires>110").rowcount == 1,
                   "Lost reader before final group")
            db.execute("RELEASE reader")
            db.execute("SAVEPOINT sibling")
            if event == "role":
                db.execute("DELETE FROM roles WHERE scope IS NULL")
            else:
                denial = {"sponsor": (1, subjects[0]), "token": (3, subjects[1]),
                          "issuer": (4, subjects[2]), "unrelated": (3, b"other")}[event]
                db.execute("INSERT INTO denied VALUES(?,?)", denial)
            db.execute("RELEASE sibling")
            eligible = db.execute(active, ("admin", *subjects)).fetchone() == (1,)
            ensure(eligible == (event == "unrelated"), "Final authority read omitted sibling")
            ensure(not db.execute(active, ("worker", *subjects)).fetchone()[0], "Local role granted full DB")
            db.execute("COMMIT")
            ensure(observer.execute(active, ("admin", *subjects)).fetchone() == (int(eligible),),
                   "Final group authority differs from committed view")
            before.backup(db)
        ensure(not reserve(name, 110), "Restore lost issued export")
    print("PASS SQLite spent export allocation outside restored WAL and final server-wide authority")
