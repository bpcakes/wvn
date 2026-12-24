"""Wave 2 projection experiments. All paths and persistent images are disposable."""
from contextlib import closing
import sqlite3
import struct

from . import pack_vectors as p, projection_vectors as w, protocol_vectors as v
from .sqlite_wave1 import ensure, pair
from .wire import decode, encode


def check_paged_cut():
    """Reconstruct booked keys from a snapshot just beyond the inline limit."""
    with pair() as (db, observer, root):
        db.executescript("""
            CREATE TABLE pack_segments(k TEXT PRIMARY KEY, active INTEGER) WITHOUT ROWID;
            CREATE TABLE pages(page INTEGER, slot INTEGER, k TEXT, PRIMARY KEY(page,slot)) WITHOUT ROWID;
            CREATE TABLE sealed(backup TEXT PRIMARY KEY,total INTEGER, parts INTEGER) STRICT;
        """)
        count = 65537
        db.execute("BEGIN IMMEDIATE")
        db.executemany("INSERT INTO pack_segments VALUES (?,1)",
                       ((v.pack_key("ds", 1, i.to_bytes(32, "big"), f"{i:026}"),) for i in range(count)))
        db.execute("INSERT INTO pack_segments VALUES ('retired',0)")
        db.execute("COMMIT")
        with closing(sqlite3.connect(root / "backup.db")) as cut:
            observer.backup(cut)
            keys = cut.execute("SELECT k FROM pack_segments WHERE active ORDER BY k").fetchall()
        db.execute("INSERT INTO pack_segments VALUES ('later',1)")
        ensure(len(keys) == count and keys[0] != keys[-1], "Wrong pinned image")
        db.execute("BEGIN IMMEDIATE")
        db.executemany("INSERT INTO pages VALUES(?,?,?)",
                       ((i//65536, i%65536, key) for i, (key,) in enumerate(keys)))

        def exact():
            sizes = db.execute("SELECT page,count(*) FROM pages GROUP BY page ORDER BY page").fetchall()
            return (sizes == [(0, 65536), (1, 1)] and
                    db.execute("SELECT k FROM pages ORDER BY page,slot").fetchall() == keys)

        for update in ("DELETE FROM pages WHERE page=1",
                       "UPDATE pages SET k=(SELECT k FROM pages WHERE page=0 AND slot=65535) WHERE page=1",
                       "UPDATE pages SET k='later' WHERE page=1",
                       "UPDATE pages SET page=2 WHERE page=1"):
            db.execute("SAVEPOINT candidate")
            db.execute(update)
            ensure(not exact(), "Accepted missing, duplicate, later or reordered Pack page")
            db.execute("ROLLBACK TO candidate")
            db.execute("RELEASE candidate")
        ensure(exact(), "Cannot reassemble the later page of a valid cut")
        db.execute("INSERT INTO sealed VALUES ('cut',?,2)", (count,))
        ensure(not observer.execute("SELECT 1 FROM sealed").fetchall(), "Early seal visibility")
        db.execute("COMMIT")
        ensure(observer.execute("SELECT total,parts FROM sealed").fetchone() == (count, 2), "Lost seal")
    print("PASS SQLite 65537 physical keys, two ordered pages, missing or duplicate key and cut isolation")


def check_header_projection():
    """Read three frames in physical and index order. Known answers stand in for the primitive."""
    raw, trees = w.recovered_revisions()
    landing = w.landing_record()
    tree, data = landing[7]
    packs = {tree[0]: trees, data[0]: p.packs()[0]}
    with pair() as (db, observer, root):
        db.executescript("""
            CREATE TABLE active(k TEXT PRIMARY KEY, repo TEXT, kind INTEGER, digest BLOB) STRICT;
            CREATE TABLE members(k TEXT, member BLOB, kind INTEGER, body BLOB,
                                 PRIMARY KEY(k,member)) STRICT;
            CREATE TABLE revisions(id BLOB PRIMARY KEY, base BLOB, raw BLOB, git_time INTEGER) STRICT;
            CREATE TABLE branches(name TEXT PRIMARY KEY, tip BLOB) STRICT;
            CREATE TABLE cursor(n INTEGER); INSERT INTO cursor VALUES(5);
        """)
        with closing(sqlite3.connect(root / "cut.db")) as cut:
            db.backup(cut)

        def rows(conn):
            return tuple(conn.execute(f"SELECT * FROM {name} ORDER BY rowid").fetchall()
                         for name in ("active", "members", "revisions", "branches", "cursor"))

        start = rows(observer)
        record = encode(v.journal(True, [[2, landing]]))

        def stage(metas):
            for meta in metas:
                k, repo, digest, family, length, n, offset, size = meta
                payload = packs[k]
                footer = struct.unpack("<8sB3sIQQ32s", payload[-64:])
                ensure(len(payload) == length and footer == (b"WVNPACK1", family, b"\1\0\0", n,
                       offset, size, digest), "Pin metadata and Pack footer disagree")
                db.execute("INSERT INTO active VALUES(?,?,?,?)", (k, repo, family, digest))
                start_ids = offset+1024
                for i in range(n):
                    member = payload[start_ids+32*i:start_ids+32*(i+1)]
                    at, stored, plain, kind = struct.unpack_from("<QIIB", payload, start_ids+32*n+17*i)
                    ensure(stored == plain+3 and payload[at:at+3] == bytes([1, 0, kind]), "Raw frame header")
                    db.execute("INSERT INTO members VALUES(?,?,?,?)",
                               (k, member, kind, payload[at+3:at+stored]))

        def replay(omit):
            _, _, n, _, _, _, ((_, entry),) = decode(record)
            branch, expected, changes, metas = entry[1], entry[5], entry[6], entry[7]
            db.execute("BEGIN IMMEDIATE")
            if db.execute("UPDATE cursor SET n=n+1 WHERE n=?", (n,)).rowcount == 0:
                db.execute("ROLLBACK")
                return False
            stage(metas)
            if omit is not None:
                db.execute("DELETE FROM members WHERE member=?", (omit,))

            def get(member, kind, family):
                return db.execute("""
                    SELECT body FROM members m JOIN active a USING(k)
                    WHERE repo='ds' AND m.member=? AND m.kind=? AND a.kind=?
                """, (member, kind, family)).fetchone()

            for row in changes:
                change_id, revision, base, tree_id, ms, tip = row[0], *row[5:]
                header = get(revision, 6, 1)
                if header is None or get(tree_id, 1, 1) != (encode(p.DIRECTORY),) or get(p.BLOB, 3, 2) != (p.RAW,):
                    db.execute("ROLLBACK")
                    return False
                decoded = decode(header[0])
                ensure((decoded[1], decoded[2], decoded[3], decoded[6], decoded[7]) ==
                       ("ds", change_id, base, tree_id, tip) and base == expected, "Bad landed chain")
                db.execute("INSERT INTO revisions VALUES(?,?,?,?)", (revision, base, header[0], ms))
                expected = revision
            db.execute("INSERT INTO branches VALUES(?,?)", (branch, expected))
            ensure(rows(observer) == start, "Header visible before group commit")
            db.execute("COMMIT")
            return True

        for member in (*w.HEADERS, p.TREE, p.BLOB):
            ensure(not replay(member) and rows(observer) == start, "Incomplete Landing was applied")
        ensure(replay(None) and not replay(None), "Projection idempotency")
        applied = rows(observer)
        ensure([row[2] for row in applied[2]] == raw and applied[3] == [("main", w.HEADERS[-1])]
               and applied[4] == [(6,)], "Missing approval-time or revision bytes")
        ensure(db.execute("SELECT count(*) FROM members WHERE kind NOT IN (1,2) AND k=?",
                          (tree[0],)).fetchone() == (2,), "Expected two RFC-disallowed headers")
        with closing(sqlite3.connect(root / "cut.db")) as cut:
            cut.backup(db)
        ensure(replay(None) and rows(observer) == applied, "Restore lost RevisionHeader or export information")
    print("PASS SQLite two RevisionHeaders, required Tree and DataPack, kind conflict, ordinal replay and reopen")


def check_pack_incarnation():
    """Candidate allocation contract. Never publish a name until its WAL commit."""
    m = (1 << 63)-1
    with pair() as (db, observer, root):
        db.executescript("""
            CREATE TABLE allocator(k INTEGER PRIMARY KEY CHECK(k=0), gen INTEGER NOT NULL,
                hi INTEGER NOT NULL CHECK(0<=hi AND hi<9223372036854775807)) STRICT;
            CREATE TABLE pending(name BLOB PRIMARY KEY, owner INTEGER NOT NULL) STRICT;
            INSERT INTO allocator VALUES(0, 1, 0);
        """)

        def reserve(c, expected, owner):
            row = c.execute("UPDATE allocator SET hi=hi+1 WHERE k=0 AND gen=? "
                            "AND hi<9223372036854775806 RETURNING gen,hi", (expected,)).fetchone()
            if row:
                name = p.incarnation_name(*row)
                c.execute("INSERT INTO pending VALUES(?,?)", (name, owner))
                return name
            return None

        def state(c):
            return c.execute("SELECT gen, hi, (SELECT count(*) FROM pending) FROM allocator").fetchone()

        with closing(sqlite3.connect(root / "before.db", isolation_level=None)) as cut:
            db.backup(cut)
            db.execute("BEGIN IMMEDIATE")
            first = reserve(db, 1, 1)
            db.execute("SAVEPOINT pack")
            reserve(db, 1, 2)
            db.execute("ROLLBACK TO pack")
            db.execute("RELEASE pack")
            ensure(state(db) == (1, 1, 1) and state(observer) == (1, 0, 0), "Uncommitted name escaped")
            db.execute("COMMIT")
            ensure(state(observer) == (1, 1, 1), "Reservation lost")
            db.execute("DELETE FROM pending")
            with closing(sqlite3.connect(root / "wal.db", isolation_level=None)) as restarted:
                ensure(state(restarted) == (1, 1, 0), "Restart reused an expired serial")
                restarted.execute("BEGIN IMMEDIATE")
                second = reserve(restarted, 1, 99)
                restarted.execute("COMMIT")
            ensure(second and second != first, "Expiry rewound high-water")
            ensure(state(cut) == (1, 0, 0), "Older backup moved")
            # Advancing the generation must precede any post-install issue.
            cut.execute("BEGIN")
            ensure(reserve(cut, 1, 3) == first, "Expected duplicate without a generation change")
            cut.execute("ROLLBACK")
            cut.execute("UPDATE allocator SET gen=2,hi=0")
            cut.execute("BEGIN")
            ensure(reserve(cut, 1, 3) is None, "Stale generation issued")
            third = reserve(cut, 2, 3)
            cut.execute("COMMIT")
            ensure(third and third not in (first, second), "Reused a name from a lost reservation")
            cut.execute("UPDATE allocator SET hi=?", (m-2,))
            cut.execute("BEGIN")
            ensure(reserve(cut, 2, 4) and reserve(cut, 2, 5) is None and state(cut)[1] == m-1,
                   "Allocator failed near the signed limit")
            cut.execute("COMMIT")
    print("PASS SQLite candidate Pack allocation  loss before PUT, expiry, generation reset and limit", flush=True)


def check_delete_inventory():
    """Recheck every custody source and retain distinct attempts after restoring an older image."""
    key = v.PACK[0]
    with pair() as (db, observer, root):
        db.executescript("""
            CREATE TABLE catalog(k TEXT PRIMARY KEY) STRICT;
            CREATE TABLE holds(k TEXT PRIMARY KEY) STRICT;
            CREATE TABLE ledger(k TEXT PRIMARY KEY) STRICT;
            CREATE TABLE landings(k TEXT PRIMARY KEY) STRICT;
            CREATE TABLE backups(k TEXT PRIMARY KEY) STRICT;
            CREATE TABLE pending(k TEXT, owner TEXT, expiry INTEGER, PRIMARY KEY(k,owner)) STRICT;
            CREATE TABLE deleting_packs(k TEXT PRIMARY KEY) STRICT;
        """)
        reserve = """
            INSERT OR IGNORE INTO deleting_packs SELECT ?1 WHERE
                0<=?2 AND ?2<=?3 AND ?3<9223372036854775807 AND ?3-?2>86400000
                AND NOT EXISTS(SELECT 1 FROM pending WHERE k=?1 AND (expiry IS NULL OR expiry>?3))
                AND ?1 NOT IN catalog AND ?1 NOT IN holds AND ?1 NOT IN ledger
                AND ?1 NOT IN landings AND ?1 NOT IN backups
        """
        now = 86400011
        with closing(sqlite3.connect(root / "cut.db")) as cut:
            db.backup(cut)
        for t in (11, 12, now+1):
            ensure(not db.execute(reserve, (key, t, now)).rowcount, "Wrong half-open eligibility")
        for table in ("catalog", "holds", "ledger", "landings", "backups"):
            db.execute(f"INSERT INTO {table} VALUES(?)", (key,))
            ensure(not db.execute(reserve, (key, 10, now)).rowcount, "Retained Pack selected")
            db.execute(f"DELETE FROM {table}")
        for who, end in (("Plan", None), ("Session", now+1), ("Session", now)):
            db.execute("INSERT INTO pending VALUES(?,?,?)", (key, who, end))
            db.execute("BEGIN IMMEDIATE")
            ok = db.execute(reserve, (key, 10, now)).rowcount
            ensure(ok == int(end == now) and not observer.execute("SELECT * FROM deleting_packs").fetchall(),
                   "Bad owner lifetime or early publication")
            db.execute("COMMIT")
            db.execute("DELETE FROM pending")
        ensure(not db.execute(reserve, (key, 10, now)).rowcount, "Fence reacquired")
        attempts = ["0"*26, "1"*26]
        objects = {}
        for tag in attempts:
            path = f"authority/deletes/ds/trees/{v.ULID}/{tag}"
            objects[path+".intent.cbor"] = encode([1, key, "ds", v.ULID, tag, 10, now])
        objects[path+".done.cbor"] = encode([1, key, attempts[-1], 1, now+2])
        with closing(sqlite3.connect(root / "cut.db")) as cut:
            cut.backup(db)
        ensure(not observer.execute("SELECT * FROM deleting_packs").fetchall(), "Expected an older image")
        unresolved = []
        for path, body in objects.items():
            if path.endswith(".intent.cbor"):
                _, k, _, _, tag, _, start = decode(body)
                done = objects.get(path.removesuffix(".intent.cbor")+".done.cbor")
                if done is None:
                    db.execute("INSERT OR IGNORE INTO deleting_packs VALUES (?)", (k,))
                    unresolved.append(tag)
                else:
                    _, target, attempt, outcome, end = decode(done)
                    ensure((target, attempt) == (k, tag) and outcome in (0, 1) and end >= start,
                           "Completion belongs to a different attempt")
        ensure(unresolved == attempts[:1] and observer.execute("SELECT k FROM deleting_packs").fetchall() == [(key,)],
               "Later retry incorrectly cleared an earlier unconfirmed attempt")
        ensure(f"authority/deletes/{key}/{attempts[0]}.cbor" not in objects, "Expected distinct key grammars")
    print("PASS SQLite six custody sets, strict age, unresolved intent across retry and older cut")


def check_offline_epoch():
    """Compare the two readings of the no-reader rule at one replacement boundary."""
    with pair() as (db, observer, _):
        db.executescript("""
            CREATE TABLE state(epoch INTEGER,traffic INTEGER,drained INTEGER,quarantine INTEGER) STRICT;
            INSERT INTO state VALUES(3,0,1,0);
            CREATE TABLE active(k TEXT PRIMARY KEY,epoch INTEGER,retired INTEGER) STRICT;
            INSERT INTO active VALUES('base',0,NULL),('extra',2,NULL);
            CREATE TABLE owners(k TEXT PRIMARY KEY,kind TEXT) STRICT;
            CREATE TABLE pins(epoch INTEGER,expires INTEGER) STRICT;
            CREATE TABLE roots(cut TEXT,member INTEGER,until_ms INTEGER,PRIMARY KEY(cut,member)) STRICT;
            INSERT INTO roots VALUES('live',1,NULL),('hold',2,NULL),('old',3,90),('backup',4,101);
            CREATE TABLE copies(k TEXT,member INTEGER,PRIMARY KEY(k,member)) STRICT;
            INSERT INTO copies VALUES('base',1),('base',2),('base',3),('base',4),
                ('extra',1),('new',2),('new',4);
        """)
        db.execute("INSERT INTO owners VALUES('new','Plan')")
        available = """
            SELECT NOT traffic AND drained AND NOT quarantine AND epoch<9223372036854775806
              AND NOT EXISTS(SELECT 1 FROM owners WHERE kind IN ('Session','Landing'))
              AND NOT EXISTS(SELECT 1 FROM pins WHERE expires>? AND epoch<=?)
              AND NOT EXISTS(
                SELECT 1 FROM roots r WHERE (r.until_ms IS NULL OR r.until_ms>?) AND NOT EXISTS(
                  SELECT 1 FROM copies c WHERE c.member=r.member AND
                  (c.k IN (SELECT k FROM active WHERE retired IS NULL AND k<>'base') OR c.k='new')))
            FROM state
        """
        guard = """SELECT ?1 < COALESCE((SELECT min(epoch) FROM pins WHERE expires>?2), epoch+1)
                   FROM state"""

        def allowed():
            return db.execute(available, (100, 4, 100)).fetchone() == (1,)

        ensure(allowed() and db.execute(guard, (4, 100)).fetchone() == (0,),
               "Pre-state strict fallback and next-epoch guard unexpectedly agree")
        for mutation in ("UPDATE state SET traffic=1", "UPDATE state SET drained=0",
                         "UPDATE state SET quarantine=1", "INSERT INTO pins VALUES (3,101)",
                         "INSERT INTO owners VALUES('x','Session')", "INSERT INTO owners VALUES('x','Landing')",
                         "DELETE FROM copies WHERE k='new' AND member=4",
                         "DELETE FROM copies WHERE k='new' AND member=2"):
            db.execute("SAVEPOINT preflight")
            db.execute(mutation)
            ensure(not allowed(), "Unquiesced, unprotected or unavailable offline cut")
            db.execute("ROLLBACK TO preflight")
            db.execute("RELEASE preflight")
        db.execute("INSERT INTO pins VALUES(3,100)")
        ensure(allowed(), "Expired pin treated as live")
        db.execute("BEGIN IMMEDIATE")
        db.execute("UPDATE state SET epoch=epoch+1")
        db.execute("UPDATE active SET retired=4 WHERE k='base'")
        db.execute("INSERT INTO active VALUES('new',4,NULL)")
        db.execute("DELETE FROM owners")
        ensure(observer.execute(guard, (4, 100)).fetchone() == (0,), "Provisional epoch escaped")
        db.execute("COMMIT")
        ensure(observer.execute(guard, (4, 100)).fetchone() == (1,), "Retired key blocked after projection")
        # A legal final epoch has no representable BoundedSqlInt successor.
        db.execute("UPDATE state SET epoch=?", (v.M-1,))
        ensure(not allowed() and db.execute("SELECT epoch+1 FROM state").fetchone() == (v.M,),
               "Exhaustion did not distinguish the empty-reader sentinel")
    print("PASS SQLite offline root, hold and backup coverage, epoch comparison before and after projection")


def check_local_request():
    """sharded MUT-PUB-03. A first Submit records LocalWal even before the first journal entry."""
    with pair() as (db, observer, root):
        db.executescript("""
            CREATE TABLE state(repo TEXT PRIMARY KEY, authority INTEGER,epoch INTEGER,cursor INTEGER,
                               frozen INTEGER,access INTEGER) STRICT;
            INSERT INTO state VALUES('ds',2,4,0,0,1);
            CREATE TABLE uploads(owner TEXT PRIMARY KEY,expiry INTEGER) STRICT;
            INSERT INTO uploads VALUES('o',200);
            CREATE TABLE pending(k TEXT PRIMARY KEY,owner TEXT,expiry INTEGER,ok INTEGER) STRICT;
            INSERT INTO pending VALUES('tree','o',200,1),('data','o',200,1);
            CREATE TABLE deleting(k TEXT PRIMARY KEY) STRICT;
            CREATE TABLE catalog(k TEXT PRIMARY KEY) STRICT;
            CREATE TABLE evolog(rev BLOB PRIMARY KEY,queued INTEGER,head INTEGER) STRICT;
            CREATE TABLE events(idx INTEGER PRIMARY KEY,rev BLOB) STRICT;
            CREATE TABLE replies(repo TEXT,actor TEXT,idem TEXT,digest BLOB,body BLOB,origin BLOB,
                  PRIMARY KEY(repo,actor,idem)) STRICT;
            CREATE TABLE journal(repo TEXT,n INTEGER,idx INTEGER,PRIMARY KEY(repo,n,idx)) STRICT;
        """)
        rev = w.HEADERS[0]
        tables = ("state", "uploads", "pending", "deleting", "catalog", "evolog", "events", "replies")

        def view(conn):
            return [conn.execute(f"SELECT * FROM {t} ORDER BY rowid").fetchall() for t in tables]

        def publish(authority=2, digest=v.HASH):
            gen, readable = db.execute("SELECT authority,access FROM state").fetchone()
            if gen != authority:
                return "lineage"
            if not readable:
                return "denied"
            hit = db.execute("SELECT digest,body,origin FROM replies WHERE (repo,actor,idem)=('ds','a','i')").fetchone()
            if hit:
                if decode(hit[2]) != [0, gen]:
                    return 'lineage'
                return hit[1] if hit[0] == digest else "conflict"
            db.execute("SAVEPOINT item")
            keys = db.execute("""
                INSERT INTO catalog SELECT k FROM uploads u JOIN pending p USING(owner)
                  WHERE u.owner='o' AND u.expiry>100 AND p.expiry=u.expiry AND p.ok AND k NOT IN deleting
            """).rowcount
            if (keys != 2 or not db.execute("UPDATE state SET epoch=epoch+1 WHERE frozen=0 AND "
                                          "epoch<9223372036854775806").rowcount):
                db.execute("ROLLBACK TO item")
                db.execute("RELEASE item")
                return "rejected"
            db.execute("DELETE FROM pending WHERE owner='o'")
            db.execute("DELETE FROM uploads WHERE owner='o'")
            db.execute("INSERT INTO evolog VALUES(?,0,1)", (rev,))
            db.execute("INSERT INTO replies VALUES('ds','a','i',?,?,?)", (digest, rev, encode([0, gen])))
            db.execute("INSERT INTO events(rev) VALUES(?)", (rev,))
            db.execute("RELEASE item")
            return rev

        initial = view(observer)
        for sql in ("UPDATE state SET frozen=1", "UPDATE pending SET expiry=100 WHERE k='data'",
                    "UPDATE pending SET ok=0 WHERE k='tree'", "INSERT INTO deleting VALUES('tree')",
                    "UPDATE uploads SET expiry=100", "UPDATE state SET epoch=9223372036854775806"):
            db.execute("BEGIN IMMEDIATE")
            db.execute(sql)
            before = view(db)
            ensure(publish() == "rejected" and view(db) == before, "Published a partial edit")
            db.execute("ROLLBACK")
        db.execute("BEGIN IMMEDIATE")
        ensure(publish() == rev and publish() == rev, "Consumed reservation prevented replay")
        private = view(db)
        ensure(view(observer) == initial, "Released SAVEPOINT escaped Write-Actor")
        db.execute("COMMIT")
        db.execute("BEGIN IMMEDIATE")
        ensure(publish(1) == "lineage" and publish(digest=bytes(32)) == "conflict", "Bad replay")
        db.execute("UPDATE state SET access=0")
        ensure(publish() == "denied", "Replayed after caller lost read authority")
        db.execute("ROLLBACK")
        with closing(sqlite3.connect(root / "wal.db")) as reopened:
            ensure(view(reopened) == private and len(private[-1]) == len(private[-2]) == 1, "Duplicate event")
            ensure(reopened.execute("SELECT cursor FROM state").fetchone() == (0,) and
                   not reopened.execute("SELECT 1 FROM journal").fetchall(), "Expected an unjournaled reply")
        db.execute("BEGIN IMMEDIATE")
        db.execute("UPDATE state SET authority=3")
        ensure(publish(3) == "lineage", "Replayed LocalWal after restore")
        db.execute("DELETE FROM replies WHERE origin=?", (encode([0, 2]),))
        ensure(publish(3) == "rejected", "Consumed session survived reset")
        db.execute("ROLLBACK")
        ensure(publish() == rev, "Rollback lost local reply")
    print("PASS SQLite atomic publication, LocalWal with zero cursor, restore, read check and early replay")


def check_fetch_and_delta():
    """One reader projection at an immutable revision, including stale index tombstones."""
    with pair() as (db, observer, _):
        db.executescript("""
            CREATE TABLE files(repo TEXT, rev BLOB, path TEXT, body TEXT, blob BLOB,
                 PRIMARY KEY(repo,rev,path)) STRICT;
            CREATE TABLE readable(path TEXT PRIMARY KEY) STRICT;
            CREATE TABLE exposed(path TEXT PRIMARY KEY) STRICT;
            CREATE TABLE base(path TEXT PRIMARY KEY, hit INTEGER) STRICT;
            CREATE TABLE delta(path TEXT PRIMARY KEY) STRICT;
            CREATE TABLE tokens(id BLOB PRIMARY KEY,issuer BLOB,live INTEGER,expires INTEGER) STRICT;
        """)
        _, token, issuer, repo, rev, path, blob, end = w.TICKET
        db.execute("INSERT INTO tokens VALUES(?,?,1,?)", (token, issuer, end+1))
        db.executemany("INSERT INTO files VALUES(?,?,?,?,?)",
                       [(repo, rev, path, "src match", blob), (repo, rev, "changed", "new", v.HASH),
                        (repo, rev, "secret", "match", v.HASH), (repo, rev, "added", "match", w.TREE),
                        ("other", rev, "other", "match", blob)])
        db.executemany("INSERT INTO readable VALUES (?)", [(p,) for p in (path, "changed", "added", "other")])
        db.executemany("INSERT INTO base VALUES(?,?)", [(p, 1) for p in ("gone", "secret", path, "changed")])
        db.executemany("INSERT INTO delta VALUES(?)", [(p,) for p in ("gone", "added", "changed")])
        db.executemany("INSERT INTO exposed VALUES(?)", [(p,) for p in (path, "secret")])
        direct = """SELECT path FROM files JOIN readable USING(path)
                     WHERE repo=? AND rev=? AND instr(body,'match')>0"""
        combined = direct + """ AND path IN (
            SELECT path FROM base WHERE hit=1 AND path NOT IN delta UNION SELECT path FROM delta)"""
        for query in (direct, combined):
            ensure(sorted(observer.execute(query, (repo, rev)).fetchall()) == [("added",), (path,)],
                   "Wrong visibility, missing delta or stale posting")
        db.execute("DELETE FROM delta WHERE path='added'")
        ensure(db.execute(combined, (repo, rev)).fetchall() == [(path,)], "Missing-delta control did not fail")
        ensure(db.execute("SELECT path FROM exposed EXCEPT SELECT path FROM readable").fetchall() == [("secret",)],
               "Whole-tree failure output must be redacted")
        use = """SELECT 1 FROM files f JOIN readable USING(path), tokens t
            WHERE (repo,rev,path,blob,id,issuer)=(?1,?2,?3,?4,?5,?6) AND live AND ?7<min(expires,?8)"""
        args = (repo, rev, path, blob, token, issuer, end-1, end)
        for edit in ("DELETE FROM readable", "UPDATE files SET blob=zeroblob(32)",
                     "UPDATE tokens SET live=0", "UPDATE tokens SET expires=0", "DELETE FROM files"):
            db.execute("BEGIN IMMEDIATE")
            ensure(db.execute(use, args).fetchone() == (1,), "Fresh anchored ticket missing")
            db.execute("SAVEPOINT sibling")
            db.execute(edit)
            db.execute("RELEASE sibling")
            ensure(db.execute(use, args).fetchone() is None and observer.execute(use, args).fetchone() == (1,),
                   "Private authority projection not used")
            db.execute("ROLLBACK")
        for i, bad in enumerate(("wrong", p.TREE, "secret", w.TREE, bytes(16), v.HASH, end, end-1)):
            ensure(db.execute(use, (*args[:i], bad, *args[i+1:])).fetchone() is None, "Ticket substitution")
    print("PASS SQLite ticket tuple, final authority, failure-log redaction and stale derived search delta")
