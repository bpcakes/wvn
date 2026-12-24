"""Auxiliary WAL, Reader pin and backup regressions from the sharded design."""
from contextlib import closing
import json
import os
from pathlib import Path
import sqlite3
import tempfile

from .sqlite_core import CORE_CHECKS as BASE_CHECKS
from .sqlite_product import EXTRA_CHECKS
from .sqlite_authority import check_control_history, check_shared_request_keys, check_retract_epoch, check_lease_drain
from .sqlite_wave3 import (
    check_runner_ledger, check_issued_target, check_receipt_selection, check_resampled_landing,
    check_async_retention, check_promotion_clock, check_qualification, check_regression_recovery,
    check_release_owners,
)
from .sqlite_wave2 import (
    check_paged_cut, check_header_projection, check_delete_inventory, check_pack_incarnation,
    check_offline_epoch, check_local_request, check_fetch_and_delta,
)
from .sqlite_wave1 import (
    check_export_commit, check_export_allocation, check_global_enrollment, check_actor_replay,
    check_seal_keys, check_landing_owner, check_attempt_veto, check_live_pass,
)


CORE_CHECKS = (*BASE_CHECKS, *EXTRA_CHECKS)


def check_sqlite():
    # Execute only a known statement, never arbitrary SQL from Markdown.
    original = "UPDATE reader_pins SET expires_at = ?2 WHERE pin_id = ?1"
    guarded = original + " AND expires_at > ?3"
    with closing(sqlite3.connect(":memory:")) as db:
        db.execute("CREATE TABLE reader_pins(pin_id INTEGER PRIMARY KEY, expires_at INTEGER NOT NULL)")
        for now, expected in [(9, 1), (10, 0), (11, 0)]:
            for statement, args, want in [(original, (1, 20), 1), (guarded, (1, 20, now), expected)]:
                db.execute("INSERT OR REPLACE INTO reader_pins VALUES(1, 10)")
                changed = db.execute(statement, args).rowcount
                expiry, = db.execute("SELECT expires_at FROM reader_pins WHERE pin_id = 1").fetchone()
                if (changed, expiry) != (want, 20 if want else 10):
                    raise RuntimeError(f"Unexpected renewal result at {now} for {statement}")
        if db.execute(guarded, (2, 20, 9)).rowcount != 0:
            raise RuntimeError("Missing Reader pin renewed")
    print("PASS SQLite Reader pin renewal before, at and after expiry", flush=True)


def check_reader_release():
    """§3.1. A successful UPDATE still has to commit before the private read is eligible."""
    statement = "UPDATE reader_pins SET expires_at = ?2 WHERE pin_id = ?1 AND expires_at > ?3"
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "pins.db"
        with closing(sqlite3.connect(path, isolation_level=None)) as db, \
                closing(sqlite3.connect(path, isolation_level=None)) as other:
            if db.execute("PRAGMA journal_mode=WAL").fetchone() != ("wal",):
                raise RuntimeError("Reader release test needs WAL")
            db.executescript("""
                CREATE TABLE reader_pins(pin_id INTEGER PRIMARY KEY,epoch INTEGER NOT NULL,
                    expires_at INTEGER NOT NULL) STRICT;
                CREATE TABLE authority(id INTEGER PRIMARY KEY,allowed INTEGER NOT NULL) STRICT;
                INSERT INTO authority VALUES(9,1);
            """)
            view = "SELECT epoch,expires_at FROM reader_pins WHERE pin_id=1"
            for event in ("success", "expiry", "after", "close", "revoked", "lost", "cancelled"):
                db.executescript("""
                    DELETE FROM reader_pins;
                    INSERT INTO reader_pins VALUES(1,3,10),(2,4,50);
                    UPDATE authority SET allowed=1;
                """)
                if other.execute(view).fetchone() != (3, 10):
                    raise RuntimeError("Expected a live pre-read pin")
                if event == "close":
                    other.execute("DELETE FROM reader_pins WHERE pin_id=1")
                if event == "revoked":
                    other.execute("UPDATE authority SET allowed=0 WHERE id=9")
                now = {"expiry": 10, "after": 11}.get(event, 9)
                db.execute("BEGIN IMMEDIATE")
                allowed = db.execute("SELECT allowed FROM authority WHERE id=9").fetchone()[0]
                changed = db.execute(statement, (1, 21, now)).rowcount
                if changed != int(event not in ("expiry", "after", "close")):
                    raise RuntimeError("Post-read renewal used an expired or stale handle")
                if other.execute(view).fetchone() != (None if event == "close" else (3, 10)):
                    raise RuntimeError("Uncommitted renewal escaped the Write-Actor")
                commit = changed == 1 and allowed and event not in ("lost", "cancelled")
                db.execute("COMMIT" if commit else "ROLLBACK")
                released = other.execute(view).fetchone() == (3, 21)
                if released != (event == "success"):
                    raise RuntimeError("Release evidence survived rollback, cancellation or revoked access")
                if other.execute("SELECT expires_at FROM reader_pins WHERE pin_id=2").fetchone() != (50,):
                    raise RuntimeError("Modified a different Reader pin")
    print("PASS SQLite private read  expiry, independent pins, close, revocation and renewal rollback", flush=True)


def check_group_commit():
    # A two-connection WAL experiment for the boundary in §3.1 item 3.
    with tempfile.TemporaryDirectory(prefix="wvn-group-") as work, \
            closing(sqlite3.connect(Path(work) / "wal.db", isolation_level=None)) as writer, \
            closing(sqlite3.connect(Path(work) / "wal.db", isolation_level=None)) as reader:
        if writer.execute("PRAGMA journal_mode = WAL").fetchone() != ("wal",):
            raise RuntimeError("The group visibility experiment requires WAL")
        writer.executescript("""
            PRAGMA synchronous = FULL;
            CREATE TABLE catalog(physical_key INTEGER PRIMARY KEY);
            CREATE TABLE event_outbox(item INTEGER PRIMARY KEY);
            CREATE TABLE idempotency_keys(item INTEGER PRIMARY KEY);
        """)
        if writer.execute("PRAGMA synchronous").fetchone() != (2,):
            raise RuntimeError("The group visibility experiment requires synchronous FULL")
        reader.execute("PRAGMA query_only = ON")

        def visible(connection, want):
            for table in ("catalog", "event_outbox", "idempotency_keys"):
                actual = [x for x, in connection.execute(f"SELECT * FROM {table} ORDER BY 1")]
                if actual != want:
                    raise RuntimeError(f"Unexpected {table} visibility {actual}, expected {want}")

        reader.execute("BEGIN")
        visible(reader, [])
        writer.execute("BEGIN IMMEDIATE")
        successful = []
        for i in range(32):
            writer.execute("SAVEPOINT item")
            writer.execute("INSERT INTO catalog VALUES (?)", (i,))
            writer.execute("INSERT INTO event_outbox VALUES (?)", (i,))
            try:
                # A statement failure alone leaves earlier writes of the item in place.
                writer.execute("INSERT INTO idempotency_keys VALUES (?)", (0 if i == 16 else i,))
            except sqlite3.IntegrityError:
                if i != 16 or writer.execute("SELECT COUNT(*) FROM catalog").fetchone() != (17,):
                    raise RuntimeError("Unexpected failed statement behavior")
                writer.execute("ROLLBACK TO item")
            else:
                if i == 16:
                    raise RuntimeError("Failed item was accepted")
                successful.append(i)
            writer.execute("RELEASE item")
            visible(writer, successful)
            visible(reader, [])
        reader.execute("COMMIT")
        visible(reader, [])                 # A new reader also sees no tentative rows.
        reader.execute("BEGIN")
        visible(reader, [])
        writer.execute("COMMIT")
        visible(reader, [])                 # The established snapshot has not changed.
        reader.execute("COMMIT")
        visible(reader, successful)
        writer.executescript("""
            BEGIN IMMEDIATE;
            SAVEPOINT item;
            INSERT INTO catalog VALUES (32);
            INSERT INTO event_outbox VALUES (32);
            INSERT INTO idempotency_keys VALUES (32);
            RELEASE item;
        """)
        visible(writer, successful + [32])
        visible(reader, successful)
        writer.execute("ROLLBACK")
        visible(writer, successful)
        # A statement can instead abort the entire group. No success may escape.
        writer.executescript("""
            BEGIN IMMEDIATE;
            SAVEPOINT item;
            INSERT INTO catalog VALUES (32);
            INSERT INTO event_outbox VALUES (32);
            INSERT INTO idempotency_keys VALUES (32);
            RELEASE item;
            SAVEPOINT item;
        """)
        try:
            writer.execute("INSERT OR ROLLBACK INTO catalog VALUES (32)")
        except sqlite3.IntegrityError:
            if writer.in_transaction:
                raise RuntimeError("Rollback control did not actually abort the group")
        else:
            raise RuntimeError("Rollback control failed to cause a constraint violation")
        visible(writer, successful)
        visible(reader, successful)
        with closing(sqlite3.connect(Path(work) / "wal.db")) as reopened:
            visible(reopened, successful)
    print("PASS SQLite WAL  32 items, failed item rollback, reader snapshots, group abort", flush=True)


def check_backup_manifest():
    copy_query = "SELECT physical_key FROM pack_segments WHERE state = 'active'"
    # Offline maintenance stress case. Retirement at 0, an unrelated publication advances the Storage epoch, then a Reader pin at 1.
    with tempfile.TemporaryDirectory(prefix="wvn-backup-") as work, \
            closing(sqlite3.connect(Path(work) / "live.db", isolation_level=None)) as live:
        root = Path(work)
        for pack in ("p", "q"):
            (root / pack).write_bytes(pack.encode())
        live.executescript("""
            PRAGMA journal_mode = WAL;
            CREATE TABLE pack_segments(physical_key TEXT PRIMARY KEY, state TEXT, retired_epoch INTEGER);
            CREATE TABLE reader_pins(pin_id INTEGER PRIMARY KEY, pinned_epoch INTEGER, expires_at INTEGER);
            INSERT INTO pack_segments VALUES ('p', 'retired', 0), ('q', 'active', NULL);
            BEGIN IMMEDIATE;
            INSERT INTO reader_pins VALUES (1, 1, 10);
            COMMIT;
        """)
        with closing(sqlite3.connect(root / "backup.db")) as copy:
            live.backup(copy)
        with closing(sqlite3.connect(root / "backup.db")) as snap:
            listed = {p for p, in snap.execute("SELECT physical_key FROM pack_segments")}
            active = {p for p, in snap.execute(copy_query)}
        reap = live.execute("""
            SELECT physical_key FROM pack_segments WHERE state = 'retired'
              AND retired_epoch < COALESCE(
                (SELECT MIN(pinned_epoch) FROM reader_pins WHERE expires_at > ?1), ?2 + 1)
        """, (9, 1)).fetchall()
        if reap != [("p",)]:
            raise RuntimeError("Expected the older retired pack to be eligible for reaping")
        (root / "p").unlink()
        missing = {p for p in listed if not (root / p).is_file()}
        if missing != {"p"} or active != {"q"} or missing & active:
            raise RuntimeError("Backup manifest did not distinguish retired and active files")
    print("PASS SQLite offline maintenance  retired Pack can disappear, active Pack remains", flush=True)


def cursors(db):
    return dict(db.execute("SELECT shard_id, applied_journal_len FROM journal_shard_cursors"))


def check_pinned_backup():
    """Pin an auxiliary Online Backup API cut with concurrent projections."""
    pin = "SELECT 1 FROM sqlite_schema"

    def snapshot(db):
        keys = tuple(db.execute("SELECT physical_key FROM pack_segments WHERE state = 'active' "
                                "ORDER BY physical_key"))
        heads = tuple(db.execute("SELECT name, tip FROM branches ORDER BY name"))
        return keys, heads, cursors(db)

    with tempfile.TemporaryDirectory(prefix="wvn-cut-") as work:
        root = Path(work)
        origin, output = root / "live.db", root / "backup.db"
        with closing(sqlite3.connect(origin, isolation_level=None)) as live:
            if live.execute("PRAGMA journal_mode=WAL").fetchone() != ("wal",):
                raise RuntimeError("Online backup test needs SQLite WAL")
            live.executescript("""
                PRAGMA synchronous=FULL;
                CREATE TABLE pack_segments(physical_key TEXT PRIMARY KEY, state TEXT);
                CREATE TABLE branches(name TEXT PRIMARY KEY, tip TEXT);
                CREATE TABLE journal_shard_cursors(
                    shard_id TEXT PRIMARY KEY, applied_journal_len INTEGER NOT NULL);
                CREATE TABLE backup_pack_pins(physical_key TEXT PRIMARY KEY);
                INSERT INTO pack_segments VALUES ('p','active'), ('q','active'), ('old','retired');
                INSERT INTO branches VALUES ('main','A');
                INSERT INTO journal_shard_cursors VALUES ('control', 5), ('repo:a', 7), ('repo:b', 2);
                BEGIN IMMEDIATE;
                INSERT INTO backup_pack_pins SELECT physical_key FROM pack_segments WHERE state='active';
                COMMIT;
            """)
            booked = snapshot(live)
            if booked != ((("p",), ("q",)), (("main", "A"),), {"control": 5, "repo:a": 7, "repo:b": 2}):
                raise RuntimeError("Unexpected booking")
            uri = origin.as_uri() + "?mode=ro"
            with closing(sqlite3.connect(uri, uri=True, isolation_level=None)) as reader:
                reader.execute("BEGIN DEFERRED")
                if not reader.execute(pin).fetchall():
                    raise RuntimeError("No schema read to pin")
                # Frame 7 advances the length to 8. The pinned source still projects 7.
                live.executescript("""
                    BEGIN IMMEDIATE;
                    UPDATE branches SET tip='B';
                    UPDATE journal_shard_cursors SET applied_journal_len=8 WHERE shard_id='repo:a';
                    COMMIT;
                """)
                observed = snapshot(live)
                if observed != (booked[0], (("main", "B"),), booked[2] | {"repo:a": 8}) or snapshot(reader) != booked:
                    raise RuntimeError("Expected distinct cuts despite equal active Pack sets")
                with closing(sqlite3.connect(output)) as dest:
                    def progress(_status, remaining, total):
                        if total > 0 and 0 < remaining < total and not writes:
                            live.executescript("""
                                BEGIN IMMEDIATE;
                                INSERT INTO pack_segments VALUES ('r','active');
                                UPDATE branches SET tip='C';
                                UPDATE journal_shard_cursors SET applied_journal_len=6 WHERE shard_id='control';
                                INSERT INTO journal_shard_cursors VALUES ('repo:c',0);
                                UPDATE journal_shard_cursors SET applied_journal_len=3 WHERE shard_id='repo:b';
                                COMMIT;
                            """)
                            writes.append(snapshot(live))
                    writes = []
                    reader.backup(dest, pages=1, progress=progress)
                    expected = {"control": 6, "repo:a": 8, "repo:b": 3, "repo:c": 0}
                    if len(writes) != 1 or writes[0][2] != expected or writes[0][0] == booked[0]:
                        raise RuntimeError("No concurrent Pack registration during paged backup")
                reader.execute("ROLLBACK")
        with closing(sqlite3.connect(output)) as copied:
            if copied.execute("PRAGMA integrity_check").fetchall() != [("ok",)]:
                raise RuntimeError("Unreadable pinned backup")
            if snapshot(copied) != booked:
                raise RuntimeError("The copy lost the booked Pack, Branch or journal cut")
    print("PASS SQLite Online Backup  pinned Branch, Packs and shard vector across two WAL writes",
          flush=True)


def check_install_wal():
    """Exercise main-file independence, a busy checkpoint and the full restore identity."""
    fields = ("install_id", "backup_id", "new_authority_gen", "finalized_barrier_ordinal")

    def snapshot(db):
        identity, = db.execute("SELECT * FROM installed_restore")
        return identity, cursors(db), dict(db.execute("SELECT * FROM branches"))

    def standalone(origin, name):
        # Both writers are idle. Copying only the main file is the negative control.
        copy = origin.with_name(name)
        copy.write_bytes(origin.read_bytes())
        with closing(sqlite3.connect(copy.as_uri() + "?immutable=1", uri=True)) as db:
            if db.execute("PRAGMA integrity_check").fetchall() != [("ok",)]:
                raise RuntimeError("Standalone installation image is unreadable")
            return snapshot(db)

    def checkpoint(db):
        result = db.execute("PRAGMA wal_checkpoint(TRUNCATE)").fetchone()
        if result != (0, 0, 0):
            raise RuntimeError(f"Staged checkpoint did not finish {result}")

    prior = ("one", "b1", 1, 4)
    latest = ("two", "b2", 2, 10)
    old = prior, {"control": 5, "repo:a": 7}, {"a": "A"}
    new = latest, {"control": 11, "repo:a": 9, "repo:b": 3}, {"a": "B", "b": "C"}
    with tempfile.TemporaryDirectory(prefix="wvn-install-") as work:
        path = Path(work) / "backup.db"
        marker = path.with_name("install_state.json")
        live = path.with_name("live.db")
        with closing(sqlite3.connect(path, isolation_level=None, timeout=0)) as staged:
            if staged.execute("PRAGMA journal_mode=WAL").fetchone() != ("wal",):
                raise RuntimeError("Installation test needs SQLite WAL")
            staged.executescript("""
                PRAGMA synchronous=FULL;
                PRAGMA wal_autocheckpoint=0;
                CREATE TABLE installed_restore(install_id TEXT, backup_id TEXT,
                    new_authority_gen INTEGER, finalized_barrier_ordinal INTEGER);
                CREATE TABLE journal_shard_cursors(
                    shard_id TEXT PRIMARY KEY, applied_journal_len INTEGER NOT NULL);
                CREATE TABLE branches(repo TEXT PRIMARY KEY, tip TEXT);
                INSERT INTO installed_restore VALUES ('one','b1',1,4);
                INSERT INTO journal_shard_cursors VALUES ('control',5),('repo:a',7);
                INSERT INTO branches VALUES ('a','A');
            """)
            checkpoint(staged)
            with closing(sqlite3.connect(path, isolation_level=None)) as pinned:
                pinned.execute("BEGIN")
                if snapshot(pinned) != old:
                    raise RuntimeError("Unexpected pre-installation image")
                staged.executescript("""
                    BEGIN IMMEDIATE;
                    DELETE FROM installed_restore;
                    INSERT INTO installed_restore VALUES ('two','b2',2,10);
                    UPDATE journal_shard_cursors SET applied_journal_len =
                        CASE WHEN shard_id='control' THEN 11 ELSE 9 END;
                    INSERT INTO journal_shard_cursors VALUES ('repo:b',3);
                    UPDATE branches SET tip='B' WHERE repo='a';
                    INSERT INTO branches VALUES ('b','C');
                    COMMIT;
                """)
                if snapshot(staged) != new or snapshot(pinned) != old:
                    raise RuntimeError("The live vector and projected tips split across a commit")
                if standalone(path, "main-only.db") != old:
                    raise RuntimeError("Expected a complete but stale main file before checkpoint")
                if staged.execute("PRAGMA wal_checkpoint(TRUNCATE)").fetchone()[0] != 1:
                    raise RuntimeError("Expected a pinned reader to prevent WAL truncation")
                pinned.execute("ROLLBACK")
            checkpoint(staged)
        if standalone(path, "checkpointed.db") != new:
            raise RuntimeError("Checkpointed main file lost the installation identity")
        def flush(target):
            fd = os.open(target, os.O_RDONLY)
            try:
                os.fsync(fd)
            finally:
                os.close(fd)

        # No connections are live. Model old host names and quiescent
        # sidecars in the temporary directory only. Check both name changes
        # and the observable mixed interval before publishing the marker.
        prior_bytes = json.dumps(dict(zip(fields, prior))).encode()
        marker.write_bytes(prior_bytes)
        flush(marker)
        sidecars = [live.with_name("live.db"+tail) for tail in ("-wal", "-shm")]
        for sidecar in sidecars:
            sidecar.touch()
        flush(path)
        flush(path.parent)
        for sidecar in sidecars:
            sidecar.unlink()
        path.replace(live)
        flush(live.parent)
        if any(s.exists() for s in sidecars) or marker.read_bytes() != prior_bytes:
            raise RuntimeError("Host installed a marker before removing stale SQLite sidecars")
        with closing(sqlite3.connect(live.as_uri() + "?immutable=1", uri=True)) as reopened:
            identity, vector, branches = snapshot(reopened)
        if (identity, vector, branches) != new:
            raise RuntimeError("File replacement lost the verified projection")
        tmp = marker.with_suffix(".json.tmp")
        for host in (prior, *(latest[:i] + (prior[i],) + latest[i+1:] for i in range(4)), latest):
            previous = marker.read_bytes()
            tmp.write_text(json.dumps(dict(zip(fields, host))), encoding="utf-8")
            flush(tmp)
            if marker.read_bytes() != previous:
                raise RuntimeError("Temporary marker exposed an incomplete name change")
            tmp.replace(marker)
            flush(marker.parent)
            recorded = json.loads(marker.read_text(encoding="utf-8"))
            match = tuple(recorded[k] for k in fields) == identity == latest
            if match != (host == latest):
                raise RuntimeError("Reopen compared only a partial installation identity")
    print("PASS SQLite installation  blocked TRUNCATE, closed main, sidecars, synced names and marker",
          flush=True)


def check_frames():
    """Atomic JournalFrame projection in a WAL with two independent Repository cursors."""
    with tempfile.TemporaryDirectory(prefix="wvn-frames-") as work, \
            closing(sqlite3.connect(Path(work) / "wal.db", isolation_level=None)) as db, \
            closing(sqlite3.connect(Path(work) / "wal.db", isolation_level=None)) as reader:
        db.executescript("""
            PRAGMA journal_mode=WAL;
            PRAGMA synchronous=FULL;
            CREATE TABLE journal_shard_cursors(
                shard_id TEXT PRIMARY KEY, applied_journal_len INTEGER NOT NULL
                CHECK(typeof(applied_journal_len)='integer' AND applied_journal_len>=0
                      AND applied_journal_len<9223372036854775807));
            CREATE TABLE effects(shard_id TEXT, ordinal INTEGER, effect_id INTEGER,
                PRIMARY KEY(shard_id,ordinal,effect_id));
            INSERT INTO journal_shard_cursors VALUES ('control',0);
        """)

        def project(shard, ordinal, entries, create=None):
            # The payload is pre-validated. A constraint failure at entry 32
            # probes rollback of the entire frame, including its cursor.
            if not (1 <= len(entries) <= 32 and 0 <= ordinal < 2**63 - 2):
                return False
            if create is not None and (shard != "control" or len(entries) != 1):
                return False
            db.execute("SAVEPOINT frame")
            try:
                changed = db.execute("""
                    UPDATE journal_shard_cursors SET applied_journal_len=applied_journal_len+1
                    WHERE shard_id=? AND applied_journal_len=? AND applied_journal_len<9223372036854775806
                """, (shard, ordinal)).rowcount
                if changed:
                    db.executemany("INSERT INTO effects VALUES (?,?,?)",
                                   ((shard, ordinal, i) for i in entries))
                    if create is not None:
                        if shard != "control":
                            raise RuntimeError("Only control can open a Repository shard")
                        db.execute("INSERT INTO journal_shard_cursors VALUES (?,0)", (create,))
                else:
                    db.execute("ROLLBACK TO frame")
            except sqlite3.IntegrityError:
                db.execute("ROLLBACK TO frame")
                return False
            finally:
                db.execute("RELEASE frame")
            return bool(changed)

        def count(conn, shard):
            return conn.execute("SELECT count(*) FROM effects WHERE shard_id=?", (shard,)).fetchone()[0]

        if project("repo:a", 0, [0]) or not project("control", 0, [1], "repo:a"):
            raise RuntimeError("Repository opened without CreateRepository or was never created")
        if project("control", 1, [2, 3], "repo:b"):
            raise RuntimeError("CreateRepository shared a frame with another entry")
        if not project("control", 1, [2], "repo:b"):
            raise RuntimeError("Second Repository creation failed")
        before = {"control": 2, "repo:a": 0, "repo:b": 0}
        if cursors(reader) != before:
            raise RuntimeError("Unexpected initial cursor vector")
        db.execute("BEGIN IMMEDIATE")
        for entries in ([], range(33), [*range(31), 0]):
            if project("repo:a", 0, entries) or cursors(db) != before or count(db, "repo:a"):
                raise RuntimeError("Invalid frame changed the cursor or left partial effects")
        if not project("repo:a", 0, range(32)) or not project("repo:b", 0, [0]):
            raise RuntimeError("A valid concurrent shard failed")
        if project("repo:a", 0, [32]) or project("repo:b", 2, [1]):
            raise RuntimeError("Accepted stale frame or ordinal gap")
        if cursors(reader) != before or count(reader, "repo:a"):
            raise RuntimeError("Uncommitted frame escaped the transaction")
        db.execute("COMMIT")
        expected = {"control": 2, "repo:a": 1, "repo:b": 1}
        if cursors(reader) != expected or (count(reader, "repo:a"), count(reader, "repo:b")) != (32, 1):
            raise RuntimeError("Cursor counted entries or published a partial frame")
        db.execute("BEGIN IMMEDIATE")
        if not project("repo:a", 1, [3, 5]):
            raise RuntimeError("Next contiguous frame was refused")
        db.execute("ROLLBACK")
        if cursors(reader) != expected or count(reader, "repo:a") != 32:
            raise RuntimeError("A group rollback retained an advanced frame")
    print("PASS SQLite JournalFrame  roster, 0/1/32/33 entries, two shards, collision and rollback",
          flush=True)


def check_cursor_width():
    """Exercise the strict upper bound before simulated conditional creation."""
    limit = 2**63 - 1
    with closing(sqlite3.connect(":memory:", isolation_level=None)) as db:
        kind, equal = db.execute("SELECT typeof(?1+1), (?1+1)=(?1+2)", (limit,)).fetchone()
        if (kind, equal) != ("real", 1):
            raise RuntimeError("Review cursor width assumption for this SQLite build")
        # Range checks apply even to perfectly representable INTEGER values.
        db.executescript("""
            CREATE TABLE counters(name TEXT PRIMARY KEY, n INTEGER NOT NULL
              CHECK(n>=0 AND n<9223372036854775807)) STRICT;
            CREATE TABLE proposed(ord INTEGER, gen INTEGER, floor INTEGER, start_restore INTEGER) STRICT;
        """)
        db.execute("INSERT INTO counters VALUES('repo:a',?)", (limit - 2,))
        for invalid in (-1, limit, 0.5):
            try:
                db.execute("UPDATE counters SET n=?", (invalid,))
            except sqlite3.IntegrityError:
                continue
            raise RuntimeError("Out-of-range counter accepted")
        # The predicate checks the operands, without first adding a delta
        # that could promote the result to REAL. A clock refresh uses 60 s.
        def allowed(current, generation, floor, begin=False):
            db.execute("DELETE FROM proposed")
            db.execute("INSERT INTO proposed VALUES(?,?,?,?)", (current, generation, floor, int(begin)))
            return db.execute("""
                SELECT count(*) FROM proposed
                WHERE ord>=0 AND ord<9223372036854775806-start_restore
                  AND gen>=0 AND gen<9223372036854775807
                  AND floor>=0 AND floor<9223372036854775807-60000
            """).fetchone() == (1,)

        choices = (-1, 0, limit - 60001, limit - 60000, limit - 3, limit - 2, limit - 1, limit)
        for current in choices:
            for generation in choices:
                for floor in choices:
                    for begin in (False, True):
                        want = (0 <= current and current + 1 + begin < limit
                                and 0 <= generation < limit and 0 <= floor and floor + 60000 < limit)
                        if allowed(current, generation, floor, begin) != want:
                            raise RuntimeError("Pre-PUT ordinal, generation or clock guard failed")
        puts = []
        for ordinal in (limit - 2, limit - 1):
            if allowed(ordinal, 0, 0):
                puts.append(ordinal)
                if db.execute("""
                    UPDATE counters SET n=n+1 WHERE name='repo:a' AND n=? AND n<9223372036854775806
                """, (ordinal,)).rowcount != 1:
                    raise RuntimeError("A published frame could not advance its cursor")
        if puts != [limit - 2] or db.execute("SELECT n, typeof(n) FROM counters").fetchone() != (
                limit - 1, "integer"):
            raise RuntimeError("Exhausted signed length reached conditional creation")
    print("PASS SQLite pre-PUT  1,024 signed boundary cases, last ordinal and 60 s ceiling", flush=True)


def check_control_reserve():
    """Stress four arithmetic guards separately from typed co-admission."""
    limit = 2**63 - 1
    cap = retry = 4_096
    normal = limit - 2 - 65_536
    repo_max = limit - 2 - cap - retry
    with closing(sqlite3.connect(":memory:", isolation_level=None)) as db:
        db.executescript("""
            CREATE TABLE begins(op INTEGER PRIMARY KEY, subject INTEGER, ord INTEGER UNIQUE) STRICT;
            CREATE TABLE finals(op INTEGER, subject INTEGER, begin_ord INTEGER, ord INTEGER,
                                PRIMARY KEY(op,subject,begin_ord,ord)) STRICT;
            WITH RECURSIVE seq(i) AS (
                VALUES(1) UNION ALL SELECT i+1 FROM seq WHERE i<4095)
              INSERT INTO begins SELECT i, i, 2*i FROM seq;
        """)
        count = """
            SELECT count(*) FROM begins b WHERE b.ord<?1 AND NOT EXISTS (
              SELECT 1 FROM finals f WHERE (f.op,f.subject,f.begin_ord)=(b.op,b.subject,b.ord)
                AND b.ord < f.ord AND f.ord < ?1)
        """

        def guards(n, k, starts, finishes):
            # Cost of the proposed frame precedes the remaining reserve. CASE
            # prevents even speculative overflow on invalid signed inputs.
            return db.execute("""
                SELECT CASE WHEN ?1>=0 AND ?1<?7 AND ?2 BETWEEN 0 AND ?6
                    AND ?3 BETWEEN 0 AND 32 AND ?4 BETWEEN 0 AND 32-?3 AND ?4<=?2
                    AND ?3<=?6-(?2-?4)
                    THEN ?1 < ?5-3-?8-(?2-?4)-?3 ELSE 0 END,
                  ?1>=0 AND ?1<?5-2-?6-?8,
                  CASE WHEN ?2>=0 AND ?2<?5-2 THEN ?1>=0 AND ?1<?5-2-?2 ELSE 0 END,
                  CASE WHEN ?2>=0 AND ?2<?5-1 THEN ?1>=0 AND ?1<?5-1-?2 ELSE 0 END
            """, (n, k, starts, finishes, limit, cap, normal, retry)).fetchone()

        for n in (-(2**63), -1, 0, normal-1, normal, normal+1, repo_max-1, repo_max,
                  repo_max+retry, repo_max+retry+1, limit-3, limit-2, limit-1, limit):
            for k in (-(2**63), -1, 0, 1, cap-1, cap, cap+1, 65_535, 65_536, limit-2, limit):
                for b, f in ((0, 0), (1, 0), (0, 1), (2, 0), (16, 16), (32, 0), (33, 0), (0, 32)):
                    expect = (0 <= n < normal and 0 <= f <= k <= cap and b+f <= 32
                              and k-f+b <= cap and n+1+2+(k-f+b)+retry < limit,
                              0 <= n and n+1+cap+1+retry < limit,
                              0 <= n and 0 <= k and n+2+k < limit,
                              0 <= n and 0 <= k and n+1+k < limit)
                    if guards(n, k, b, f) != expect:
                        raise RuntimeError(f"Incorrect recovery admission for {(n, k, b, f)}")
        old = normal-2
        pending = db.execute(count, (old,)).fetchone()[0]
        if pending != cap-1 or not guards(old, pending, 1, 0)[0]:
            raise RuntimeError("Pending operations on distinct control ordinals were miscounted")
        db.execute("INSERT INTO begins VALUES (4096,0,?)", (old,))
        current = db.execute(count, (old+1,)).fetchone()[0]
        if (current != cap or guards(old+1, current, 1, 0)[0]
                or not guards(old+1, pending, 1, 0)[0]):
            raise RuntimeError("Losing writer reused a stale open count")
        for row in ((1, 0, 2, 9000), (1, 1, 1, 9001), (1, 1, 2, 1), (1, 1, 2, old+1)):
            db.execute("INSERT INTO finals VALUES (?,?,?,?)", row)
            if db.execute(count, (old+1,)).fetchone() != (cap,):
                raise RuntimeError("Wrong, early or post-prefix finalization removed an operation")
        db.execute("INSERT INTO finals VALUES (1,1,2,9002)")
        current = db.execute(count, (old+1,)).fetchone()[0]
        if current != cap-1 or not guards(old+1, current, 1, 0)[0]:
            raise RuntimeError("A matching finalization failed to free the last slot")
    print("PASS SQLite control and Repository budgets  cap 4096, 32 entries, collision, margin 4096",
          flush=True)


def check_inherited_sync():
    """§3.1 Step 3b. Compute the missing set on full operation identity, before packing."""
    limit = 2**63 - 1
    cap = margin = 4096
    last = limit - 2 - cap - margin
    pairs = 262_176
    with closing(sqlite3.connect(":memory:", isolation_level=None)) as db:
        db.executescript("""
            CREATE TABLE history(op INTEGER PRIMARY KEY, subject INTEGER NOT NULL,
                begin_ord INTEGER NOT NULL UNIQUE, final_ord INTEGER) STRICT;
            CREATE INDEX outstanding ON history(final_ord) WHERE final_ord IS NULL;
            CREATE TABLE syncs(op INTEGER, subject INTEGER, begin_ord INTEGER,
                ordinal INTEGER NOT NULL, PRIMARY KEY(op,subject,begin_ord)) STRICT;
            CREATE VIEW missing AS
                SELECT h.op,h.subject,h.begin_ord FROM history h
                WHERE h.final_ord IS NULL AND NOT EXISTS (
                    SELECT 1 FROM syncs s WHERE (s.op,s.subject,s.begin_ord) =
                        (h.op,h.subject,h.begin_ord));
        """)
        db.execute("""
            WITH RECURSIVE seq(i) AS (VALUES(0) UNION ALL SELECT i+1 FROM seq WHERE i+1<?)
            INSERT INTO history SELECT i+1,i+1,3*i+1,3*i+2 FROM seq
        """, (pairs,))
        created = pairs * 3

        def missing():
            return db.execute("SELECT count(*) FROM missing").fetchone()[0]

        def room(cursor, count):
            return db.execute("SELECT ?1>=0 AND ?2 BETWEEN 0 AND 4096 AND ?1<?3-1-?2",
                              (cursor, count, limit)).fetchone() == (1,)

        wrong, correct = db.execute("""
            SELECT (count(*)+31)/32,count(*) FILTER(WHERE final_ord>=? OR final_ord IS NULL)
            FROM history
        """, (created,)).fetchone()
        if (wrong, correct, missing()) != (8193, 0, 0) or last + wrong + 1 != limit:
            raise RuntimeError("The backfill control no longer distinguishes the two charges")
        if not room(last+margin, 0):
            raise RuntimeError("Pre-creation denials charged against the Repository budget")
        db.execute("""
            WITH RECURSIVE seq(i) AS (VALUES(0) UNION ALL SELECT i+1 FROM seq WHERE i+1<?1)
            INSERT INTO history SELECT ?2+i+1,?2+i+1,?3+2+2*i,NULL FROM seq
        """, (cap, pairs, created))
        if (missing() != cap or not room(last+margin, cap) or room(last+margin+1, cap)
                or room(last, cap+1) or room(-1, 0)):
            raise RuntimeError("Incorrect missing-operation or interruption boundary")
        # A committed collision winner pays for 32 operations. One ordinal
        # suffices, but the prior guard must have reserved for all 32.
        db.execute("BEGIN")
        db.execute("INSERT INTO syncs SELECT *,? FROM missing ORDER BY op LIMIT 32", (last,))
        if missing() != cap-32:
            raise RuntimeError("The entire winning frame must be projected")
        db.execute("ROLLBACK")
        if missing() != cap:
            raise RuntimeError("An abandoned projection consumed coverage")
        db.execute("INSERT INTO syncs SELECT *,? FROM missing ORDER BY op LIMIT 32", (last,))
        if missing() != cap-32 or not room(last+margin+1, missing()):
            raise RuntimeError("Replayed payments did not survive the rescan")
        for field in ("subject", "begin_ord"):
            db.execute("SAVEPOINT stale")
            db.execute(f"UPDATE syncs SET {field}={field}+1 WHERE op=?", (pairs+1,))
            if missing() != cap-31:
                raise RuntimeError("A different operation consumed the missing entry")
            db.execute("ROLLBACK TO stale")
            db.execute("RELEASE stale")
        db.execute("INSERT INTO syncs SELECT *,?+1+(op-?)/32 FROM missing", (last, pairs+33))
        if missing() or db.execute("SELECT count(*) FROM syncs").fetchone() != (cap,):
            raise RuntimeError("A paid operation was lost or inherited work was backfilled")
    print("PASS SQLite credited restore  262176 inherited, 4096 open, 32 syncs per frame, rescan and margin",
          flush=True)


def check_upload_sessions():
    """Exercise all-or-nothing renewal and registration for both kinds of staged L0 Pack."""
    with closing(sqlite3.connect(":memory:", isolation_level=None)) as db:
        db.executescript("""
            CREATE TABLE upload_sessions(owner INTEGER PRIMARY KEY, created_at INTEGER, expires_at INTEGER);
            CREATE TABLE pending_uploads(physical_key TEXT PRIMARY KEY, kind TEXT, owner INTEGER,
                expires_at INTEGER, CHECK((kind='Session' AND expires_at IS NOT NULL)
                                       OR (kind='Plan' AND expires_at IS NULL)));
            CREATE TABLE deleting_packs(physical_key TEXT PRIMARY KEY);
            CREATE TABLE pack_segments(physical_key TEXT PRIMARY KEY, tier TEXT, state TEXT);
            INSERT INTO upload_sessions VALUES(7,0,900);
            INSERT INTO pending_uploads VALUES('data','Session',7,900),('seed','Plan',7,NULL);
            INSERT INTO pack_segments VALUES('base','L0','active');
        """)
        staged = ("data", "tree")

        def attached():
            return dict(db.execute("""
                SELECT physical_key,expires_at FROM pending_uploads
                WHERE kind='Session' AND owner=7 ORDER BY physical_key
            """))

        def attempt(now, renew_to=None):
            db.execute("SAVEPOINT item")
            row = db.execute("""
                SELECT expires_at FROM upload_sessions WHERE owner=7 AND expires_at>? AND NOT EXISTS (
                    SELECT 1 FROM pending_uploads p JOIN deleting_packs d USING(physical_key)
                    WHERE p.kind='Session' AND p.owner=7)
            """, (now,)).fetchone()
            ok = row is not None and attached() == dict.fromkeys(staged, row[0])
            if ok and renew_to is not None:
                db.execute("""
                    UPDATE pending_uploads SET expires_at=?
                    WHERE kind='Session' AND owner=7 AND expires_at>?
                """, (renew_to, now))
                ok = db.execute("""
                    UPDATE upload_sessions SET expires_at=?
                    WHERE owner=7 AND expires_at>? AND expires_at<=? AND ?<=created_at+1800000 AND created_at<9223372036852975807
                """, (renew_to, now, renew_to, renew_to)).rowcount == 1
            elif ok:
                inserted = db.execute("""
                    INSERT INTO pack_segments
                    SELECT physical_key,'L0','active' FROM pending_uploads
                    WHERE kind='Session' AND owner=7 AND expires_at>?
                      AND physical_key NOT IN (SELECT physical_key FROM deleting_packs)
                """, (now,)).rowcount
                ok = inserted == len(staged)
                if ok:
                    db.execute("DELETE FROM pending_uploads WHERE kind='Session' AND owner=7")
                    db.execute("DELETE FROM upload_sessions WHERE owner=7")
            if not ok:
                db.execute("ROLLBACK TO item")
            db.execute("RELEASE item")
            return ok

        def active():
            return {key for key, in db.execute("SELECT physical_key FROM pack_segments WHERE state='active'")}

        def reserve(key, now):
            return db.execute("""
                INSERT INTO pending_uploads
                SELECT ?1,'Session',owner,expires_at FROM upload_sessions
                WHERE owner=7 AND expires_at>?2 AND NOT EXISTS (
                    SELECT 1 FROM deleting_packs WHERE physical_key=?1)
                    AND NOT EXISTS (SELECT 1 FROM pack_segments WHERE physical_key=?1)
            """, (key, now)).rowcount == 1

        # A mode-only edit or deletion needs no new DataPack. Refuse a
        # fenced key before any PUT and again at refresh and registration.
        db.execute("SAVEPOINT tree_only")
        db.execute("DELETE FROM pending_uploads WHERE physical_key='data'")
        staged = ("tree",)
        db.execute("INSERT INTO deleting_packs VALUES('tree')")
        if reserve("tree", 1) or reserve("base", 1) or attached():
            raise RuntimeError("TreePack reservation crossed a deletion fence")
        db.execute("ROLLBACK TO tree_only")
        db.execute("DELETE FROM pending_uploads WHERE physical_key='data'")
        if not reserve("tree", 1) or not attempt(700, 1_800_000) or not attempt(1_799_999):
            raise RuntimeError("Tree-only Upload session failed")
        if active() != {"base", "tree"} or attached():
            raise RuntimeError("Tree-only registration changed unrelated Packs")
        db.execute("ROLLBACK TO tree_only")
        db.execute("RELEASE tree_only")
        staged = ("data", "tree")
        if attempt(1) or active() != {"base"}:
            raise RuntimeError("DataPack-only custody admitted a server-derived TreePack")
        if not reserve("tree", 1):
            raise RuntimeError("TreePack was not reserved before staging")
        # These are independent histories from the same live state. Discard
        # each branch before a different observation of the original session.
        db.execute("SAVEPOINT cap_case")
        if not attempt(700, 900) or attempt(700, 899) or attached() != dict.fromkeys(staged, 900):
            raise RuntimeError("Equal expiry rejected or shorter renewal took effect")
        if attempt(899, 1_800_001) or attempt(900, 1_800_000) or attached() != dict.fromkeys(staged, 900):
            raise RuntimeError("Session expiry or the absolute cap was ignored")
        db.execute("ROLLBACK TO cap_case")
        db.execute("RELEASE cap_case")
        db.execute("SAVEPOINT expired_case")
        db.execute("UPDATE pending_uploads SET expires_at=500 WHERE physical_key='tree'")
        if attempt(500, 1_800_000) or attempt(500) or attached()["tree"] != 500:
            raise RuntimeError("Lapsed reservation was revived or used")
        # Independent live case. No application operation repairs the expired row.
        db.execute("ROLLBACK TO expired_case")
        db.execute("RELEASE expired_case")
        db.execute("SAVEPOINT renewal_fence")
        db.execute("INSERT INTO deleting_packs VALUES('data')")
        if attempt(700, 1_800_000) or attached() != dict.fromkeys(staged, 900):
            raise RuntimeError("Renewal crossed a deletion fence")
        db.execute("ROLLBACK TO renewal_fence")
        db.execute("RELEASE renewal_fence")
        if not attempt(700, 1_800_000) or attached() != dict.fromkeys(staged, 1_800_000):
            raise RuntimeError("Refresh failed to extend all reservations")
        db.execute("SAVEPOINT fence_case")
        db.execute("INSERT INTO deleting_packs VALUES('tree')")
        if attempt(1_750_000) or active() != {"base"} or len(attached()) != 2:
            raise RuntimeError("Fenced key admitted or sibling key half-registered")
        db.execute("ROLLBACK TO fence_case")
        db.execute("RELEASE fence_case")
        db.execute("SAVEPOINT deadline_case")
        if attempt(1_800_000):
            raise RuntimeError("Registration at expiry was accepted")
        db.execute("ROLLBACK TO deadline_case")
        db.execute("RELEASE deadline_case")
        if not attempt(1_799_999) or attempt(1_799_999):
            raise RuntimeError("Deadline or single-use rule failed")
        if db.execute("SELECT * FROM pending_uploads").fetchall() != [("seed", "Plan", 7, None)]:
            raise RuntimeError("Session touched non-expiring Plan custody")
        db.executescript("""
            BEGIN IMMEDIATE;
            INSERT INTO pack_segments SELECT physical_key,'L2','active' FROM pending_uploads
            WHERE kind='Plan' AND owner=7 AND expires_at IS NULL;
            DELETE FROM pending_uploads WHERE kind='Plan' AND owner=7;
            COMMIT;
        """)
        if active() != {"base", "data", "tree", "seed"}:
            raise RuntimeError("Additive SeedPack displaced an earlier Pack")
    print("PASS SQLite Upload session  tree-only and mixed custody, renewals, fences and additive L2",
          flush=True)


def check_window_projection():
    """An eight-Change landing projects lineage, tip, pins and cursor together."""
    with tempfile.TemporaryDirectory(prefix="wvn-window-") as work, \
            closing(sqlite3.connect(Path(work) / "wal.db", isolation_level=None)) as db, \
            closing(sqlite3.connect(Path(work) / "wal.db", isolation_level=None)) as reader:
        db.executescript("""
            PRAGMA journal_mode=WAL;
            PRAGMA synchronous=FULL;
            CREATE TABLE journal_shard_cursors(shard_id TEXT PRIMARY KEY, applied_journal_len INTEGER NOT NULL);
            INSERT INTO journal_shard_cursors VALUES ('repo:a', 3);
            CREATE TABLE revisions(id INTEGER PRIMARY KEY, base INTEGER, is_batch_tip INTEGER,
                CHECK(id<>base));
            CREATE TABLE branches(name TEXT PRIMARY KEY, tip INTEGER NOT NULL);
            INSERT INTO branches VALUES('main',0);
            CREATE TABLE landing_reservations(change_id INTEGER PRIMARY KEY, checked_journal_len INTEGER);
            CREATE TABLE pin(physical_key TEXT PRIMARY KEY);
            CREATE TABLE event_outbox(landing_id INTEGER PRIMARY KEY);
        """)
        db.executemany("INSERT INTO landing_reservations VALUES(?,3)", ((i,) for i in range(1, 9)))

        def state(conn):
            return (cursors(conn)["repo:a"], conn.execute("SELECT tip FROM branches").fetchone()[0],
                    tuple(conn.execute("SELECT * FROM revisions ORDER BY id")),
                    *(conn.execute(f"SELECT count(*) FROM {table}").fetchone()[0]
                      for table in ("landing_reservations", "pin", "event_outbox")))

        lineage = tuple((i, i-1, int(i == 8)) for i in range(1, 9))
        prior = (3, 0, (), 8, 0, 0)
        after = (4, 8, lineage, 0, 1, 1)
        reader.execute("BEGIN")
        if state(reader) != prior:
            raise RuntimeError("Incorrect L1 reservation cut")
        for fail in (True, False):
            db.execute("BEGIN IMMEDIATE")
            db.executemany("INSERT INTO revisions VALUES(?,?,?)", lineage)
            db.execute("INSERT INTO pin VALUES('p')")
            db.execute("UPDATE branches SET tip=8 WHERE name='main' AND tip=0")
            db.execute("DELETE FROM landing_reservations WHERE checked_journal_len=3")
            db.execute("INSERT INTO event_outbox VALUES(19)")
            moved = db.execute("""
                UPDATE journal_shard_cursors SET applied_journal_len=applied_journal_len+1
                WHERE shard_id='repo:a' AND applied_journal_len=3
            """).rowcount
            if moved != 1 or state(db) != after or state(reader) != prior:
                raise RuntimeError("Partial window exposed outside its transaction")
            db.execute("ROLLBACK" if fail else "COMMIT")
            if state(db) != (prior if fail else after) or state(reader) != prior:
                raise RuntimeError("L3 crash or successful projection split the window")
        reader.execute("COMMIT")
        if state(reader) != after:
            raise RuntimeError("Window projection was incomplete")
        if db.execute("UPDATE journal_shard_cursors SET applied_journal_len=4 "
                      "WHERE shard_id='repo:a' AND applied_journal_len=3").rowcount:
            raise RuntimeError("A duplicate CommitLanding could advance the same cursor twice")
    print("PASS SQLite Landing  eight Revisions, one tip and cursor, failed projection and replay",
          flush=True)


def check_reservation_sweep():
    """Timeout/startup inspection, projection before release and a losing abort PUT."""
    with closing(sqlite3.connect(":memory:", isolation_level=None)) as db:
        db.executescript("""
            CREATE TABLE reservations(id INTEGER PRIMARY KEY, checked INTEGER, expires INTEGER) STRICT;
            CREATE TABLE projected(ordinal INTEGER PRIMARY KEY, kind TEXT, id INTEGER) STRICT;
            CREATE TABLE changes(id INTEGER PRIMARY KEY, is_frozen INTEGER) STRICT;
        """)
        release = """
            DELETE FROM reservations WHERE id=7 AND checked=?1
              AND EXISTS(SELECT 1 FROM projected p WHERE p.ordinal=checked
                         AND p.kind IN ('CommitLanding','AbortLanding') AND p.id=reservations.id)
        """
        for boot, now in ((0, 9), (0, 10), (0, 11), (1, 9)):
            for event in ("CommitLanding", "AbortLanding", "empty", "race", "other", "RepoBarrier"):
                db.executescript("""
                    DELETE FROM reservations;
                    DELETE FROM projected;
                    DELETE FROM changes;
                    INSERT INTO reservations VALUES(7,3,10);
                    INSERT INTO changes VALUES(1,1),(2,1);
                """)
                observed = db.execute("SELECT checked FROM reservations WHERE ?1 OR ?2>=expires",
                                      (boot, now)).fetchone()
                if bool(observed) != bool(boot or now >= 10):
                    raise RuntimeError("Incorrect reservation sweep boundary")
                if not observed:
                    continue
                cursor, = observed
                if db.execute(release, (cursor,)).rowcount:
                    raise RuntimeError("Blind reservation release")
                # One abstract off-lock conditional object creation. A
                # competing commit can beat the abort after the empty read.
                log = {} if event in ("empty", "race") else {cursor: (event, 7)}
                if cursor not in log:
                    if event == "race":
                        log[cursor] = ("CommitLanding", 7)
                    log.setdefault(cursor, ("AbortLanding", 7))
                actual = log[cursor]
                if db.in_transaction or actual[0] != {"race": "CommitLanding",
                                                      "empty": "AbortLanding"}.get(event, event):
                    raise RuntimeError("Sweeper failed to read back the winning frame")
                db.execute("BEGIN IMMEDIATE")
                db.execute("INSERT INTO projected VALUES(?,?,?)", (cursor, *actual))
                if event == "other":
                    # Project and rebind a successfully revalidated retry.
                    # check_landing_rebind covers expiry and failures.
                    db.execute("UPDATE reservations SET checked=4 WHERE checked=3 AND id=7")
                released = db.execute(release, (cursor,)).rowcount
                if released:
                    db.execute("UPDATE changes SET is_frozen=0")
                if bool(released) != (actual[0] in ("CommitLanding", "AbortLanding")):
                    raise RuntimeError("Release did not match the projected reservation")
                db.execute("ROLLBACK")
                if (db.execute("SELECT * FROM reservations").fetchall() != [(7, 3, 10)]
                        or db.execute("SELECT sum(is_frozen) FROM changes").fetchone() != (2,)
                        or db.execute("SELECT * FROM projected").fetchall()):
                    raise RuntimeError("Crash separated landing projection from the release")
                db.execute("BEGIN IMMEDIATE")
                db.execute("INSERT INTO projected VALUES(?,?,?)", (cursor, *actual))
                if event == "other":
                    db.execute("UPDATE reservations SET checked=4")
                    db.execute("INSERT INTO projected VALUES(4,'CommitLanding',7)")
                if db.execute(release, (cursor,)).rowcount != released:
                    raise RuntimeError("Old inspector cleared a newer reservation")
                if released:
                    db.execute("UPDATE changes SET is_frozen=0")
                db.execute("COMMIT")
                if db.execute("SELECT sum(is_frozen) FROM changes").fetchone() != (0 if released else 2,):
                    raise RuntimeError("Commit separated the freeze from the matching reservation")
    print("PASS SQLite reservation sweep  startup, timeout, collision, cursor rebind and rollback", flush=True)


def check_landing_rebind():
    """§3.3 L2. A stale inspector cannot undo a durable retry, even after restart."""
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "landing.db"
        with closing(sqlite3.connect(path, isolation_level=None)) as db:
            db.executescript("""
                PRAGMA journal_mode=WAL;
                PRAGMA synchronous=FULL;
                CREATE TABLE reservations(repo INTEGER,id INTEGER,checked INTEGER NOT NULL,
                    decided INTEGER NOT NULL,due INTEGER NOT NULL, PRIMARY KEY(repo,id)) STRICT;
                CREATE TABLE frames(repo INTEGER,n INTEGER,pos INTEGER,kind TEXT NOT NULL,id INTEGER,
                    PRIMARY KEY(repo,n,pos)) STRICT;
                CREATE TABLE frozen(repo INTEGER,id INTEGER,change_id INTEGER,
                    PRIMARY KEY(repo,id,change_id)) STRICT;
                CREATE TRIGGER thaw AFTER DELETE ON reservations
                    BEGIN DELETE FROM frozen WHERE repo=OLD.repo AND id=OLD.id; END;
                INSERT INTO reservations VALUES(1,7,3,8,10),(2,7,3,8,10),(1,8,3,8,10);
                INSERT INTO frozen VALUES(1,7,41),(1,7,42),(2,7,41),(1,8,43);
            """)
            # pos=0 witnesses a completely projected frame. Partial writes
            # are invisible across the Write-Actor's transaction boundary.
            guard = """
                WHERE (repo,id,checked) = (:repo,:id,:old) AND :next > :old
                AND (SELECT count(*) FROM frames f WHERE f.repo=:repo AND f.pos=0
                       AND f.n>=:old AND f.n<:next)=:next-:old
                AND NOT EXISTS (SELECT 1 FROM frames f WHERE f.repo=:repo
                       AND f.n>=:old AND f.n<:next AND (f.kind='RepoBarrier' OR
                         (f.id=:id AND f.kind IN ('CommitLanding','AbortLanding'))))
            """
            # 'valid' is the verdict after replay at the new decision time.
            replace = ("UPDATE reservations SET checked=:next,decided=:now,due=:now+:duration "
                       + guard + " AND :valid AND :now>=decided AND :duration>=0"
                       " AND :now<9223372036854775807-:duration")
            reject = "DELETE FROM reservations " + guard + " AND NOT :valid"
            params = dict(repo=1, id=7, old=3, next=6, now=11, duration=2, valid=1)
            rows = [(1, 3, 0, "Other", None), (1, 3, 1, "CommitLanding", 8),
                    (1, 4, 0, "SyncControl", None), (1, 5, 0, "Other", None)]
            insert = "INSERT INTO frames VALUES(?,?,?,?,?)"
            read = "SELECT checked,decided,due FROM reservations WHERE repo=1 AND id=7"
            for bad in (rows[:2] + rows[3:], rows[:2] + [(2, 4, 0, "Other", None)] + rows[3:],
                        rows + [(1, 5, 1, "RepoBarrier", None)],
                        rows + [(1, 3, 2, "CommitLanding", 7)], rows + [(1, 4, 1, "AbortLanding", 7)]):
                db.execute("BEGIN IMMEDIATE")
                db.executemany(insert, bad)
                if (db.execute(replace, params).rowcount
                        or db.execute(reject, params | {"valid": 0}).rowcount):
                    raise RuntimeError("Gap, barrier or matching Landing mistaken for unrelated replay")
                db.execute("ROLLBACK")
            for valid in (0, 1):
                db.execute("BEGIN IMMEDIATE")
                db.executemany(insert, rows)
                for bad in ({"now": 7}, {"now": 2**63 - 3}, {"old": 2}, {"next": 3}):
                    if db.execute(replace, params | bad).rowcount:
                        raise RuntimeError("Stale, overflowing or unprojected rebind")
                checked = params | {"valid": valid}
                changes = (db.execute(replace, checked).rowcount, db.execute(reject, checked).rowcount)
                if changes != (valid, 1 - valid):
                    raise RuntimeError("Decision did not follow post-projection revalidation")
                if db.execute("SELECT count(*) FROM frozen").fetchone() != (2 + 2 * valid,):
                    raise RuntimeError("Reservation changed another Repository or Landing")
                with closing(sqlite3.connect(path)) as actor:
                    if actor.execute(read).fetchone() != (3, 8, 10) or actor.execute("SELECT 1 FROM frames").fetchone():
                        raise RuntimeError("Retry became visible before durable projection")
                db.execute("ROLLBACK")
                if db.execute(read).fetchone() != (3, 8, 10):
                    raise RuntimeError("Lost reservation after collision rollback")
            db.execute("BEGIN IMMEDIATE")
            db.executemany(insert, rows)
            if db.execute(replace, params).rowcount != 1:
                raise RuntimeError("Missing durably rebound retry")
            db.execute("COMMIT")
        with closing(sqlite3.connect(path, isolation_level=None)) as db:
            # At this point the caller can offer CommitLanding at 6.
            if db.execute(read).fetchone() != (6, 11, 13) or db.execute("SELECT count(*) FROM frames").fetchone() != (4,):
                raise RuntimeError("Reservation tuple did not survive reopen")
            db.execute("BEGIN IMMEDIATE")
            if db.execute(reject, params | {"valid": 0}).rowcount or db.execute(replace, params).rowcount:
                raise RuntimeError("Late completion cleared or rebound a live successor")
            db.execute(insert, (1, 6, 0, "AbortLanding", 7))
            clear = """
                DELETE FROM reservations WHERE (repo,id,checked)=(1,7,?)
                  AND EXISTS(SELECT 1 FROM frames f WHERE f.repo=reservations.repo
                      AND f.id=reservations.id AND f.n=checked AND f.kind='AbortLanding')
            """
            if [db.execute(clear, (n,)).rowcount for n in (3, 6, 6)] != [0, 1, 0]:
                raise RuntimeError("Incorrect compare-and-clear on restart")
            db.execute("COMMIT")
            if set(db.execute("SELECT repo,id,change_id FROM frozen")) != {(2, 7, 41), (1, 8, 43)}:
                raise RuntimeError("Thaw was not scoped to the released hold")
    print("PASS SQLite Landing rebind  projected suffix, revalidation, replacement, WAL rollback and stale sweep", flush=True)


def check_report_delivery():
    """§7.2. Match all signed attempt projections and the live admission in one transaction."""
    with closing(sqlite3.connect(":memory:", isolation_level=None)) as db:
        db.executescript("""
            CREATE TABLE entries(repo INTEGER, branch INTEGER, id INTEGER, admission INTEGER NOT NULL,
                head INTEGER NOT NULL, parent INTEGER, status TEXT NOT NULL, blocked INTEGER NOT NULL,
                PRIMARY KEY(repo,branch,id)) STRICT;
            INSERT INTO entries VALUES (1,4,3,7,30,NULL,'Queued',0),(1,4,4,9,40,3,'Queued',0),
                (1,4,5,10,50,4,'Queued',0),(1,4,6,11,60,NULL,'Queued',0),
                (1,5,4,12,40,3,'Queued',0),(2,4,4,9,40,3,'Queued',0);
            CREATE TABLE reports(repo INTEGER NOT NULL, branch INTEGER NOT NULL,
                target INTEGER NOT NULL, admission INTEGER NOT NULL, head INTEGER NOT NULL,
                base INTEGER NOT NULL, check_id INTEGER NOT NULL, digest INTEGER NOT NULL,
                attempt INTEGER NOT NULL, outer_attempt INTEGER NOT NULL, verified INTEGER NOT NULL) STRICT;
            CREATE TABLE events(repo INTEGER, branch INTEGER, id INTEGER, status TEXT) STRICT;
            CREATE TRIGGER notify AFTER UPDATE OF status ON entries
                BEGIN INSERT INTO events VALUES(NEW.repo,NEW.branch,NEW.id,NEW.status); END;
        """)
        # verified covers signature, dispatch binding, direct execution on
        # the two actual Trees, diagnostic outcome and deterministic failure.
        sql = """
            WITH RECURSIVE descendants(repo,branch,id) AS (
                SELECT repo,branch,id FROM entries e WHERE (e.repo,e.branch,e.id)=(1,4,3)
                    AND e.status='Queued' AND e.head=30 AND e.admission=:current
                    AND e.admission>=1 AND e.admission<9223372036854775807
                    AND :healthy AND (SELECT count(*) FROM reports)=:retries+1
                    AND (SELECT count(DISTINCT attempt) FROM reports)=:retries+1
                    AND NOT EXISTS (SELECT 1 FROM reports r
                        WHERE (r.repo,r.branch,r.target,r.admission,r.head,r.base,r.check_id,
                               r.digest,r.attempt,r.verified) !=
                              (e.repo,e.branch,e.id,e.admission,e.head,80,11,17,r.outer_attempt,1))
                UNION
                SELECT e.repo,e.branch,e.id FROM entries e JOIN descendants d
                    ON (e.repo,e.branch,e.parent)=(d.repo,d.branch,d.id))
            UPDATE entries SET status=CASE WHEN id=3 THEN 'NeedsRepair' ELSE 'Approved' END,
                               blocked=(id!=3)
              WHERE status='Queued' AND (repo,branch,id) IN (SELECT * FROM descendants)
            RETURNING repo,branch,id,status,blocked
        """
        expected = {(1, 4, 3, "NeedsRepair", 0), (1, 4, 4, "Approved", 1), (1, 4, 5, "Approved", 1)}
        first = (1, 4, 3, 7, 30, 80, 11, 17, 1, 1, 1)
        second = first[:8] + (2, 2, 1)

        def deliver(rows, active=False, status="Queued", head=30, admission=7,
                    current=7, healthy=1, retries=1):
            db.execute("SAVEPOINT branch")
            db.execute("UPDATE entries SET status=?,head=?,admission=? WHERE id=3", (status, head, admission))
            db.executemany("INSERT INTO reports VALUES(?,?,?,?,?,?,?,?,?,?,?)", rows)
            db.execute("DELETE FROM events")
            args = dict(current=current, healthy=healthy, retries=retries)
            if set(db.execute(sql, args)) != (expected if active else set()):
                raise RuntimeError("Failure projection did not match the live stack")
            if db.execute(sql, args).fetchall():
                raise RuntimeError("A duplicate failure changed the parent or descendants")
            want = sorted(row[:-1] for row in expected) if active else []
            if sorted(db.execute("SELECT * FROM events")) != want:
                raise RuntimeError("A no-op report emitted a queue mutation")
            db.execute("ROLLBACK TO branch")
            db.execute("RELEASE branch")

        for index in range(len(second)):
            bad = list(second)
            bad[index] += 1
            deliver([first, bad])
        deliver([first, second], True)
        deliver([first], True, retries=0)
        deliver([first, second], retries=0)
        deliver([first, second], healthy=0)
        deliver([first, first])
        deliver([first])
        deliver([])
        for status in ("Landed", "Approved", "NeedsRepair"):
            deliver([first, second], status=status)
        deliver([first, second], head=31)
        deliver([first, second], current=None)
        deliver([first, second], admission=8)
        deliver([first, second], admission=8, current=8)
        for value in (0, 8, 2**63 - 1):
            fresh = [x[:3] + (value,) + x[4:] for x in (first, second)]
            deliver([first, fresh[-1]], admission=value, current=value)
            deliver(fresh, value == 8, admission=value, current=value)
    print("PASS SQLite failure reports  nine signed fields, attempt count, live stack and no-op events", flush=True)


def check_queue_restore():
    """§§3.1, 7.2, 8. Separate durable Issue mappings from transient QueueEntries."""
    with closing(sqlite3.connect(":memory:", isolation_level=None)) as db:
        db.executescript("""
            CREATE TABLE counters(repo INTEGER PRIMARY KEY, high INTEGER NOT NULL
              CHECK(high>=0 AND high<9223372036854775807)) STRICT;
            CREATE TABLE assigned(repo INTEGER,key INTEGER,admission INTEGER NOT NULL
              CHECK(admission>=1 AND admission<9223372036854775807),
              PRIMARY KEY(repo,key), UNIQUE(repo,admission)) STRICT;
            CREATE TABLE queue_entries(repo INTEGER,branch INTEGER,change_id INTEGER,admission INTEGER,
              PRIMARY KEY(repo,branch,change_id), UNIQUE(repo,admission)) STRICT;
            INSERT INTO counters VALUES(1,0),(2,0);
        """)
        shard = [(1, 51, 1), (2, 51, 1), (1, 52, 2), (1, 53, 3), (2, 52, 2)]

        def project(repo, key, number):
            if db.execute("""UPDATE counters SET high=?2 WHERE repo=?1
                             AND high<9223372036854775806 AND high=?2-1""",
                          (repo, number)).rowcount != 1:
                return False
            db.execute("INSERT INTO assigned VALUES(?,?,?)", (repo, key, number))
            return True

        def state():
            return tuple(tuple(db.execute("SELECT * FROM " + table + " ORDER BY 1,2"))
                         for table in ("counters", "assigned", "queue_entries"))

        for first in range(4):
            for second in range(3):
                db.execute("SAVEPOINT branch")
                # Independent per-Repository cut. The rest of the journal
                # remains durable even if its Write-Actor never committed.
                suffix = []
                for repo, key, value in shard:
                    if value > (first if repo == 1 else second):
                        suffix.append((repo, key, value))
                        continue
                    if not project(repo, key, value):
                        raise RuntimeError("Bad backup allocator prefix")
                    db.execute("INSERT INTO queue_entries VALUES(?,?,?,?)", (repo, value, 7, value))
                before = state()
                for crash in range(len(suffix)+1):
                    db.execute("SAVEPOINT install")
                    db.execute("DELETE FROM queue_entries")
                    for row in suffix[:crash]:
                        if not project(*row):
                            raise RuntimeError("Bad allocator suffix")
                    db.execute("ROLLBACK TO install")
                    db.execute("RELEASE install")
                    if state() != before:
                        raise RuntimeError("Partial allocator installation survived rollback")
                db.execute("DELETE FROM queue_entries")
                for row in suffix:
                    if not project(*row):
                        raise RuntimeError("Missed durable queue admission")
                expected = (((1, 3), (2, 2)), tuple(sorted(shard)), ())
                if state() != expected:
                    raise RuntimeError("Queue entries survived or the allocator rolled back")
                for repo, key, value in shard:
                    if db.execute("SELECT admission FROM assigned WHERE repo=? AND key=?",
                                  (repo, key)).fetchone() != (value,) or project(repo, key, value):
                        raise RuntimeError("Issue retry reallocated a retired admission")
                if state() != expected or not project(1, 54, 4):
                    raise RuntimeError("Retry materialized a queue entry or blocked fresh admission")
                db.execute("INSERT INTO queue_entries VALUES(1,1,7,4)")
                if db.execute("DELETE FROM queue_entries WHERE repo=1 AND admission<=3").rowcount:
                    raise RuntimeError("Old admission reached a new queue entry")
                db.execute("ROLLBACK TO branch")
                db.execute("RELEASE branch")
        maximum = 2**63 - 1
        db.execute("UPDATE counters SET high=? WHERE repo=1", (maximum-2,))
        if (project(2, 51, 0) or not project(1, 61, maximum-1) or project(1, 62, maximum)
                or db.execute("SELECT high FROM counters WHERE repo=1").fetchone()[0] != maximum-1):
            raise RuntimeError("QueueAdmissionId lower or upper bound violated")
    print("PASS SQLite queue restore  12 vector cuts, every suffix rollback, retries and positive bounded IDs", flush=True)


def check_dispatch_replay():
    """Restore only the outstanding origin and retain irreversible facts across retries."""
    with closing(sqlite3.connect(":memory:", isolation_level=None)) as db:
        db.executescript("""
            CREATE TABLE journal(repo TEXT NOT NULL, kind TEXT NOT NULL
                  CHECK(kind IN ('Check','Regenerate','BuildRelease','DeployStep')),
                job INTEGER NOT NULL, attempt INTEGER NOT NULL, runner INTEGER NOT NULL,
                signer TEXT NOT NULL, request_hash TEXT NOT NULL, origin_generation INTEGER NOT NULL,
                ordinal INTEGER NOT NULL, event TEXT NOT NULL CHECK(event IN ('DispatchJob','SettleJob')),
                dep_id INTEGER, env_id INTEGER, target_release_id INTEGER, external_op_id TEXT,
                terminal_kind TEXT CHECK(terminal_kind IN ('passed','failed','cancelled')),
                CHECK((event='SettleJob')=(terminal_kind IS NOT NULL)),
                CHECK((event='DispatchJob' AND kind='DeployStep')=(dep_id IS NOT NULL)),
                CHECK((dep_id IS NOT NULL)=(env_id IS NOT NULL)),
                CHECK((dep_id IS NOT NULL)=(target_release_id IS NOT NULL)),
                CHECK((dep_id IS NOT NULL)=(external_op_id IS NOT NULL))) STRICT;
            CREATE TABLE check_jobs(repo TEXT, kind TEXT, job INTEGER, attempt INTEGER,
                runner INTEGER, signer TEXT, request_hash TEXT, origin_generation INTEGER,
                dep_id INTEGER, env_id INTEGER, target_release_id INTEGER, external_op_id TEXT,
                state TEXT, PRIMARY KEY(repo,kind,job,attempt)) STRICT;
            CREATE TABLE applied_irreversible_states(repo TEXT, env TEXT, domain TEXT, state_key INTEGER,
                digest TEXT NOT NULL, ordinal INTEGER, expand_only INTEGER,
                PRIMARY KEY(repo,env,domain,state_key));
            INSERT INTO applied_irreversible_states VALUES
                ('a','staging','db_migration',1,'d1',10,1),
                ('a','prod','db_migration',2,'d2',12,0);
        """)
        # Compare the dispatch generation to the original generation bound by
        # settlement, even if recovery has since advanced the frame generation.
        # Earlier and same-frame records are never later terminal evidence.
        replay = """
            INSERT INTO check_jobs
            SELECT d.repo,d.kind,d.job,d.attempt,d.runner,d.signer,d.request_hash,d.origin_generation,
                   d.dep_id,d.env_id,d.target_release_id,d.external_op_id,'uncertain'
            FROM journal d WHERE d.event='DispatchJob' AND NOT EXISTS (
                SELECT 1 FROM journal s WHERE s.event='SettleJob' AND s.ordinal>d.ordinal
                AND (s.repo,s.kind,s.job,s.attempt,s.runner,s.signer,s.request_hash,s.origin_generation)
                  = (d.repo,d.kind,d.job,d.attempt,d.runner,d.signer,d.request_hash,d.origin_generation)
            )
        """
        insert = "INSERT INTO journal VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)"
        absent = (None,) * 4
        binding = (72, 5, 63, "op-17")
        for kind in ("Check", "Regenerate", "BuildRelease", "DeployStep"):
            effect = binding if kind == "DeployStep" else absent
            origin = ("a", kind, 3, 2, 9, "enrolled", "request", 4)
            db.execute("DELETE FROM journal")
            for event in ("DispatchJob", "SettleJob"):
                for mask in range(16):
                    fields = tuple(x if mask & (1 << i) else None for i, x in enumerate(binding))
                    for terminal in (None, "passed", "failed", "cancelled", "running"):
                        valid = ((event == "DispatchJob" and fields == effect and terminal is None)
                                 or (event == "SettleJob" and fields == absent
                                     and terminal in ("passed", "failed", "cancelled")))
                        try:
                            db.execute(insert, (*origin, 3, event, *fields, terminal))
                        except sqlite3.IntegrityError:
                            if valid:
                                raise
                        else:
                            if not valid:
                                raise RuntimeError("Invalid job record variant accepted")
                            db.execute("DELETE FROM journal")
            db.execute(insert, (*origin, 3, "DispatchJob", *effect, None))
            different = ("b", "Check" if kind != "Check" else "DeployStep", 0, 1, 8, "old", "other", 5)
            for i in range(9):
                # Eight single-field mutations and one exact identity.
                other = (*origin[:i], *different[i:i+1], *origin[i+1:])
                for ordinal in (2, 3, 4):
                    db.execute("SAVEPOINT branch")
                    db.execute(insert, (*other, ordinal, "SettleJob", *absent, "passed"))
                    expected = [] if other == origin and ordinal > 3 else [
                        (*origin, *effect, "uncertain")]
                    for _ in range(2):
                        db.execute("DELETE FROM check_jobs")
                        db.execute(replay)
                        if db.execute("SELECT * FROM check_jobs").fetchall() != expected:
                            raise RuntimeError("Job recovery confused a dispatch origin or its ordinal")
                    db.execute("ROLLBACK TO branch")
                    db.execute("RELEASE branch")
        try:
            db.execute("INSERT INTO applied_irreversible_states VALUES"
                       "('a','prod','db_migration',2,'other',13,1)")
        except sqlite3.IntegrityError:
            pass
        else:
            raise RuntimeError("Applied state was overwritten with a different digest")
        # A recorded key is immutable even in another shared Environment.
        frozen = """
            SELECT EXISTS(SELECT 1 FROM applied_irreversible_states
                          WHERE repo=? AND domain=? AND state_key=? AND env IN ('staging','prod'))
        """
        for args, want in [(("a", "db_migration", 1), 1), (("a", "db_migration", 2), 1),
                           (("a", "public_contract", 1), 0), (("b", "db_migration", 2), 0)]:
            if db.execute(frozen, args).fetchone() != (want,):
                raise RuntimeError("Tier 3 lookup ignored a shared Environment or mixed domains")
        blocked = """
            SELECT EXISTS(SELECT 1 FROM applied_irreversible_states
                          WHERE repo=? AND env=? AND ordinal>? AND expand_only=0)
        """
        for args, want in [(("a", "prod", 11), 1), (("a", "prod", 12), 0),
                           (("a", "staging", 9), 0), (("b", "prod", 11), 0)]:
            if db.execute(blocked, args).fetchone() != (want,):
                raise RuntimeError("Rollback guard used a mismatched Environment or boundary")
    print("PASS SQLite delivery  640 wire variants, 108 origin and ordinal cases, rollback intervals", flush=True)


def check_restore_broadcast():
    """Compare the closed roster and sync ordinals against a staged installation."""
    with closing(sqlite3.connect(":memory:", isolation_level=None)) as db:
        # Projected facts only. Authentication, ordered scans and conditional
        # writes happen outside SQLite. The caller has stopped all traffic.
        db.executescript("""
            CREATE TABLE roster(repo TEXT PRIMARY KEY, created INTEGER NOT NULL);
            INSERT INTO roster VALUES('a',0),('b',3);
            CREATE TABLE revoked(op INTEGER PRIMARY KEY, subject TEXT, begin_at INTEGER, final_at INTEGER);
            INSERT INTO revoked VALUES(7,'signer:7',1,2),(8,'runner:9',2,NULL);
            CREATE TABLE syncs(repo TEXT, op INTEGER, subject TEXT, begin_at INTEGER, ordinal INTEGER);
            INSERT INTO syncs VALUES('a',7,'signer:7',1,4),('a',8,'runner:9',2,5);
            CREATE TABLE barriers(repo TEXT PRIMARY KEY, ordinal INTEGER, install TEXT,
                generation INTEGER, control_begin INTEGER);
            INSERT INTO barriers VALUES('a',6,'new',2,4),('b',1,'new',2,4);
            CREATE TABLE journal_shard_cursors(shard_id TEXT PRIMARY KEY, applied_journal_len INTEGER NOT NULL);
            INSERT INTO journal_shard_cursors VALUES ('control',7),('repo:a',7),('repo:b',2);
        """)
        # A registered after-cut Repository participates even though the
        # backup contained only 'a'. The restore begins at 4 and ends at 6.
        def complete():
            return db.execute("""
                SELECT NOT EXISTS (
                    SELECT 1 FROM roster r
                    LEFT JOIN barriers b ON b.repo=r.repo
                    LEFT JOIN journal_shard_cursors c ON c.shard_id='repo:'||r.repo
                    WHERE r.created>=4 OR b.repo IS NULL OR b.install IS NOT 'new'
                        OR b.generation IS NOT 2 OR b.control_begin IS NOT 4
                        OR b.ordinal IS NULL OR b.ordinal<0
                        OR c.applied_journal_len IS NOT b.ordinal+1
                ) AND NOT EXISTS (
                    SELECT 1 FROM barriers b WHERE NOT EXISTS (
                        SELECT 1 FROM roster r WHERE r.repo=b.repo)
                ) AND NOT EXISTS (
                    SELECT 1 FROM revoked v
                    WHERE v.final_at IS NULL OR v.final_at<=v.begin_at OR v.final_at>=6
                        OR EXISTS (
                            SELECT 1 FROM barriers b JOIN roster r USING(repo)
                            WHERE r.created=v.final_at OR (r.created<v.final_at AND NOT EXISTS (
                                SELECT 1 FROM syncs s WHERE s.repo=b.repo
                                  AND (s.op,s.begin_at,s.subject)=(v.op,v.begin_at,v.subject)
                                  AND s.ordinal>=0 AND s.ordinal<b.ordinal)))
                ) AND NOT EXISTS (
                    SELECT 1 FROM syncs s WHERE NOT EXISTS (
                        SELECT 1 FROM roster r JOIN barriers b USING(repo), revoked v
                        WHERE r.repo=s.repo AND v.final_at>r.created
                        AND (s.op,s.begin_at,s.subject)=(v.op,v.begin_at,v.subject)
                        AND 0<=s.ordinal AND s.ordinal<b.ordinal)
                ) AND (SELECT applied_journal_len FROM journal_shard_cursors
                       WHERE shard_id='control') IS 7
                  AND (SELECT count(*) FROM journal_shard_cursors)=(SELECT count(*)+1 FROM roster)
            """).fetchone() == (1,)

        if complete():
            raise RuntimeError("Incomplete broadcast could reopen")
        db.execute("UPDATE revoked SET final_at=5 WHERE op=8")
        if complete():
            raise RuntimeError("BeginRevoke roster omitted a new Repository")
        db.execute("INSERT INTO syncs VALUES('b',8,'runner:9',2,0)")
        if not complete():
            raise RuntimeError("Complete pre-barrier broadcast could not reopen")
        for defect in (
            "UPDATE revoked SET final_at=3 WHERE op=7",
            "DELETE FROM syncs WHERE repo='a' AND op=7",
            "INSERT INTO syncs VALUES('b',7,'signer:7',1,0)",
            "INSERT INTO syncs VALUES('b',8,'runner:1',2,0)",
            "UPDATE syncs SET ordinal=2 WHERE repo='b'",
            "UPDATE syncs SET ordinal=1 WHERE repo='b'",
            "UPDATE syncs SET begin_at=1 WHERE repo='a'",
            "UPDATE syncs SET op=9 WHERE repo='a'",
            "UPDATE syncs SET subject='signer:9' WHERE repo='b'",
            "UPDATE barriers SET control_begin=3 WHERE repo='a'",
            "UPDATE barriers SET generation=1 WHERE repo='b'",
            "UPDATE barriers SET install='old' WHERE repo='b'",
            "INSERT INTO roster VALUES('c',4)",
            "INSERT INTO barriers VALUES('c',0,'new',2,4)",
            "UPDATE revoked SET final_at=NULL",
            "UPDATE revoked SET final_at=6",
            "UPDATE revoked SET final_at=2",
            "UPDATE journal_shard_cursors SET applied_journal_len=3 WHERE shard_id='repo:b'",
            "DELETE FROM journal_shard_cursors WHERE shard_id='control'",
            "DELETE FROM barriers WHERE repo='b'",
        ):
            db.execute("SAVEPOINT defect")
            db.execute(defect)
            if complete():
                raise RuntimeError(f"Stale staged projection accepted after {defect}")
            db.execute("ROLLBACK TO defect")
            db.execute("RELEASE defect")
        if not complete():
            raise RuntimeError("Failed projection contaminated a sibling")
    print("PASS SQLite restore broadcast  inherited or exact pre-barrier operation, references and cursors",
          flush=True)


def check_reopen_suffix():
    """A valid old installation is a floor for a new startup, even with no later restore."""
    with closing(sqlite3.connect(":memory:", isolation_level=None)) as db:
        # The three installation identities agree on C_f = 6. The current
        # scan has more control frames. IDs and subjects are authenticated.
        db.executescript("""
            CREATE TABLE roster(repo TEXT PRIMARY KEY, created INTEGER NOT NULL) STRICT;
            INSERT INTO roster VALUES('a',0),('b',7);
            CREATE TABLE cursor(shard TEXT PRIMARY KEY, projected INTEGER NOT NULL) STRICT;
            INSERT INTO cursor VALUES('control',10),('a',7),('b',1);
            CREATE TABLE started(op INTEGER PRIMARY KEY, subject TEXT NOT NULL, pos INTEGER NOT NULL) STRICT;
            INSERT INTO started VALUES(31,'runner:9',8),(32,'runner:9',9);
            CREATE TABLE done(op INTEGER PRIMARY KEY, subject TEXT NOT NULL,
                begin_at INTEGER NOT NULL, pos INTEGER NOT NULL) STRICT;
            CREATE TABLE syncs(repo TEXT NOT NULL, op INTEGER NOT NULL, subject TEXT NOT NULL,
                begin_at INTEGER NOT NULL, pos INTEGER NOT NULL, PRIMARY KEY(repo,op)) STRICT;
            INSERT INTO syncs VALUES('a',31,'runner:9',8,6),('b',31,'runner:9',8,0);
            CREATE TABLE inherited(repo TEXT NOT NULL, op INTEGER NOT NULL, subject TEXT NOT NULL,
                begin_at INTEGER NOT NULL, PRIMARY KEY(repo,op)) STRICT;
        """)

        def can_serve(end):
            # end is the current verified length of the control shard.
            # The first conjunct independently checks that SQLite applied it.
            return db.execute("""
                SELECT (SELECT projected FROM cursor WHERE shard='control') IS ?1
                  AND NOT EXISTS (
                    SELECT 1 FROM roster r LEFT JOIN cursor c ON c.shard=r.repo
                    WHERE r.created<0 OR r.created>=?1 OR c.projected IS NULL OR c.projected<0)
                  AND NOT EXISTS (
                    SELECT 1 FROM done d LEFT JOIN started s ON s.op=d.op
                    WHERE s.op IS NULL OR (s.subject,s.pos)<>(d.subject,d.begin_at))
                  AND NOT EXISTS (
                    SELECT 1 FROM started s LEFT JOIN done d ON s.op=d.op
                    WHERE s.pos<0 OR d.op IS NULL OR d.pos<=s.pos OR d.pos>=?1
                       OR EXISTS (
                          SELECT 1 FROM roster r JOIN cursor c ON c.shard=r.repo
                          WHERE r.created=d.pos OR (r.created<d.pos AND NOT EXISTS (
                            SELECT 1 FROM syncs y WHERE y.repo=r.repo
                              AND (y.op,y.subject,y.begin_at)=(s.op,s.subject,s.pos)
                              AND y.pos>=0 AND y.pos<c.projected))
                            OR (r.created>d.pos AND NOT EXISTS (
                            SELECT 1 FROM inherited i WHERE i.repo=r.repo
                              AND (i.op,i.subject,i.begin_at)=(s.op,s.subject,s.pos)))))
            """, (end,)).fetchone() == (1,)

        if can_serve(10):
            raise RuntimeError("Matching restore identities hid a later BeginRevoke")
        db.execute("INSERT INTO done VALUES(31,'runner:9',8,10)")
        db.execute("UPDATE cursor SET projected=11 WHERE shard='control'")
        if can_serve(11):
            raise RuntimeError("A completed revocation was reused for a different operation")
        db.executescript("""
            INSERT INTO syncs VALUES('a',32,'runner:9',9,7),('b',32,'runner:9',9,1);
            INSERT INTO done VALUES(32,'runner:9',9,11);
            UPDATE cursor SET projected=12 WHERE shard='control';
        """)
        if can_serve(12):
            raise RuntimeError("Durable sync records were mistaken for projected facts")
        db.execute("UPDATE cursor SET projected=projected+1 WHERE shard<>'control'")
        if not can_serve(12):
            raise RuntimeError("A fully projected control suffix failed to reopen")
        db.executescript("""
            INSERT INTO roster VALUES('c',12);
            INSERT INTO cursor VALUES('c',0);
            UPDATE cursor SET projected=13 WHERE shard='control';
        """)
        if can_serve(13):
            raise RuntimeError("A later Repository missed inherited revocations")
        db.execute("INSERT INTO inherited SELECT 'c',op,subject,pos FROM started")
        if not can_serve(13):
            raise RuntimeError("Complete inheritance did not permit a later Repository")
        for defect in (
            "UPDATE cursor SET projected=7 WHERE shard='control'",
            "DELETE FROM cursor WHERE shard='c'",
            "UPDATE syncs SET begin_at=8 WHERE op=32 AND repo='b'",
            "UPDATE done SET subject='signer:9' WHERE op=31",
            "UPDATE done SET pos=9 WHERE op=32",
            "UPDATE done SET pos=13 WHERE op=32",
            "INSERT INTO done VALUES(33,'runner:9',8,10)",
            "DELETE FROM syncs WHERE repo='b' AND op=31",
            "UPDATE roster SET created=11 WHERE repo='c'",
            "UPDATE inherited SET subject='runner:7' WHERE op=31",
            "DELETE FROM inherited WHERE op=32",
        ):
            db.execute("SAVEPOINT change")
            db.execute(defect)
            if can_serve(13):
                raise RuntimeError(f"Bad restart state accepted after {defect}")
            db.execute("ROLLBACK TO change")
            db.execute("RELEASE change")
        if not can_serve(13):
            raise RuntimeError("Restart mutation affected a later check")
    print("PASS SQLite restart  post-install control suffix, projected syncs and inherited denials",
          flush=True)


def check_blob_sources():
    """Reauthorize all referenced BlobIds at registration after the off-lock derivation."""
    with closing(sqlite3.connect(":memory:", isolation_level=None)) as db:
        db.executescript("""
            CREATE TABLE references_in_change(kind TEXT PRIMARY KEY, blob INTEGER) STRICT;
            CREATE TABLE published(repo TEXT, rev INTEGER, path TEXT, blob INTEGER, public INTEGER,
                                   PRIMARY KEY(repo,rev,path)) STRICT;
            CREATE TABLE effective_read(actor INTEGER, repo TEXT, path TEXT,
                                        PRIMARY KEY(actor,repo,path)) STRICT;
            CREATE TABLE supplied(repo TEXT, owner INTEGER, blob INTEGER, verified INTEGER,
                                  PRIMARY KEY(repo,owner,blob)) STRICT;
            INSERT INTO references_in_change VALUES ('file',1),('base',2),('ours',3),
                ('theirs',4),('non_canonical_lfs',5);
            INSERT INTO published SELECT 'r',11,'src/'||kind,blob,1 FROM references_in_change;
            INSERT INTO published SELECT 'other',11,path,blob,1 FROM published;
            INSERT INTO effective_read SELECT 8,repo,path FROM published;
            INSERT INTO effective_read SELECT 9,repo,path FROM published;
            INSERT INTO published SELECT 'r',12,'draft/'||kind,blob,0 FROM references_in_change;
            INSERT INTO effective_read SELECT 8,repo,path FROM published WHERE public=0;
            INSERT INTO supplied SELECT 'r',99,blob,1 FROM references_in_change;
            INSERT INTO supplied SELECT 'other',17,blob,1 FROM references_in_change;
        """)
        missing = """
            SELECT c.kind FROM references_in_change c
            WHERE NOT EXISTS (
                SELECT 1 FROM supplied s
                WHERE s.repo=?1 AND s.owner=?2 AND s.blob=c.blob AND s.verified=1)
            AND NOT EXISTS (
                SELECT 1 FROM published p JOIN effective_read a USING(repo,path)
                WHERE p.repo=?1 AND p.blob=c.blob AND p.public=1 AND a.actor=?3)
        """

        def denied():
            return db.execute(missing, ("r", 17, 8)).fetchall()

        if denied():
            raise RuntimeError("Readable published source path was refused")
        for kind, blob in db.execute("SELECT kind,blob FROM references_in_change").fetchall():
            db.execute("SAVEPOINT branch")
            db.execute("DELETE FROM effective_read WHERE actor=8 AND repo='r' AND path=?", ("src/"+kind,))
            db.execute("INSERT INTO supplied VALUES ('r',17,?,0)", (blob,))
            if denied() != [(kind,)]:
                raise RuntimeError(f"Revoked read at registration admitted {kind}")
            db.execute("UPDATE supplied SET verified=1 WHERE repo='r' AND owner=17")
            if denied():
                raise RuntimeError(f"Freshly supplied {kind} refused")
            db.execute("DELETE FROM supplied WHERE repo='r' AND owner=17")
            db.execute("UPDATE published SET public=1 WHERE repo='r' AND rev=12 AND blob=?", (blob,))
            if denied():
                raise RuntimeError("An alternate readable published path was ignored")
            db.execute("ROLLBACK TO branch")
            db.execute("RELEASE branch")
    print("PASS SQLite reused BlobIds  file, three conflict sides, LFS pointer and fresh supply", flush=True)


def check_artifact_replay():
    """Compare decoded artifact dependencies with authenticated physical locations at four cuts."""
    # member IDs, directory verification, digests and availability are fixture inputs.
    # The independent expected map is never used to traverse the decoded dependency graph.
    expected = {1: {10, 11, 12, 13, 14}, 2: {14, 20, 21}, 3: {12, 14, 30}}
    with closing(sqlite3.connect(":memory:", isolation_level=None)) as db:
        db.executescript("""
            CREATE TABLE journal(seq INTEGER PRIMARY KEY, repo INTEGER, kind TEXT) STRICT;
            CREATE TABLE roots(seq INTEGER, owner INTEGER, member INTEGER,
                               PRIMARY KEY(seq,owner,member)) STRICT;
            CREATE TABLE depends(src INTEGER, dst INTEGER, PRIMARY KEY(src,dst)) STRICT;
            CREATE TABLE directory(repo INTEGER, physical_key INTEGER, member INTEGER, digest INTEGER,
                is_dict INTEGER, depth INTEGER, verified INTEGER, present INTEGER, active INTEGER,
                PRIMARY KEY(repo,physical_key,member)) STRICT;
            CREATE TABLE pinned_pack_keys(seq INTEGER, repo INTEGER, physical_key INTEGER,
                digest INTEGER, authenticated INTEGER, PRIMARY KEY(seq,repo,physical_key)) STRICT;
            CREATE TABLE deleting_packs(repo INTEGER, physical_key INTEGER,
                                       PRIMARY KEY(repo,physical_key)) STRICT;
            CREATE TABLE pack_segments(repo INTEGER, physical_key INTEGER,
                                       PRIMARY KEY(repo,physical_key)) STRICT;
            CREATE TABLE receipt_artifact_pins(repo INTEGER, receipt_id INTEGER, member INTEGER,
                                              PRIMARY KEY(repo,receipt_id,member)) STRICT;
            CREATE TABLE release_artifact_pins(repo INTEGER, release_id INTEGER, member INTEGER,
                                              PRIMARY KEY(repo,release_id,member)) STRICT;
            CREATE TABLE cursor(applied INTEGER) STRICT;
            INSERT INTO cursor VALUES(0);
            INSERT INTO journal VALUES (1,7,'SettleJob'),(2,7,'QualifyScope'),(3,7,'PublishRelease');
            INSERT INTO roots VALUES(1,41,10),(2,42,20),(2,43,21),(3,63,30);
            INSERT INTO depends VALUES (10,11),(11,12),(11,13),(12,14),(13,14),(20,14),(21,14),(30,12);
            CREATE VIEW needed AS
              WITH RECURSIVE walk(seq,owner,member) AS (
                SELECT seq,owner,member FROM roots
                UNION
                SELECT w.seq,w.owner,d.dst FROM walk w JOIN depends d ON d.src=w.member)
              SELECT * FROM walk;
            CREATE VIEW locations AS
              SELECT n.seq,j.repo,n.owner,n.member,k.physical_key
              FROM needed n JOIN journal j USING(seq)
              JOIN pinned_pack_keys k ON k.seq=j.seq AND k.repo=j.repo
              JOIN directory d ON d.repo=k.repo AND d.physical_key=k.physical_key
                                   AND d.digest=k.digest AND d.member=n.member
              WHERE k.authenticated AND d.verified AND d.present AND d.active
                AND (NOT d.is_dict OR d.depth=0) AND NOT EXISTS (
                 SELECT 1 FROM deleting_packs f WHERE f.repo=k.repo AND f.physical_key=k.physical_key);
        """)
        db.executemany("INSERT INTO directory VALUES(7,?,?,?,?,0,1,1,1)",
                       [(m+100, m, m+1000, m == 14) for m in set.union(*expected.values())])
        db.executemany("INSERT INTO pinned_pack_keys VALUES(?,7,?,?,1)",
                       [(i, m+100, m+1000) for i, members in expected.items() for m in members])

        def state():
            return (db.execute("SELECT applied FROM cursor").fetchone()[0],
                    set(db.execute("SELECT * FROM pack_segments")),
                    set(db.execute("SELECT * FROM receipt_artifact_pins")),
                    set(db.execute("SELECT * FROM release_artifact_pins")))

        def project(end, interrupt=False):
            db.execute("SAVEPOINT install")
            start = db.execute("SELECT applied FROM cursor").fetchone()[0]
            # Recheck the cut as well as the replayed suffix. A missing
            # dictionary may be shared by objects on both sides of the cut.
            missing = db.execute("""
                SELECT seq,owner,member FROM needed WHERE seq<=?
                EXCEPT SELECT seq,owner,member FROM locations
            """, (end,)).fetchone()
            for seq in range(start+1, end+1):
                db.execute("""
                    INSERT OR IGNORE INTO pack_segments
                    SELECT repo,physical_key FROM locations WHERE seq=?
                """, (seq,))
                for table, release in (("receipt_artifact_pins", 0), ("release_artifact_pins", 1)):
                    db.execute(f"""
                        INSERT INTO {table}
                        SELECT DISTINCT l.repo,l.owner,l.member FROM locations l JOIN journal j USING(seq)
                        WHERE l.seq=? AND (j.kind='PublishRelease')=?
                    """, (seq, release))
                if db.execute("UPDATE cursor SET applied=? WHERE applied=?", (seq, seq-1)).rowcount != 1:
                    raise RuntimeError("Physical Pack projection skipped a frame")
            if missing or interrupt:
                db.execute("ROLLBACK TO install")
            db.execute("RELEASE install")
            return missing is None and not interrupt

        faults = [
            "DELETE FROM directory WHERE member=12",
            "UPDATE directory SET depth=1 WHERE member=14",
            "UPDATE directory SET repo=8 WHERE member=11",
            "UPDATE directory SET present=0 WHERE member=10",
            "UPDATE directory SET verified=0 WHERE member=13",
            "UPDATE directory SET active=0 WHERE member=20",
            "UPDATE directory SET digest=9 WHERE member=21",
            "INSERT INTO deleting_packs VALUES(7,114)",
            "UPDATE pinned_pack_keys SET authenticated=0 WHERE seq=3",
            "UPDATE pinned_pack_keys SET repo=9 WHERE seq=3",
        ]
        for cut in range(4):
            db.execute("SAVEPOINT branch")
            if not project(cut):
                raise RuntimeError("Valid artifact backup prefix refused")
            prior = state()
            if project(3, interrupt=True) or state() != prior:
                raise RuntimeError("Interrupted replay committed cursor, Pack rows or pins")
            omissions = [f"DELETE FROM pinned_pack_keys WHERE seq={seq} AND physical_key={100+member}"
                         for seq in range(1, 4) for member in sorted(expected[seq])]
            for fault in faults + omissions:
                db.execute("SAVEPOINT fault")
                db.execute(fault)
                if project(3) or state() != prior:
                    raise RuntimeError(f"Unverified Pack closure installed at cut {cut} after {fault}")
                db.execute("ROLLBACK TO fault")
                db.execute("RELEASE fault")
            packs = {(7, m+100) for m in set.union(*expected.values())}
            receipts = {(7, 41, m) for m in expected[1]} | {
                (7, 42, 20), (7, 42, 14), (7, 43, 21), (7, 43, 14)}
            releases = {(7, 63, m) for m in expected[3]}
            for _ in range(2):
                if not project(3) or state() != (3, packs, receipts, releases):
                    raise RuntimeError(f"Wrong artifact projection after reopening cut {cut}")
            db.execute("ROLLBACK TO branch")
            db.execute("RELEASE branch")
    print("PASS SQLite artifacts  four cuts, directory and dictionary closure, exact pins, atomic reopen",
          flush=True)


def check_envelope_replay():
    """Only opaque integer references appear in the fixture, including provider and scope IDs."""
    with tempfile.TemporaryDirectory(prefix="wvn-envelope-") as work:
        path = Path(work) / "backup.db"
        prior = (1, 21, 1, 4, 17, 18, 19, 20)
        rotated = (1, 21, 2, 5, 27, 28, 29, 30)
        with closing(sqlite3.connect(path, isolation_level=None)) as db:
            db.executescript("""
                CREATE TABLE control(kek_id INTEGER PRIMARY KEY, audit_digest INTEGER NOT NULL) STRICT;
                CREATE TABLE bindings(repo INTEGER, secret_id INTEGER, version INTEGER, kek_id INTEGER,
                    wrapped_dek INTEGER, ciphertext INTEGER, aad_scope_meta INTEGER, audit_digest INTEGER,
                    PRIMARY KEY(repo,secret_id,version)) STRICT;
                CREATE TABLE cursor(applied INTEGER) STRICT;
                INSERT INTO cursor VALUES(1);
                INSERT INTO control VALUES(4,40),(5,50);
            """)
            db.execute("INSERT INTO bindings VALUES(?,?,?,?,?,?,?,?)", prior)
            db.execute("INSERT INTO bindings VALUES(2,21,2,5,27,28,29,30)")
            db.execute("BEGIN IMMEDIATE")
            db.execute("INSERT INTO bindings VALUES(?,?,?,?,?,?,?,?)", rotated)
            db.execute("UPDATE cursor SET applied=2")
            # Closing without commit must leave the pre-cut projection intact.
        with closing(sqlite3.connect(path, isolation_level=None)) as db:
            # Availability comes from outside the durable store.
            db.executescript("""
                CREATE TEMP TABLE available_keks(kek_id INTEGER PRIMARY KEY);
                CREATE TEMP TABLE provider(repo INTEGER, secret_id INTEGER, version INTEGER, uri_id INTEGER);
                INSERT INTO available_keks VALUES(4),(5);
                INSERT INTO provider VALUES(1,21,1,7),(2,21,2,7);
            """)

            def native(record):
                return db.execute("""
                    SELECT 1 FROM bindings b JOIN available_keks k USING(kek_id)
                    WHERE (repo,secret_id,version,kek_id,wrapped_dek,ciphertext,aad_scope_meta,audit_digest)
                          = (?,?,?,?,?,?,?,?)
                """, record).fetchone() is not None

            def external():
                return db.execute("""
                    SELECT 1 FROM provider WHERE (repo,secret_id,version,uri_id)=(1,21,2,7)
                """).fetchone() is not None

            if db.execute("SELECT applied FROM cursor").fetchone() != (1,) or native(rotated):
                raise RuntimeError("Control audit, another Repository or an interrupted rotation resolved a version")
            db.execute("BEGIN IMMEDIATE")
            db.execute("INSERT INTO bindings VALUES(?,?,?,?,?,?,?,?)", rotated)
            db.execute("UPDATE cursor SET applied=2")
            db.execute("COMMIT")
            if not native(prior) or not native(rotated):
                raise RuntimeError("Envelope replay lost a version")
            for i in range(len(rotated)):
                if native((*rotated[:i], 77, *rotated[i+1:])):
                    raise RuntimeError(f"Envelope field {i} was not bound to the requested version")
            db.execute("DELETE FROM available_keks WHERE kek_id=5")
            if native(rotated) or not native(prior) or external():
                raise RuntimeError("Unavailable KEK or provider version silently fell back")
            db.execute("INSERT INTO provider VALUES(1,21,2,7)")
            if not external() or native(rotated):
                raise RuntimeError("Native and external version sources were conflated")
        with closing(sqlite3.connect(path)) as db:
            tables = set(db.execute("SELECT name FROM sqlite_schema WHERE type='table'"))
            if tables != {("control",), ("bindings",), ("cursor",)}:
                raise RuntimeError("The projection persisted external availability")
            if db.execute("SELECT * FROM bindings WHERE repo=1 ORDER BY version").fetchall() != [prior, rotated]:
                raise RuntimeError("Rotated envelope was not durable")
    print("PASS SQLite Secret versions  post-cut envelope, interrupted rotation and unavailable dependencies",
          flush=True)


def check_target_projection():
    """Replay two independent obligations from one DeployStep identity at every cut."""
    key = (1, "DeployStep", 16, 1, 42, 33, "req", 4, 72, 5, 16, 63, "op")
    columns = ("repo", "kind", "job", "attempt", "runner", "signer", "request", "generation",
               "dep", "env", "step", "target", "operation")
    with closing(sqlite3.connect(":memory:", isolation_level=None)) as db:
        db.executescript("""
            CREATE TABLE effect_log(repo INTEGER, kind TEXT, job INTEGER, attempt INTEGER,
                runner INTEGER, signer INTEGER, request TEXT, generation INTEGER, dep INTEGER,
                env INTEGER, step INTEGER, target INTEGER, operation TEXT, ordinal INTEGER,
                event TEXT, stopped INTEGER, source TEXT, allowed INTEGER, revoked INTEGER,
                reason INTEGER, absent INTEGER, excludes INTEGER,
                PRIMARY KEY(repo,ordinal,event)) STRICT;
            CREATE TABLE projection(local INTEGER, pending INTEGER, halted INTEGER, retry INTEGER,
                advance INTEGER, same_operation TEXT) STRICT;
        """)
        origin = " AND ".join(f"d.{c}=e.{c}" for c in columns[:8])
        binding = " AND ".join(f"d.{c}=e.{c}" for c in columns)
        # A local settlement carries only the origin. No settlement projects
        # a target decision. The newest exact decision must pass on its own.
        # Select the current dispatch per operation. An unrelated job
        # can settle at any cut without supplying evidence for this one.
        replay = f"""
            INSERT INTO projection
            WITH d AS (SELECT d.* FROM effect_log d WHERE d.event='DispatchJob'
                     AND d.job=d.step AND d.kind='DeployStep' AND d.ordinal<?1 AND NOT EXISTS (
                     SELECT 1 FROM effect_log later WHERE later.repo=d.repo
                     AND later.operation=d.operation AND later.event='DispatchJob'
                     AND later.ordinal>d.ordinal AND later.ordinal<?1)),
            decisions AS (SELECT e.*,
                     row_number() OVER w AS latest,
                     max(CASE WHEN e.event='Unknown' THEN e.ordinal END) OVER
                        (PARTITION BY e.repo,e.operation) AS halted
                     FROM effect_log e,d WHERE {binding}
                     AND e.ordinal>d.ordinal AND e.ordinal<?1
                     AND e.event IN ('Unknown','Applied','NotApplied','TargetIdempotentByOpId')
                     WINDOW w AS (PARTITION BY e.repo,e.operation ORDER BY e.ordinal DESC)),
            result AS (SELECT *, (stopped
                AND (source!='operator' OR (allowed AND NOT revoked AND reason))
                AND (halted IS NULL OR (ordinal>halted AND source='operator'))
                AND ((event='NotApplied' AND absent AND excludes
                        AND source IN ('operator','driver','NeverStarted'))
                  OR (event='TargetIdempotentByOpId' AND source='native')
                  OR (event='Applied' AND source IN ('operator','receipt','driver'))))
                AS authorized FROM decisions WHERE latest=1)
            SELECT NOT EXISTS (SELECT 1 FROM effect_log e WHERE {origin}
                     AND e.ordinal>d.ordinal AND e.ordinal<?1
                     AND e.event IN ('Passed','Failed','Cancelled')),
                  NOT coalesce(r.authorized,0),
                  r.halted IS NOT NULL AND NOT coalesce(r.authorized,0),
                  coalesce(r.authorized AND r.event!='Applied',0),
                  coalesce(r.authorized AND r.event='Applied',0),d.operation
            FROM d LEFT JOIN result r ON (r.repo,r.operation)=(d.repo,d.operation)
            ORDER BY d.repo,d.operation
        """
        insert = "INSERT INTO effect_log VALUES(" + ",".join(["?"]*22) + ")"

        def write(n, event, source="driver", fields=key, *, stop=1, eligible=1, revoked=0,
                  reason=1, absent=1, late=1):
            db.execute(insert, (*fields, n, event, stop, source, eligible, revoked, reason, absent, late))

        def expect(tip, state, other=None):
            db.execute("DELETE FROM projection")
            db.execute(replay, (tip,))
            actual = db.execute("SELECT * FROM projection").fetchall()
            expected = [] if state is None else [(*state, "op")]
            if other is not None:
                expected.append((*other, "op2"))
            if actual != expected:
                raise RuntimeError(f"Incorrect target effect at tip {tip}, got {actual}")

        write(5, "DispatchJob")
        expect(5, None)
        expect(6, (1, 1, 0, 0, 0))
        for kind in ("Passed", "Failed", "Cancelled"):
            db.execute("SAVEPOINT terminal")
            write(7, kind)
            expect(8, (0, 1, 0, 0, 0))
            db.execute("ROLLBACK TO terminal")
            db.execute("RELEASE terminal")
        for i, current in enumerate(key):
            fields = (*key[:i], current+1 if isinstance(current, int) else current+"!", *key[i+1:])
            db.execute("SAVEPOINT mismatch")
            write(8, "Applied", fields=fields)
            expect(9, (1, 1, 0, 0, 0))
            db.execute("ROLLBACK TO mismatch")
            db.execute("RELEASE mismatch")
        for event, source, args, retry, advance in (
                ("Applied", "receipt", {}, 0, 1), ("Applied", "driver", {}, 0, 1),
                ("NotApplied", "NeverStarted", {}, 1, 0), ("TargetIdempotentByOpId", "native", {}, 1, 0),
                ("NotApplied", "driver", {"late": 0}, 0, 0), ("NotApplied", "driver", {"absent": 0}, 0, 0),
                ("NotApplied", "driver", {"stop": 0}, 0, 0)):
            db.execute("SAVEPOINT candidate")
            if source == "receipt":
                write(7, "Passed")
            write(8, event, source, **args)
            expect(9, (source != "receipt", not (advance or retry), 0, retry, advance))
            db.execute("ROLLBACK TO candidate")
            db.execute("RELEASE candidate")
        write(7, "Failed")
        write(8, "NotApplied")
        write(9, "Unknown")
        for kwargs in ({"eligible": 0}, {"revoked": 1}, {"reason": 0}, {"stop": 0}, {"late": 0}):
            db.execute("SAVEPOINT operator")
            write(10, "NotApplied", "operator", **kwargs)
            expect(11, (0, 1, 1, 0, 0))
            db.execute("ROLLBACK TO operator")
            db.execute("RELEASE operator")
        write(10, "NotApplied", "operator")
        for _ in range(2):
            for tip, state in ((5, None), (6, (1, 1, 0, 0, 0)), (7, (1, 1, 0, 0, 0)),
                               (8, (0, 1, 0, 0, 0)), (9, (0, 0, 0, 1, 0)),
                               (10, (0, 1, 1, 0, 0)), (11, (0, 0, 0, 1, 0))):
                expect(tip, state)
        # A second step in the same Deployment is still pending.
        other = (*key[:2], 17, *key[3:10], 17, 63, "op2")
        retry = (*key[:3], 2, 45, 37, "request2", 7, *key[8:])
        write(11, "DispatchJob", fields=other)
        expect(12, (0, 0, 0, 1, 0), (1, 1, 0, 0, 0))
        db.execute("SAVEPOINT interrupted")
        write(12, "DispatchJob", fields=retry)
        expect(13, (1, 1, 0, 0, 0), (1, 1, 0, 0, 0))
        db.execute("ROLLBACK TO interrupted")
        db.execute("RELEASE interrupted")
        expect(13, (0, 0, 0, 1, 0), (1, 1, 0, 0, 0))
        write(12, "DispatchJob", fields=retry)
        write(13, "Applied", fields=other)
        # Re-reading the old NotApplied cannot authorize another retry.
        # Invalid delayed records are excluded by exact current identity.
        db.execute("SAVEPOINT old")
        write(14, "NotApplied", fields=key)
        expect(15, (1, 1, 0, 0, 0), (1, 0, 0, 0, 1))
        db.execute("ROLLBACK TO old")
        db.execute("RELEASE old")
        write(14, "Cancelled", fields=retry)
        write(15, "Unknown", fields=retry)
        write(16, "Applied", "operator", fields=retry)
        for tip, left, right in (
                (12, (0, 0, 0, 1, 0), (1, 1, 0, 0, 0)),
                (13, (1, 1, 0, 0, 0), (1, 1, 0, 0, 0)),
                (14, (1, 1, 0, 0, 0), (1, 0, 0, 0, 1)),
                (15, (0, 1, 0, 0, 0), (1, 0, 0, 0, 1)),
                (16, (0, 1, 1, 0, 0), (1, 0, 0, 0, 1)),
                (17, (0, 0, 0, 0, 1), (1, 0, 0, 0, 1))):
            expect(tip, left, right)
    print("PASS SQLite target replay  13 identity fields, 13 cuts, 2 operations, retry and halt",
          flush=True)


def check_effect_replay():
    """Journal projection fixtures for prior activations and explicit resolution of an Unknown."""
    with tempfile.TemporaryDirectory(prefix="wvn-effect-") as work:
        path = Path(work) / "backup.db"
        with closing(sqlite3.connect(path, isolation_level=None)) as db:
            db.executescript("""
                CREATE TABLE activation(repo INTEGER, env INTEGER, release_id INTEGER, ordinal INTEGER,
                                        PRIMARY KEY(repo,env,ordinal)) STRICT;
                CREATE TABLE transitions(repo INTEGER, env INTEGER, dep INTEGER, target INTEGER,
                    previous_release INTEGER, previous_ordinal INTEGER, ordinal INTEGER, phase TEXT,
                    PRIMARY KEY(repo,ordinal)) STRICT;
                CREATE TABLE attempts(repo INTEGER, dep INTEGER, step_name INTEGER, target INTEGER,
                    attempt INTEGER, ordinal INTEGER, stopped INTEGER,
                    PRIMARY KEY(repo,dep,step_name,attempt)) STRICT;
                CREATE TABLE resolved(repo INTEGER, dep INTEGER, step_name INTEGER, target INTEGER,
                    ordinal INTEGER, authorized INTEGER, outcome TEXT,
                    absent_now INTEGER, excludes_late INTEGER, PRIMARY KEY(repo,ordinal)) STRICT;
                CREATE TABLE applied(repo INTEGER, env INTEGER, ordinal INTEGER, expand_only INTEGER,
                                     PRIMARY KEY(repo,env,ordinal)) STRICT;
                INSERT INTO activation VALUES(1,5,62,3),(1,5,62,7),(1,6,62,4),(2,5,62,9);
                INSERT INTO transitions VALUES(1,5,72,63,62,3,4,'Approved'),(1,5,72,63,62,3,6,'Applying'),
                    (1,5,72,63,62,3,8,'Halted(ExternalOutcomeUnknown)');
                INSERT INTO attempts VALUES(1,72,16,63,1,5,1);
                INSERT INTO applied VALUES(1,5,5,0),(1,6,7,0),(2,5,8,0);
            """)
        with closing(sqlite3.connect(path, isolation_level=None)) as db:
            # The deterministic external_op_id is its input tuple here.
            def fresh(op=(1, 72, 16, 63), attempt=2):
                return db.execute("""
                    INSERT INTO attempts
                    SELECT a.repo,a.dep,a.step_name,a.target,?5,12,0
                    FROM attempts a JOIN transitions t USING(repo,dep,target)
                    JOIN resolved r USING(repo,dep,step_name,target)
                    WHERE (a.repo,a.dep,a.step_name,a.target)=(?1,?2,?3,?4)
                      AND a.attempt=1 AND ?5<>a.attempt AND a.stopped AND a.ordinal<t.ordinal
                      AND t.phase='Halted(ExternalOutcomeUnknown)' AND r.ordinal>t.ordinal
                      AND r.authorized AND r.outcome='NotApplied' AND r.absent_now AND r.excludes_late
                      AND r.ordinal<12 AND NOT EXISTS (
                        SELECT 1 FROM resolved newer WHERE
                          (newer.repo,newer.dep,newer.step_name,newer.target)=(?1,?2,?3,?4)
                           AND newer.ordinal>r.ordinal)
                      AND NOT EXISTS (
                        SELECT 1 FROM attempts newer WHERE
                          (newer.repo,newer.dep,newer.step_name,newer.target)=(?1,?2,?3,?4)
                           AND newer.ordinal>a.ordinal)
                """, (*op, attempt)).rowcount

            db.execute("SAVEPOINT recovery")
            if fresh():
                raise RuntimeError("Runner stop reopened an unresolved external operation")
            exact = (1, 72, 16, 63, 10, 1, "NotApplied", 1, 1)
            mutations = (2, 73, 17, 64, 8, 0, "Applied", 0, 0)
            for i, value in enumerate(mutations):
                db.execute("SAVEPOINT branch")
                db.execute("INSERT INTO resolved VALUES(?,?,?,?,?,?,?,?,?)", (*exact[:i], value, *exact[i+1:]))
                if fresh():
                    raise RuntimeError(f"Unknown released by incorrect resolution field {i}")
                db.execute("ROLLBACK TO branch")
                db.execute("RELEASE branch")
            db.execute("INSERT INTO resolved VALUES(?,?,?,?,?,?,?,?,?)", exact)
            db.execute("SAVEPOINT later")
            db.execute("INSERT INTO resolved VALUES(1,72,16,63,11,1,'Unknown',1,0)")
            if fresh():
                raise RuntimeError("Retried on superseded absence evidence")
            db.execute("ROLLBACK TO later")
            db.execute("RELEASE later")
            db.execute("SAVEPOINT live")
            db.execute("UPDATE attempts SET stopped=0")
            if fresh():
                raise RuntimeError("Resolution permitted a second live Runner")
            db.execute("ROLLBACK TO live")
            db.execute("RELEASE live")
            if fresh(attempt=1) or fresh((1, 72, 99, 63)) or fresh() != 1 or fresh(attempt=3):
                raise RuntimeError("Retry did not preserve the operation and change attempt_id")

            db.execute("ROLLBACK TO recovery")
            db.execute("RELEASE recovery")
            # A separate Failed history has two activations of the same
            # Release. The later one cannot silently shorten the interval.
            db.execute("DELETE FROM transitions WHERE ordinal=8")
            db.execute("INSERT INTO transitions VALUES(1,5,72,63,62,3,8,'Failed')")

            def reversible():
                return db.execute("""
                    SELECT 1 FROM transitions t JOIN activation a
                      ON (t.repo,t.env,t.previous_release,t.previous_ordinal) =
                         (a.repo,a.env,a.release_id,a.ordinal)
                    WHERE t.phase='Failed' AND NOT EXISTS (
                      SELECT 1 FROM transitions p WHERE p.repo=t.repo AND p.dep=t.dep AND
                        (p.env,p.target,p.previous_release,p.previous_ordinal)<>
                        (t.env,t.target,t.previous_release,t.previous_ordinal))
                    AND NOT EXISTS (
                      SELECT 1 FROM applied f WHERE f.repo=t.repo AND f.env=t.env AND
                        NOT f.expand_only AND f.ordinal>t.previous_ordinal)
                """).fetchone() is not None

            if reversible():
                raise RuntimeError("Rollback ignored a later irreversible intent")
            db.execute("UPDATE transitions SET previous_ordinal=7 WHERE ordinal=8")
            if reversible():
                raise RuntimeError("Reactivation of the same Release narrowed the rollback interval")
            db.execute("UPDATE transitions SET previous_ordinal=3 WHERE ordinal=8")
            db.execute("UPDATE applied SET expand_only=1 WHERE repo=1 AND env=5")
            if not reversible():
                raise RuntimeError("Unrelated state prevented a compatible rollback")
    print("PASS SQLite DeployStep  durable Unknown, present and future exclusion, prior activation", flush=True)


# Keep direct check.py imports and report coverage tied to this ordered suite.
AUXILIARY_CHECKS = (
    check_sqlite, check_reader_release, check_group_commit, check_backup_manifest,
    check_pinned_backup, check_install_wal, check_frames,
    check_restore_broadcast, check_reopen_suffix, check_cursor_width,
    check_control_reserve, check_inherited_sync, check_upload_sessions, check_window_projection,
    check_reservation_sweep, check_landing_rebind, check_report_delivery, check_queue_restore, check_dispatch_replay, check_blob_sources,
    check_artifact_replay, check_envelope_replay, check_target_projection, check_effect_replay,
    check_export_commit, check_export_allocation, check_global_enrollment, check_actor_replay,
    check_seal_keys, check_landing_owner, check_attempt_veto, check_live_pass,
    check_control_history, check_shared_request_keys, check_retract_epoch, check_lease_drain,
    check_paged_cut, check_header_projection, check_delete_inventory, check_pack_incarnation,
    check_offline_epoch, check_local_request, check_fetch_and_delta,
    check_runner_ledger, check_issued_target, check_receipt_selection, check_resampled_landing,
    check_async_retention, check_promotion_clock, check_qualification, check_regression_recovery,
    check_release_owners,
)

CHECKS = (*CORE_CHECKS, *AUXILIARY_CHECKS)
