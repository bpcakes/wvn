"""Two independent handles to a disposable WAL database."""

from contextlib import closing, contextmanager
from pathlib import Path
import sqlite3
import tempfile


def ensure(ok, message):
    if not ok:
        raise RuntimeError(message)


@contextmanager
def pair():
    with tempfile.TemporaryDirectory(prefix="wvn-protocol-") as work:
        path = Path(work) / "wal.db"
        with (
            closing(sqlite3.connect(path, isolation_level=None)) as db,
            closing(sqlite3.connect(path, isolation_level=None)) as observer,
        ):
            ensure(
                db.execute("PRAGMA journal_mode=WAL").fetchone() == ("wal",),
                "WAL required",
            )
            db.execute("PRAGMA synchronous=FULL")
            observer.execute("PRAGMA query_only=ON")
            yield db, observer, Path(work)
