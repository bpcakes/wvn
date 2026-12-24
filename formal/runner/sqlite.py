"""Stage 1 SQLite observations, all derived from one journal."""

from contextlib import redirect_stdout
import io
from .sqlite_core import CORE_CHECKS as BASE_CHECKS
from .sqlite_product import EXTRA_CHECKS
from .sqlite_permission import (
    check_permission_replay, check_live_parent, check_constraint_stop, check_retraction_rebuild,
    check_merge_conflict,
)
from .sqlite_queue import (
    check_queue_fence,
    check_branch_admission,
    check_approval_cut, check_group_projection, check_group_reservation,
    check_group_authority,
    check_dependency_reservation,
    check_enqueue_policy,
)

CORE_CHECKS = CHECKS = (
    *BASE_CHECKS,
    *EXTRA_CHECKS,
    check_queue_fence,
    check_branch_admission,
    check_permission_replay,
    check_live_parent,
    check_constraint_stop,
    check_retraction_rebuild,
    check_merge_conflict,
    check_approval_cut,
    check_group_projection,
    check_group_reservation,
    check_group_authority,
    check_dependency_reservation,
    check_enqueue_policy,
)


def run():
    for experiment in CHECKS:
        with redirect_stdout(io.StringIO()) as output:
            experiment()
        lines = output.getvalue().splitlines()
        if len(lines) != 1 or not lines[0].startswith("PASS SQLite "):
            raise RuntimeError(f"Missing SQLite result for {experiment.__name__}")
        result = lines[0].removeprefix("PASS SQLite ")
        print(f"PASS SQLite {experiment.__name__}  core {result}", flush=True)
