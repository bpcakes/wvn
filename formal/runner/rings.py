"""Independent readiness denominators for PS-CORE-01 and RFC section 11.2."""

RING0 = tuple(
    "A01 A02 A03 S01 S02 S03 S04 S05 S06 S08 V01 V03 C01 C02 C03 C04 C05 R01 R02 T02 X01".split()
)
MODULES = {
    "wvn-git": ("G01",),
    "wvn-host": ("V02", "D01", "D02"),
    "wvn-task": ("T01",),
    "wvn-vault": ("K01",),
    "wvn-deploy": ("E01", "E02"),
}
RING1 = tuple(g for groups in MODULES.values() for g in groups)
GROUPS = RING0 + RING1
MACHINES = (
    "LogAppenderMachine",
    "FailoverCheckpointMachine",
    "IdentityTokenMachine",
    "PackRedactionMachine",
    "CheckSettlementMachine",
    "ParallelMergeTrainMachine",
    "ReleaseBisectMachine",
    "BundleVerifyMachine",
)
