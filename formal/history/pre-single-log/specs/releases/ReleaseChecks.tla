--------------------------- MODULE ReleaseChecks ---------------------------
EXTENDS Naturals
CONSTANT Mode
VARIABLES phase, source, artifact, valid, passed, pinned, release, receipt, served, retry, crash, journal
v == <<phase,source,artifact,valid,passed,pinned,release,receipt,served,retry,crash,journal>>
Init ==
  /\ phase = "build" /\ source \in {1,2} /\ artifact \in {"internal","external"}
  /\ valid \in BOOLEAN /\ passed \in BOOLEAN /\ release = 0 /\ receipt = 0 /\ served = 0
  /\ pinned = FALSE /\ retry = FALSE /\ crash = FALSE /\ journal = FALSE
Build ==
  /\ phase = "build" /\ phase' = "publish" /\ receipt' = source
  /\ journal' = (Mode # "IgnoreJob")
  /\ UNCHANGED <<source,artifact,valid,passed,pinned,release,served,retry,crash>>
Publish ==
  /\ phase = "publish"
  /\ LET ok == (source = 1 \/ Mode = "BadSource") /\
             (artifact = "internal" \/ valid \/ Mode = "TagOnly")
     IN /\ release' = IF ok THEN 1 ELSE 0
        /\ phase' = IF ok THEN "checking" ELSE "refused"
        /\ pinned' = (ok /\ artifact = "internal" /\ Mode # "DropPin")
  /\ UNCHANGED <<source,artifact,valid,passed,receipt,served,retry,crash,journal>>
Retry ==
  /\ phase = "checking" /\ ~retry /\ retry' = TRUE
  /\ release' = IF Mode = "Amend" THEN 2 ELSE release
  /\ UNCHANGED <<phase,source,artifact,valid,passed,pinned,receipt,served,crash,journal>>
Restart ==
  /\ phase = "checking" /\ ~crash /\ crash' = TRUE
  /\ UNCHANGED <<phase,source,artifact,valid,passed,pinned,release,receipt,served,retry,journal>>
Async ==
  /\ phase = "checking"
  /\ phase' = IF passed \/ Mode = "SkipChecks" THEN "verified" ELSE "regressed"
  /\ UNCHANGED <<source,artifact,valid,passed,pinned,release,receipt,served,retry,crash,journal>>
Promote ==
  /\ phase = "verified" /\ phase' = "active"
  /\ served' = IF Mode = "Rebuild" THEN 2 ELSE release
  /\ UNCHANGED <<source,artifact,valid,passed,pinned,release,receipt,retry,crash,journal>>
Done == phase \in {"active","refused","regressed"}
Work == Build \/ Publish \/ Retry \/ Restart \/ Async \/ Promote
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"build","publish","checking","verified","regressed","refused","active"}
  /\ {valid,passed,pinned,retry,crash,journal} \subseteq BOOLEAN
  /\ artifact \in {"internal","external"} /\ {source,release,receipt,served} \subseteq 0..2
Exact == release # 0 => source = 1 /\ receipt = 1
Immutable == release \in 0..1
Identity == served # 0 => served = release
Verified == phase \in {"active","verified"} => passed
Digest == release # 0 /\ artifact = "external" => valid
Custody == release # 0 /\ artifact = "internal" => pinned
Booked == receipt > 0 => journal
Settles == <>Done
NoPublished == ~(phase = "checking" /\ pinned /\ release = 1 /\ ~passed)
NoVerified == ~(phase = "active" /\ passed /\ artifact = "external")
NoRefusal == phase # "refused"
NoRegression == ~(phase = "regressed" /\ pinned)
NoAsync == ~(phase = "checking" /\ retry)
NoRecovered == ~(phase = "active" /\ crash /\ retry /\ served = 1)
==============================================================================
