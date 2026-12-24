--------------------------- MODULE ArtifactPin ---------------------------
EXTENDS Naturals
CONSTANT Mode
Members == {"blob","chunk","dictionary"}
VARIABLES phase, active, internal, bound, digest, future, eligible, receipt, release, kept
v == <<phase,active,internal,bound,digest,future,eligible,receipt,release,kept>>
Init ==
  /\ phase = "check" /\ active \in {Members,{"blob","chunk"}}
  /\ bound \in {4096,4097} /\ internal \in BOOLEAN /\ digest \in BOOLEAN /\ future \in BOOLEAN
  /\ eligible = FALSE /\ receipt = {} /\ release = {} /\ kept = {}
Preflight ==
  /\ phase = "check"
  /\ phase' = IF (internal /\ bound > 4096 /\ Mode # "Unbounded") \/
            (~internal /\ ~digest /\ Mode # "BadDigest") THEN "refused" ELSE "admit"
  /\ UNCHANGED <<active,internal,bound,digest,future,eligible,receipt,release,kept>>
Store ==
  /\ phase = "admit"
  /\ LET ok == ~internal \/ Members \subseteq active \/ Mode = "OffLockOnly"
     IN /\ phase' = IF ok THEN "stored" ELSE "refused"
        /\ eligible' = (ok /\ (~future \/ Mode = "EarlyEligible"))
        /\ receipt' = IF ok /\ internal THEN
            (IF Mode = "ForgetDictionary" THEN {"blob","chunk"} ELSE Members) ELSE {}
  /\ UNCHANGED <<active,internal,bound,digest,future,release,kept>>
Wait ==
  /\ phase = "stored" /\ future /\ future' = FALSE /\ eligible' = TRUE
  /\ UNCHANGED <<phase,active,internal,bound,digest,receipt,release,kept>>
Promote ==
  /\ phase = "stored" /\ eligible /\ phase' = "release"
  /\ release' = receipt /\ receipt' = IF Mode = "ReleaseDrops" THEN {} ELSE receipt
  /\ UNCHANGED <<active,internal,bound,digest,future,eligible,kept>>
Offline ==
  /\ phase = "release" /\ phase' = "complete"
  /\ kept' = IF Mode = "OfflineLoss" THEN {} ELSE receipt \cup release
  /\ UNCHANGED <<active,internal,bound,digest,future,eligible,receipt,release>>
Done == phase \in {"refused","complete"}
Work == Preflight \/ Store \/ Wait \/ Promote \/ Offline
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"check","admit","refused","stored","release","complete"}
  /\ {active,receipt,release,kept} \subseteq SUBSET Members
  /\ {internal,digest,future,eligible} \subseteq BOOLEAN /\ bound \in 4096..4097
Available == receipt \subseteq active
Pinned == phase = "stored" /\ internal => Members \subseteq receipt
Bounded == phase = "admit" /\ internal => bound <= 4096
Digest == phase = "admit" /\ ~internal => digest
TimeSafe == eligible => ~future
Monotonic == phase \in {"release","complete"} /\ internal => receipt = Members /\ release = Members
Retained == phase = "complete" => (receipt \cup release) \subseteq kept
Finished == <>Done
NoInternal == ~(phase = "complete" /\ kept = Members)
NoExternal == ~(phase = "complete" /\ ~internal /\ kept = {})
NoRefusal == ~(phase = "refused" /\ internal /\ bound = 4096)
NoFuture == ~(phase = "stored" /\ future /\ receipt = Members /\ ~eligible)
NoPromotion == ~(phase = "release" /\ release = Members)
NoLimit == ~(phase = "refused" /\ internal /\ bound = 4097)
==============================================================================
