---------------------------- MODULE AuthorityRace ----------------------------
EXTENDS Naturals
CONSTANT Mode
\* One Sequence allocator. A conditional write for A=1 has been sent but
\* no reply has arrived. An old SQLite cut is installed. A and B have
\* distinct idempotency keys and distinct key hashes. Permit delivery of
\* the old write before, during or after the recovery scan.
\*
\* Under the current rule, one ordered, immutable conditional slot per
\* ordinal accepts either a mapping OR a restore barrier. No old writer
\* may choose another slot after losing a race to a barrier. This
\* single-outstanding-operation reduction also covers an ambiguous reply.
VARIABLES phase, remoteA, mapping, projectedA, seen, attempts, acknowledged, generation
v == <<phase,remoteA,mapping,projectedA,seen,attempts,acknowledged,generation>>

Init ==
    /\ phase = "issued" /\ remoteA = "inFlight" /\ mapping = {}
    /\ projectedA = FALSE /\ seen = FALSE /\ attempts = 0
    /\ acknowledged = 0 /\ generation = 0

\* Persist the last old request. In KeyHashPaths the two objects 1-A
\* and 1-B do not compete. In the repaired path slot 1 may be a barrier.
CompleteOld ==
    /\ remoteA = "inFlight"
    /\ IF generation = 0 \/ Mode = "KeyHashPaths"
       THEN /\ mapping' = mapping \cup {<<"A",1>>} /\ remoteA' = "present"
       ELSE /\ mapping' = mapping /\ remoteA' = "fenced"
    /\ UNCHANGED <<phase,projectedA,seen,attempts,acknowledged,generation>>

Recover ==
    /\ phase = "issued" /\ phase' = "scan"
    /\ UNCHANGED <<remoteA,mapping,projectedA,seen,attempts,acknowledged,generation>>
Scan ==
    /\ phase = "scan" /\ phase' = "fence" /\ seen' = (<<"A",1>> \in mapping)
    /\ UNCHANGED <<remoteA,mapping,projectedA,attempts,acknowledged,generation>>
Barrier ==
    /\ phase = "fence" /\ attempts' = attempts + 1
    /\ IF ~seen /\ <<"A",1>> \in mapping /\ Mode \notin {"KeyHashPaths","IgnoreCollision"}
       THEN /\ phase' = "scan" /\ generation' = 0
       ELSE /\ phase' = "ready" /\ generation' = 1
    /\ UNCHANGED <<remoteA,mapping,projectedA,seen,acknowledged>>
Reconcile ==
    /\ phase = "ready" /\ phase' = "admit"
    /\ projectedA' = seen
    /\ UNCHANGED <<remoteA,mapping,seen,attempts,acknowledged,generation>>
RequestB ==
    /\ phase = "admit" /\ phase' = "reply"
    /\ mapping' = mapping \cup {<<"B",IF projectedA THEN 2 ELSE 1>>}
    /\ UNCHANGED <<remoteA,projectedA,seen,attempts,acknowledged,generation>>
Ack ==
    /\ phase = "reply" /\ phase' = "offline"
    /\ acknowledged' = IF projectedA THEN 2 ELSE 1
    /\ UNCHANGED <<remoteA,mapping,projectedA,seen,attempts,generation>>
\* The second restore now sees all immutable records.
AnotherRestore ==
    /\ phase = "offline" /\ remoteA # "inFlight" /\ phase' = "replayed"
    /\ projectedA' = (<<"A",1>> \in mapping /\ Mode # "DropRetryMap")
    /\ generation' = 2
    /\ UNCHANGED <<remoteA,mapping,seen,attempts,acknowledged>>
Done == phase = "replayed"
Work == Recover \/ Scan \/ Barrier \/ Reconcile \/ RequestB \/ Ack \/ AnotherRestore
Next == Work \/ CompleteOld \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work) /\ WF_v(CompleteOld)
TypeOK ==
    /\ phase \in {"issued","scan","fence","ready","admit","reply","offline","replayed"}
    /\ remoteA \in {"inFlight","present","fenced"}
    /\ mapping \subseteq ({"A","B"} \X {1,2}) /\ {projectedA,seen} \subseteq BOOLEAN
    /\ {attempts,acknowledged,generation} \subseteq 0..2
Injective == Done => \A row,other \in mapping : row[2] = other[2] => row[1] = other[1]
Recovery == Done => (projectedA = (<<"A",1>> \in mapping) /\ <<"B",acknowledged>> \in mapping)
Terminates == <>Done
NoRace == ~(Done /\ attempts = 2 /\ acknowledged = 2 /\ projectedA)
NoLateWrite == ~(Done /\ remoteA = "fenced" /\ acknowledged = 1 /\ ~projectedA)
NoOldSuccess == ~(Done /\ remoteA = "present" /\ acknowledged = 2 /\ attempts = 1)
=============================================================================
