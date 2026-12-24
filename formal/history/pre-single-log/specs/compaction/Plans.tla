----------------------------- MODULE Plans -----------------------------
EXTENDS FiniteSets, Naturals
CONSTANT Mode
\* Two contenders make an advisory check. Admission must recheck the
\* durable SeedPack plan table under the insertion lock, even after restart.
Ids == {"A", "B"}
VARIABLES pending, observedEmpty, rows, workers, rejected, done, up, rejectedBeforeRecovery
vars == <<pending, observedEmpty, rows, workers, rejected, done, up, rejectedBeforeRecovery>>

Init ==
    /\ pending = Ids /\ observedEmpty = {} /\ rows = {} /\ workers = {}
    /\ rejected = {} /\ done = {} /\ up = TRUE /\ rejectedBeforeRecovery = FALSE

Observe(i) ==
    /\ up /\ i \in pending \ observedEmpty /\ rows = {}
    /\ observedEmpty' = observedEmpty \cup {i}
    /\ UNCHANGED <<pending, rows, workers, rejected, done, up, rejectedBeforeRecovery>>

Admit(i) ==
    /\ up /\ i \in pending
    /\ pending' = pending \ {i} /\ observedEmpty' = observedEmpty \ {i}
    /\ IF rows = {} \/ (Mode = "StaleCheck" /\ i \in observedEmpty)
          \/ (Mode = "Volatile" /\ workers = {})
       THEN /\ rows' = rows \cup {i} /\ workers' = workers \cup {i}
            /\ UNCHANGED <<rejected, rejectedBeforeRecovery>>
       ELSE /\ rejected' = rejected \cup {i} /\ UNCHANGED <<rows, workers>>
            /\ rejectedBeforeRecovery' = (rejectedBeforeRecovery \/ workers = {})
    /\ UNCHANGED <<done, up>>

Crash ==
    /\ up /\ up' = FALSE /\ observedEmpty' = {} /\ workers' = {}
    /\ UNCHANGED <<pending, rows, rejected, done, rejectedBeforeRecovery>>

Restart ==
    /\ ~up /\ up' = TRUE
    /\ UNCHANGED <<pending, observedEmpty, rows, workers, rejected, done, rejectedBeforeRecovery>>

Recover(i) ==
    /\ up /\ i \in rows \ workers
    /\ workers' = workers \cup {i}
    /\ UNCHANGED <<pending, observedEmpty, rows, rejected, done, up, rejectedBeforeRecovery>>

Close(i) ==
    /\ up /\ i \in workers /\ i \in rows
    /\ rows' = rows \ {i} /\ workers' = workers \ {i} /\ done' = done \cup {i}
    /\ UNCHANGED <<pending, observedEmpty, rejected, up, rejectedBeforeRecovery>>

Work == \E i \in Ids : Admit(i) \/ Recover(i) \/ Close(i)
Next == Work \/ Crash \/ Restart \/ (\E i \in Ids : Observe(i))
Spec == Init /\ [][Next]_vars /\ WF_vars(Work)

TypeOK ==
    /\ pending \subseteq Ids /\ observedEmpty \subseteq pending
    /\ rows \subseteq Ids /\ workers \subseteq rows
    /\ rejected \subseteq Ids /\ done \subseteq Ids /\ {up, rejectedBeforeRecovery} \subseteq BOOLEAN
Singleton == Cardinality(rows) <= 1
Accounted ==
    /\ pending \cup rows \cup rejected \cup done = Ids
    /\ Cardinality(pending) + Cardinality(rows) + Cardinality(rejected) + Cardinality(done) = 2
Settles == (<>[]up) => <>(done \cup rejected = Ids)
NoRecoveryWitness == ~(rejectedBeforeRecovery /\ rejected # {} /\ done # {})
=====================================================================
