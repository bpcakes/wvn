----------------------------- MODULE Heads -----------------------------
EXTENDS Naturals
CONSTANT Mode
\* One Divergent Change, a third delayed submit and a Reconcile operation.
Edits == {"a", "b", "c"}
VARIABLES received, heads, readSet, parents, phase, retried
vars == <<received, heads, readSet, parents, phase, retried>>

Init ==
    /\ received = {"a", "b"} /\ heads = received /\ readSet = {} /\ parents = {}
    /\ phase = "read" /\ retried = FALSE

Arrive ==
    /\ "c" \notin received /\ received' = received \cup {"c"}
    /\ heads' = IF Mode = "ReplaceMerge" /\ phase = "done" THEN {"c"} ELSE heads \cup {"c"}
    /\ UNCHANGED <<readSet, parents, phase, retried>>

Read ==
    /\ phase = "read" /\ readSet' = heads /\ phase' = "write"
    /\ UNCHANGED <<received, heads, parents, retried>>

Reconcile ==
    /\ phase = "write"
    /\ IF heads = readSet \/ Mode = "BlindReplace"
       THEN /\ heads' = {"merged"} /\ parents' = readSet /\ phase' = "done"
            /\ UNCHANGED retried
       ELSE /\ phase' = "read" /\ retried' = TRUE /\ UNCHANGED <<heads, parents>>
    /\ UNCHANGED <<received, readSet>>

Work == Read \/ Reconcile
Next == Work \/ Arrive \/ (phase = "done" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Work)

TypeOK ==
    /\ received \subseteq Edits /\ heads \subseteq (Edits \cup {"merged"})
    /\ readSet \subseteq Edits /\ parents \subseteq Edits
    /\ phase \in {"read", "write", "done"} /\ retried \in BOOLEAN
NoLostEdit ==
    received = (heads \cap Edits) \cup (IF "merged" \in heads THEN parents ELSE {})
Decides == <>(phase = "done")
NoRetryWitness == ~(retried /\ heads = {"merged"} /\ parents = Edits)
NoDivergenceWitness == ~(phase = "done" /\ heads = {"merged", "c"})
=====================================================================
