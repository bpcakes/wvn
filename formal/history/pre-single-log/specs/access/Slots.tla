----------------------------- MODULE Slots -----------------------------
CONSTANT Mode
\* One transition between Slot leases. Positive OS confirmation is assumed sound.
\* A surviving writer can write only to the old directory it still holds.
VARIABLES phase, writer, proof, oldDirty, selected, dirty, lateWrite
vars == <<phase, writer, proof, oldDirty, selected, dirty, lateWrite>>

Init ==
    /\ phase = "stop" /\ writer = TRUE /\ proof = "pending"
    /\ oldDirty \in BOOLEAN /\ selected = "none" /\ dirty = FALSE /\ lateWrite = FALSE

Stop ==
    /\ phase = "stop" /\ writer' \in BOOLEAN /\ phase' = "inspect"
    /\ UNCHANGED <<proof, oldDirty, selected, dirty, lateWrite>>

Inspect ==
    /\ phase = "inspect" /\ phase' = "prepare"
    /\ proof' \in IF writer THEN {"unknown"} ELSE {"unknown", "clear"}
    /\ UNCHANGED <<writer, oldDirty, selected, dirty, lateWrite>>

Prepare ==
    /\ phase = "prepare" /\ phase' = "scan"
    /\ selected' = IF proof = "clear" \/ Mode = "TrustRelease" THEN "old" ELSE "fresh"
    /\ dirty' = (selected' = "old" /\ oldDirty)
    /\ UNCHANGED <<writer, proof, oldDirty, lateWrite>>

\* A cached stat says "clean" even for dirty bytes. A live scan sees them.
Scan ==
    /\ phase = "scan" /\ phase' = IF dirty /\ Mode # "TrustStat" THEN "reset" ELSE "issued"
    /\ UNCHANGED <<writer, proof, oldDirty, selected, dirty, lateWrite>>

Reset ==
    /\ phase = "reset" /\ phase' = "scan" /\ dirty' = FALSE
    /\ UNCHANGED <<writer, proof, oldDirty, selected, lateWrite>>

DelayedWrite ==
    /\ phase = "issued" /\ writer /\ ~lateWrite
    /\ oldDirty' = TRUE /\ lateWrite' = TRUE
    /\ dirty' = IF selected = "old" THEN TRUE ELSE dirty
    /\ UNCHANGED <<phase, writer, proof, selected>>

Work == Stop \/ Inspect \/ Prepare \/ Scan \/ Reset
Next == Work \/ DelayedWrite \/ (phase = "issued" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Work)

TypeOK ==
    /\ phase \in {"stop", "inspect", "prepare", "scan", "reset", "issued"}
    /\ proof \in {"pending", "clear", "unknown"} /\ selected \in {"none", "old", "fresh"}
    /\ {writer, oldDirty, dirty, lateWrite} \subseteq BOOLEAN
Quarantine == selected = "old" => (proof = "clear" /\ ~writer)
Clean == phase = "issued" => ~dirty
Issued == <>(phase = "issued")
NoLateWriterWitness == ~(lateWrite /\ selected = "fresh" /\ ~dirty)
NoResetWitness == ~(phase = "issued" /\ oldDirty /\ selected = "old" /\ ~dirty)
=====================================================================
