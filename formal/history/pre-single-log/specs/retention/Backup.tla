--------------------------- MODULE Backup ---------------------------
EXTENDS Naturals
CONSTANT Mode
\* Offline stress only. One active Pack, one possible swap, one backup with a Reader pin.
\* Pack 0 retires at Storage epoch 0. A later Reader pin can still see epoch 0.
VARIABLES phase, gen, disk, pin, epoch, snapshot, lapsed, copied, retiredDuringCopy
vars == <<phase, gen, disk, pin, epoch, snapshot, lapsed, copied, retiredDuringCopy>>
Terminal == {"done", "aborted"}

Init ==
    /\ phase = "idle" /\ gen = 0 /\ disk = {0} /\ pin = "none"
    /\ epoch = 0 /\ snapshot = {} /\ lapsed = FALSE /\ copied = FALSE
    /\ retiredDuringCopy = FALSE

Pin ==
    /\ phase = "idle" /\ phase' = "pinned"
    /\ pin' = "valid" /\ epoch' \in 0..gen
    /\ UNCHANGED <<gen, disk, snapshot, lapsed, copied, retiredDuringCopy>>

Snapshot ==
    /\ phase = "pinned" /\ phase' = "before"
    \* A retired file awaiting cleanup can still have a catalog row.
    /\ snapshot' = IF Mode = "AllListed" THEN disk ELSE {gen}
    /\ UNCHANGED <<gen, disk, pin, epoch, lapsed, copied, retiredDuringCopy>>

\* An expired row can remain until a separate cleanup transaction.
Expire ==
    /\ pin = "valid" /\ pin' = "expired" /\ lapsed' = TRUE
    /\ UNCHANGED <<phase, gen, disk, epoch, snapshot, copied, retiredDuringCopy>>

Purge ==
    /\ pin = "expired" /\ pin' = "none"
    /\ UNCHANGED <<phase, gen, disk, epoch, snapshot, lapsed, copied, retiredDuringCopy>>

Renew ==
    /\ phase \in {"before", "after"}
    /\ IF pin = "valid" \/ (Mode = "RowOnly" /\ pin = "expired")
       THEN /\ phase' = IF phase = "before" THEN "copy" ELSE "done"
            /\ pin' = IF phase = "before" THEN "valid" ELSE "none"
            /\ UNCHANGED copied
       ELSE /\ phase' = "aborted" /\ pin' = "none" /\ copied' = FALSE
    /\ UNCHANGED <<gen, disk, epoch, snapshot, lapsed, retiredDuringCopy>>

Copy ==
    /\ phase = "copy"
    /\ IF snapshot \subseteq disk
       THEN /\ copied' = TRUE /\ phase' = "after" /\ UNCHANGED pin
       ELSE /\ copied' = FALSE /\ phase' = "aborted" /\ pin' = "none"
    /\ UNCHANGED <<gen, disk, epoch, snapshot, lapsed, retiredDuringCopy>>

Swap ==
    /\ gen = 0 /\ gen' = 1 /\ disk' = disk \cup {1}
    /\ retiredDuringCopy' = (phase = "copy")
    /\ UNCHANGED <<phase, pin, epoch, snapshot, lapsed, copied>>

Reap ==
    /\ gen = 1 /\ 0 \in disk
    /\ pin # "valid" \/ 0 < epoch \/ (Mode = "EqualEpoch" /\ 0 = epoch)
    /\ disk' = disk \ {0}
    /\ pin' = IF pin = "expired" THEN "none" ELSE pin
    /\ UNCHANGED <<phase, gen, epoch, snapshot, lapsed, copied, retiredDuringCopy>>

Work == Snapshot \/ Renew \/ Copy
Next == Pin \/ Work \/ Expire \/ Purge \/ Swap \/ Reap
        \/ (phase \in Terminal /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Work)

TypeOK ==
    /\ phase \in {"idle","pinned","before","copy","after"} \cup Terminal
    /\ {gen, epoch} \subseteq 0..1 /\ disk \subseteq 0..1 /\ snapshot \subseteq 0..1
    /\ pin \in {"valid", "expired", "none"}
    /\ {lapsed, copied, retiredDuringCopy} \subseteq BOOLEAN

PinProtectsSnapshot ==
    (pin = "valid" /\ phase \in {"before","copy","after"}) => snapshot \subseteq disk
CompleteOnlyWithContinuousPin == phase = "done" => (copied /\ ~lapsed)
DiscardOnAbort == phase = "aborted" => ~copied
FinishesOrAborts == (phase = "pinned") ~> (phase \in Terminal)
NoBackupWitness == ~(phase = "done" /\ retiredDuringCopy /\ snapshot = {0} /\ disk = {1})
=====================================================================
