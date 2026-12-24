----------------------------- MODULE JobRecovery -----------------------------
EXTENDS Naturals
CONSTANT Mode
\* The origin Runner and wvnd can disagree. A received reply is
\* independent of whether the remote attempt has actually stopped.
VARIABLES remote, local, cert, newAttempt, up, recovered, identity, binding, accepted
v == <<remote,local,cert,newAttempt,up,recovered,identity,binding,accepted>>
Terminal == {"settled","rejected"}
Closed == {"neverStarted","clean"}
Init ==
    /\ remote = "queued" /\ local = "uncertain" /\ cert \in BOOLEAN
    /\ newAttempt = FALSE /\ up = TRUE /\ recovered = FALSE
    /\ identity \in BOOLEAN /\ binding \in BOOLEAN /\ accepted = FALSE

Run ==
    /\ remote = "queued" /\ remote' \in {"running","neverStarted"}
    /\ UNCHANGED <<local,cert,newAttempt,up,recovered,identity,binding,accepted>>
Exit ==
    /\ remote = "running" /\ remote' = "exited"
    /\ UNCHANGED <<local,cert,newAttempt,up,recovered,identity,binding,accepted>>
Cleanup ==
    /\ remote = "exited" /\ remote' = "clean"
    /\ UNCHANGED <<local,cert,newAttempt,up,recovered,identity,binding,accepted>>

\* A wrong origin or job attempt is never evidence of terminal status.
Resolve ==
    /\ up /\ local = "uncertain"
    /\ (remote \in Closed \/ cert \/ Mode = "AssumeLost"
        \/ (Mode = "NoCleanup" /\ remote = "exited")
        \/ (Mode = "WrongKey" /\ ~identity))
    /\ newAttempt' = TRUE /\ local' = "retried"
    /\ UNCHANGED <<remote,cert,up,recovered,identity,binding,accepted>>

Settle ==
    /\ up /\ local = "retried"
    /\ accepted' = ((identity \/ Mode = "ForeignReply") /\ (binding \/ Mode = "WrongBinding"))
    /\ local' = IF accepted' THEN "settled" ELSE "rejected"
    /\ UNCHANGED <<remote,cert,newAttempt,up,recovered,identity,binding>>

Crash ==
    /\ up /\ up' = FALSE
    /\ recovered' = (recovered \/ local = "uncertain")
    /\ UNCHANGED <<remote,local,cert,newAttempt,identity,binding,accepted>>
Restart ==
    /\ ~up /\ up' = TRUE
    /\ newAttempt' = (newAttempt \/ (Mode = "ForgetReservation" /\ local = "uncertain"))
    /\ UNCHANGED <<remote,local,cert,recovered,identity,binding,accepted>>

Execution == Run \/ Exit \/ Cleanup
Work == Resolve \/ Settle
Next == Execution \/ Work \/ Crash \/ Restart
Spec == Init /\ [][Next]_v /\ WF_v(Execution) /\ WF_v(Work)
TypeOK ==
    /\ remote \in (Closed \cup {"queued","running","exited"})
    /\ local \in (Terminal \cup {"uncertain","retried"})
    /\ {cert,newAttempt,up,recovered,identity,binding,accepted} \subseteq BOOLEAN
NoUnsafeRetry == newAttempt => cert \/ remote \in Closed
ExactResult == accepted => identity /\ binding
Decision == (<>[]up) => <>(local \in Terminal)
NoClean == ~(remote = "clean" /\ recovered /\ ~cert /\ accepted)
NoCertified == ~(remote = "running" /\ newAttempt /\ cert)
NoReject == ~(remote = "neverStarted" /\ local = "rejected" /\ identity /\ ~binding)
=============================================================================
