----------------------------- MODULE InstallHold -----------------------------
EXTENDS Naturals
CONSTANT Mode
\* Two selections of the same snapshot. A retried cleanup for selection 1
\* succeeded, but its original request might still arrive. The live hold
\* in this model protects selection 2. Acquiring it requires a live backup.
\* A recorded installation includes the verified DB and authority generation.
VARIABLES phase, hold, expired, previous, installed, restarted, resumed
v == <<phase,hold,expired,previous,installed,restarted,resumed>>
Init ==
    /\ phase = "select" /\ hold = FALSE /\ expired = FALSE
    /\ previous = TRUE /\ installed = FALSE /\ restarted = FALSE /\ resumed = FALSE

Acquire ==
    /\ phase = "select" /\ ~expired /\ phase' = "A" /\ hold' = TRUE
    /\ UNCHANGED <<expired,previous,installed,restarted,resumed>>
LateCleanup ==
    /\ previous /\ previous' = FALSE
    /\ hold' = IF Mode = "BackupIdOnly" THEN FALSE ELSE hold
    /\ UNCHANGED <<phase,expired,installed,restarted,resumed>>
Expire ==
    /\ phase # "select" /\ ~expired /\ expired' = TRUE
    /\ UNCHANGED <<phase,hold,previous,installed,restarted,resumed>>
Prepare ==
    /\ phase = "A" /\ phase' = "verify"
    /\ UNCHANGED <<hold,expired,previous,installed,restarted,resumed>>
Commit ==
    /\ phase = "verify" /\ phase' = "committed" /\ installed' = TRUE
    /\ UNCHANGED <<hold,expired,previous,restarted,resumed>>
Release ==
    /\ phase = "committed" /\ phase' = "released" /\ hold' = FALSE
    /\ UNCHANGED <<expired,previous,installed,restarted,resumed>>
\* A crash after release can lose even the acknowledgement of that release.
\* A verified durable installation can finish cleanup idempotently and
\* reopen. It must not be discarded and silently reselected past expiry.
Restart ==
    /\ ~restarted /\ phase \in {"A","verify","committed","released"}
    /\ restarted' = TRUE
    /\ IF installed /\ Mode # "AlwaysStartOver"
       THEN /\ phase' = "committed" /\ resumed' = TRUE /\ installed' = TRUE
       ELSE /\ phase' = "A" /\ resumed' = FALSE /\ installed' = FALSE
    /\ UNCHANGED <<hold,expired,previous>>
Open ==
    /\ phase \in (IF Mode = "SkipCommit" THEN {"verify","released"} ELSE {"released"})
    /\ phase' = "ready"
    /\ UNCHANGED <<hold,expired,previous,installed,restarted,resumed>>
Work == Acquire \/ Prepare \/ Commit \/ Release \/ Open
Next == Work \/ LateCleanup \/ Expire \/ Restart \/ (phase = "ready" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
    /\ phase \in {"select","A","verify","committed","released","ready"}
    /\ {hold,expired,previous,installed,restarted,resumed} \subseteq BOOLEAN
Protected == (phase \in {"A","verify"} /\ expired) => hold
Installed == phase = "ready" => (installed /\ ~hold)
Finishes == <>(phase = "ready")
NoLostReply == ~(resumed /\ expired /\ phase = "committed" /\ ~hold)
NoLateAttempt == ~(phase = "verify" /\ ~previous /\ expired /\ hold)
NoCleanRestart == ~(phase = "ready" /\ restarted /\ ~resumed /\ expired)
=============================================================================
