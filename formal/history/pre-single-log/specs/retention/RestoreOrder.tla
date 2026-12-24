-------------------------- MODULE RestoreOrder --------------------------
EXTENDS Naturals
CONSTANT Mode
\* The old cut has generation zero, a pre-revert Receipt, no allocations,
\* no Claim and no later backup. External generation 1 has all of these
\* obligations. The safe refinement persists the next generation with
\* no SQLite transaction open. Both hold cleanup and traffic follow COMMIT.
VARIABLES phase, tx, io, held, expired, crashed, external, seen, localGen,
          restored, online, reaping
v == <<phase,tx,io,held,expired,crashed,external,seen,localGen,restored,online,reaping>>
Obligations == {"sequence","claim","quarantine","backup","taint","signer"}
Final == phase = "ready"
Init ==
    /\ phase = "select" /\ tx = FALSE /\ io = FALSE /\ held = FALSE /\ expired = FALSE /\ crashed = FALSE
    /\ external = 1 /\ seen = 0 /\ localGen = 0 /\ restored = {}
    /\ online = FALSE /\ reaping = FALSE

Hold ==
    /\ phase = "select" /\ phase' = "A" /\ held' = TRUE /\ io' = TRUE
    /\ UNCHANGED <<tx,expired,crashed,external,seen,localGen,restored,online,reaping>>
Sanitize ==
    /\ phase = "A" /\ phase' = "B" /\ tx' = TRUE /\ io' = FALSE
    /\ localGen' = 0 /\ restored' = {}
    /\ UNCHANGED <<held,expired,crashed,external,seen,online,reaping>>
Scan ==
    /\ phase = "B" /\ phase' = "persist" /\ tx' = FALSE /\ io' = TRUE
    /\ seen' = external
    /\ UNCHANGED <<held,expired,crashed,external,localGen,restored,online,reaping>>
Persist ==
    /\ phase = "persist" /\ phase' = "reconcile"
    /\ tx' = (Mode = "LockedGeneration") /\ io' = (Mode # "OnlyLocalGeneration")
    /\ external' = IF Mode = "OnlyLocalGeneration" THEN external ELSE seen+1
    /\ online' = (Mode = "OpenBeforeCommit")
    /\ held' = (Mode # "ReleaseBeforeCommit")
    /\ UNCHANGED <<expired,crashed,seen,localGen,restored,reaping>>
Commit ==
    /\ phase = "reconcile" /\ phase' = "cleanup" /\ tx' = TRUE /\ io' = FALSE
    /\ localGen' = seen+1
    /\ restored' = CASE Mode = "SkipTaintLedger" -> Obligations \ {"taint"}
                     [] Mode = "SkipSignerLedger" -> Obligations \ {"signer"}
                     [] Mode = "DropExternalObligation" -> Obligations \ {"sequence"}
                     [] OTHER -> Obligations
    /\ UNCHANGED <<held,expired,crashed,external,seen,online,reaping>>
Release ==
    /\ phase = "cleanup" /\ phase' = "ready"
    /\ tx' = (Mode = "LockedRelease") /\ io' = TRUE
    /\ held' = (Mode = "OnlyReleaseExpired" /\ ~expired)
    /\ online' = TRUE /\ reaping' = TRUE
    /\ UNCHANGED <<expired,crashed,external,seen,localGen,restored>>
Expire ==
    /\ held /\ ~expired /\ expired' = TRUE
    /\ UNCHANGED <<phase,tx,io,held,crashed,external,seen,localGen,restored,online,reaping>>
\* Crash at an action boundary, including the lost acknowledgement of
\* the external write. Phase A starts again under the same durable hold.
Restart ==
    /\ ~crashed /\ held /\ ~Final /\ crashed' = TRUE
    /\ phase' = "A" /\ tx' = FALSE /\ io' = FALSE /\ seen' = 0
    /\ UNCHANGED <<expired,held,external,localGen,restored,online,reaping>>

Progress == Hold \/ Sanitize \/ Scan \/ Persist \/ Commit \/ Release
Next == Progress \/ Restart \/ Expire \/ (Final /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Progress)
TypeOK ==
    /\ phase \in {"select","A","B","persist","reconcile","cleanup","ready"}
    /\ {tx,io,held,expired,crashed,online,reaping} \subseteq BOOLEAN
    /\ {seen,localGen,external} \subseteq 0..3 /\ restored \subseteq Obligations
NoLockedIO == ~(tx /\ io)
OnlyReady == (online \/ reaping) => Final
Protected == phase \in {"A","B","persist","reconcile","cleanup"} => held
NoLeakedHold == Final => ~held
Fenced == Final => (localGen = external /\ localGen > 1)
Replay == Final => {"sequence","claim","quarantine","backup"} \subseteq restored
NoOldReceipt == Final => "taint" \in restored
NoRevivedSigner == Final => "signer" \in restored
Finishes == <>Final
NoRetry == ~(Final /\ crashed /\ external = 3)
NoLateInstall == ~(Final /\ expired /\ crashed /\ ~held)
NoImmediate == ~(Final /\ ~expired /\ ~crashed /\ ~held)
============================================================================
