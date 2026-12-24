-------------------------- MODULE Reclamation --------------------------
EXTENDS Naturals
CONSTANT Mode
\* One content-addressed Pack, initially an old unregistered object.
\* The upload reuses its key. A delete issued off-lock can complete after
\* a process restart. busy is a durable exclusion record held until drain.
VARIABLES bytes, old, scan, busy, pending, put, live, up, recovered
v == <<bytes, old, scan, busy, pending, put, live, up, recovered>>
Init ==
    /\ bytes = TRUE /\ old = TRUE /\ scan = "idle" /\ busy = FALSE
    /\ pending = FALSE /\ put = "none" /\ live = FALSE
    /\ up = TRUE /\ recovered = FALSE

\* Age stands for strictly more than 24h. Listing is NOT a reservation.
ListOld ==
    /\ up /\ old /\ bytes /\ scan = "idle" /\ scan' = "listed"
    /\ UNCHANGED <<bytes, old, busy, pending, put, live, up, recovered>>

ClaimDelete ==
    /\ up /\ scan = "listed" /\ ~live
    /\ (~pending \/ Mode = "IgnorePending")
    /\ scan' = "issued" /\ busy' = (Mode # "CheckThenDelete")
    /\ UNCHANGED <<bytes, old, pending, put, live, up, recovered>>

\* The last storage request can drain even while wvnd is down.
ApplyDelete ==
    /\ scan = "issued" /\ scan' = "drained"
    /\ bytes' = FALSE /\ old' = FALSE
    /\ UNCHANGED <<busy, pending, put, live, up, recovered>>

FinishDelete ==
    /\ up /\ scan = "drained" /\ scan' = "done" /\ busy' = FALSE
    /\ UNCHANGED <<bytes, old, pending, put, live, up, recovered>>

Reserve ==
    /\ up /\ ~busy /\ ~pending /\ put = "none" /\ ~live
    /\ pending' = TRUE
    /\ UNCHANGED <<bytes, old, scan, busy, put, live, up, recovered>>

PutIfAbsent ==
    /\ up /\ pending /\ put = "none"
    /\ put' = IF bytes THEN "verifiedExisting" ELSE "verifiedNew"
    /\ bytes' = TRUE
    /\ UNCHANGED <<old, scan, busy, pending, live, up, recovered>>

ExpireOwner ==
    /\ pending /\ pending' = FALSE
    /\ put' = IF Mode = "StaleOwner" THEN put ELSE "none"
    /\ UNCHANGED <<bytes, old, scan, busy, live, up, recovered>>

Register ==
    /\ up /\ ~live /\ put # "none"
    /\ ((pending /\ ~busy) \/ Mode = "StaleOwner")
    /\ live' = TRUE /\ pending' = FALSE
    /\ UNCHANGED <<bytes, old, scan, busy, put, up, recovered>>

Crash ==
    /\ up /\ up' = FALSE
    /\ busy' = IF Mode = "VolatileFence" THEN FALSE ELSE busy
    /\ UNCHANGED <<bytes, old, scan, pending, put, live, recovered>>
Restart ==
    /\ ~up /\ up' = TRUE /\ recovered' = (recovered \/ scan = "issued")
    /\ UNCHANGED <<bytes, old, scan, busy, pending, put, live>>

Progress == ApplyDelete \/ FinishDelete
Next == ListOld \/ ClaimDelete \/ Progress \/ Reserve \/ PutIfAbsent
        \/ ExpireOwner \/ Register \/ Crash \/ Restart
Spec == Init /\ [][Next]_v /\ WF_v(Progress)
TypeOK ==
    /\ {bytes,old,busy,pending,live,up,recovered} \subseteq BOOLEAN
    /\ scan \in {"idle","listed","issued","drained","done"}
    /\ put \in {"none","verifiedNew","verifiedExisting"}
Durable == live => bytes
EventuallyDrained == (<>[]up) => ((scan = "issued") ~> (scan = "done"))
NoReuse == ~(live /\ put = "verifiedExisting")
NoAfterDelete == ~(live /\ put = "verifiedNew" /\ recovered /\ scan = "done")
=========================================================================
