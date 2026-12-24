----------------------------- MODULE PassExpiry -----------------------------
EXTENDS Naturals
CONSTANT Mode
\* sharded MUT-QUE-03. A fixed healthy main, one required Check and one
\* authenticated old Pass. The next two failures get fresh attempt IDs.
VARIABLES phase, cause, recorded, live, failures, landed, evicted, recovered
v == <<phase,cause,recorded,live,failures,landed,evicted,recovered>>
Init ==
  /\ phase="queued" /\ cause \in {"none","expired","tainted","generation"}
  /\ recorded=FALSE /\ live=FALSE /\ failures=0 /\ landed=FALSE /\ evicted=FALSE /\ recovered=FALSE
Pass ==
  /\ phase="queued" /\ phase'="waiting" /\ recorded'=TRUE /\ live'=TRUE
  /\ UNCHANGED <<cause,failures,landed,evicted,recovered>>
Delay ==
  /\ phase="waiting" /\ phase'="attempt" /\ live'=(cause="none")
  /\ UNCHANGED <<cause,recorded,failures,landed,evicted,recovered>>
Land ==
  /\ phase="attempt" /\ (live \/ Mode="TrustPassed")
  /\ phase'="finished" /\ landed'=TRUE
  /\ UNCHANGED <<cause,recorded,live,failures,evicted,recovered>>
Recover ==
  /\ phase="attempt" /\ ~live /\ ~recovered /\ recovered'=TRUE
  /\ failures'=IF Mode="CountInfra" THEN 1 ELSE 0
  /\ UNCHANGED <<phase,cause,recorded,live,landed,evicted>>
Fail ==
  /\ phase \in {"attempt","retry"} /\ ~live
  /\ phase'=IF phase="attempt" THEN "retry" ELSE "evicted"
  /\ failures'=IF recorded /\ Mode = "PermanentVeto" THEN failures ELSE failures+1
  /\ evicted'=(failures'>=2)
  /\ UNCHANGED <<cause,recorded,live,landed,recovered>>
Done == phase \in {"evicted","finished"}
Work == Pass \/ Delay \/ Recover \/ Land \/ Fail
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"queued","waiting","attempt","retry","evicted","finished"}
  /\ cause \in {"none","expired","tainted","generation"} /\ failures \in 0..3
  /\ {recorded,live,landed,evicted,recovered} \subseteq BOOLEAN
Eligibility == landed => live
Veto == phase="retry" => failures=1
NoInfra == phase="attempt" /\ recovered => failures=0
Observation == Done => (landed \/ evicted) /\ ~(landed /\ evicted) /\ (evicted => failures=2)
Drains == <>Done
NoLive == ~landed
NoExpired == ~(phase="evicted" /\ cause="expired" /\ ~recovered)
NoRecovery == ~(phase="evicted" /\ cause="expired" /\ recovered)
NoTaint == ~(phase="evicted" /\ cause="tainted")
NoGeneration == ~(phase="evicted" /\ cause="generation")
===============================================================================
