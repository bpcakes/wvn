--------------------------- MODULE Lifecycle ---------------------------
EXTENDS Naturals
CONSTANT Mode
Base == {"p"}
Delta == {"tree","data"}
Keys == Base \cup Delta \cup {"seed","orphan"}
VARIABLES pub, seed, permitted, sameRepo, hit, active, disk, observed, replied, verified, crash, cut, cold
v == <<pub,seed,permitted,sameRepo,hit,active,disk,observed,replied,verified,crash,cut,cold>>
Init ==
  /\ pub = "have" /\ seed = "idle" /\ permitted \in BOOLEAN /\ sameRepo \in BOOLEAN
  /\ hit = FALSE /\ active = Base /\ disk = Base \cup {"orphan"} /\ observed = Base
  /\ replied = FALSE /\ verified = {} /\ crash = "none" /\ cut = {} /\ cold = {}
Have ==
  /\ pub = "have" /\ pub' = IF sameRepo THEN "stage" ELSE "refused"
  /\ hit' = ((permitted \/ Mode = "ScopeLeak") /\ (sameRepo \/ Mode = "WrongBase"))
  /\ UNCHANGED <<seed,permitted,sameRepo,active,disk,observed,replied,verified,crash,cut,cold>>
Put ==
  /\ pub = "stage" /\ pub' = "sealed"
  /\ disk' = disk \cup (IF Mode = "OmitTree" THEN {"data"} ELSE Delta)
  /\ verified' = IF Mode = "NoVerification" THEN verified ELSE verified \cup (disk' \cap Delta)
  /\ replied' = (Mode = "ReplyEarly")
  /\ UNCHANGED <<seed,permitted,sameRepo,hit,active,observed,crash,cut,cold>>
Commit ==
  /\ pub = "sealed" /\ pub' = "committed" /\ active' = active \cup (disk \cap Delta)
  /\ observed' = observed \cup (disk \cap Delta)
  /\ UNCHANGED <<seed,permitted,sameRepo,hit,disk,replied,verified,crash,cut,cold>>
Reply ==
  /\ pub = "committed" /\ pub' = "done" /\ replied' = TRUE
  /\ UNCHANGED <<seed,permitted,sameRepo,hit,active,disk,observed,verified,crash,cut,cold>>
Snapshot ==
  /\ seed = "idle" /\ seed' = "planned" /\ cut' = active
  /\ UNCHANGED <<pub,permitted,sameRepo,hit,active,disk,observed,replied,verified,crash,cold>>
SeedPut ==
  /\ seed = "planned" /\ seed' = "staged"
  /\ disk' = disk \cup {"seed"} /\ verified' = verified \cup {"seed"}
  /\ UNCHANGED <<pub,permitted,sameRepo,hit,active,observed,replied,crash,cut,cold>>
Add ==
  /\ seed = "staged" /\ seed' = "registered"
  /\ active' = (IF Mode = "RetireL0" THEN {} ELSE active) \cup {"seed"}
  /\ observed' = observed \cup {"seed"}
  /\ UNCHANGED <<pub,permitted,sameRepo,hit,disk,replied,verified,crash,cut,cold>>
Crash ==
  /\ crash = "none" /\ pub \in {"sealed","committed"} /\ crash' = pub
  /\ active' = IF Mode = "ForgetOnCrash" THEN Base ELSE active
  /\ UNCHANGED <<pub,seed,permitted,sameRepo,hit,disk,observed,replied,verified,cut,cold>>
Scrub ==
  /\ "orphan" \in disk /\ disk' = disk \ (IF Mode = "ActiveScrub" THEN Base \cup {"orphan"} ELSE {"orphan"})
  /\ UNCHANGED <<pub,seed,permitted,sameRepo,hit,active,observed,replied,verified,crash,cut,cold>>
Hydrate ==
  /\ seed = "registered" /\ pub = "done" /\ cold = {}
  /\ cold' = cut \cup (IF Mode = "SeedOnly" THEN {} ELSE (active \cap Delta) \ cut)
  /\ UNCHANGED <<pub,seed,permitted,sameRepo,hit,active,disk,observed,replied,verified,crash,cut>>
Done == seed = "registered" /\ "orphan" \notin disk /\ (pub = "refused" \/ cold # {})
Work == Have \/ Put \/ Commit \/ Reply \/ Snapshot \/ SeedPut \/ Add \/ Crash \/ Scrub \/ Hydrate
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ pub \in {"have","refused","stage","sealed","committed","done"}
  /\ seed \in {"idle","planned","staged","registered"}
  /\ {permitted,sameRepo,hit,replied} \subseteq BOOLEAN /\ crash \in {"none","sealed","committed"}
  /\ {active,disk,observed,verified,cut,cold} \subseteq SUBSET Keys
Online == observed = active /\ (hit => Base \subseteq active)
Atomic == pub \notin {"committed","done"} => active \cap Delta = {}
Effective == hit => permitted
Local == hit => sameRepo
Verified == active \subseteq Base \cup verified
Closure == pub \in {"committed","done"} => Delta \subseteq active
Durable == replied => pub \in {"committed","done"}
Physical == active \subseteq disk
Cold == cold # {} => Base \cup Delta \subseteq cold
Finishes == <>Done
NoHit == ~(Done /\ hit /\ active = Keys \ {"orphan"})
NoBlocked == ~(Done /\ ~hit /\ sameRepo /\ replied)
NoRetry == ~(Done /\ crash = "committed")
NoEarlySeed == ~(Done /\ cut = Base /\ replied)
NoLateSeed == ~(Done /\ Delta \subseteq cut)
NoMissing == ~(Done /\ pub = "refused")
==============================================================================
