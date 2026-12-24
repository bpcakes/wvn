--------------------------- MODULE EffectRecovery ---------------------------
EXTENDS Naturals
CONSTANT Mode
\* One original DeployStep and up to one retry. A delayed request can
\* still commit after the Runner stops. A definitive NotApplied excludes it.
Op == <<1,72,16,63>>
Other == <<1,72,17,63>>
Prior == <<62,3>>
Fates == {"never","absent","pending","applied"}
VARIABLES phase, fate, native, visible, irreversible, operator, origin, attempt, stopped,
          intent, recorded, previous, remote, late, answer, observed, resolution
fixed == <<fate,native,visible,irreversible,operator>>
request == <<origin,attempt>>
ledger == <<intent,recorded,previous>>
result == <<answer,observed,resolution>>
v == <<phase,fixed,request,stopped,ledger,remote,late,result>>
Init ==
  /\ phase = "new" /\ fate \in Fates /\ native \in BOOLEAN /\ visible \in BOOLEAN
  /\ irreversible \in BOOLEAN /\ operator \in {"none","authorized","denied"}
  /\ origin = <<>> /\ attempt = 0 /\ stopped = FALSE /\ intent = FALSE
  /\ recorded = FALSE /\ previous = Prior /\ remote = 0 /\ late = FALSE
  /\ answer = "none" /\ observed = <<>> /\ resolution = FALSE
Dispatch ==
  /\ phase = "new" /\ phase' = "apply"
  /\ origin' = IF Mode = "NoDispatch" THEN <<>> ELSE Op
  /\ attempt' = 1 /\ intent' = (irreversible /\ Mode # "LateIntent")
  /\ UNCHANGED <<fixed,stopped,recorded,previous,remote,late,result>>
Crash ==
  /\ phase = "apply" /\ phase' = "uncertain"
  /\ remote' = IF fate = "applied" THEN 1 ELSE 0
  /\ late' = (fate = "pending")
  /\ UNCHANGED <<fixed,request,stopped,ledger,result>>
Recover ==
  /\ phase = "uncertain" /\ phase' = "stopped"
  /\ stopped' = (Mode # "Early")
  /\ UNCHANGED <<fixed,request,ledger,remote,late,result>>
Reconcile ==
  /\ phase = "stopped"
  /\ answer' = IF fate = "never" THEN "NeverStarted"
               ELSE IF native THEN "dedup"
               ELSE IF Mode = "CleanupRetry" /\ remote = 1 THEN "NotApplied"
               ELSE IF Mode = "NoProof" /\ fate = "absent" THEN "Applied"
               ELSE IF Mode = "AbsenceOnly" /\ late THEN "NotApplied"
               ELSE IF ~visible \/ late THEN "Unknown"
               ELSE IF remote = 1 THEN "Applied" ELSE "NotApplied"
  /\ observed' = IF Mode = "WrongIdentity" THEN Other ELSE origin
  /\ phase' = CASE answer' = "Applied" -> "observed"
                [] answer' = "Unknown" -> "halted"
                [] OTHER -> "retry"
  /\ UNCHANGED <<fixed,request,ledger,stopped,remote,late,resolution>>
Resolve ==
  /\ phase = "halted"
  /\ LET allow == operator = "authorized" \/ Mode = "NoAuthority"
     IN /\ resolution' = (allow /\ Mode # "Unrecorded")
        /\ phase' = IF ~allow THEN "hold"
                    ELSE IF remote = 1 \/ late THEN "observed" ELSE "retry"
  /\ remote' = IF late THEN 1 ELSE remote
  /\ late' = FALSE
  /\ UNCHANGED <<fixed,request,ledger,stopped,answer,observed>>
Retry ==
  /\ phase = "retry" /\ phase' = "fresh"
  /\ origin' = IF Mode = "ChangedOp" THEN Other ELSE origin
  /\ attempt' = IF Mode = "SameAttempt" THEN attempt ELSE 2
  /\ UNCHANGED <<fixed,ledger,stopped,remote,late,result>>
Execute ==
  /\ phase = "fresh" /\ phase' = "observed"
  /\ remote' = IF native /\ Mode # "NoDedup" THEN 1 ELSE remote+1
  /\ late' = (late /\ ~native)
  /\ UNCHANGED <<fixed,request,ledger,stopped,result>>
Record ==
  /\ phase = "observed" /\ phase' = "restart"
  /\ recorded' = irreversible /\ remote' = IF late THEN remote+1 ELSE remote
  /\ late' = FALSE
  /\ UNCHANGED <<fixed,request,intent,previous,stopped,result>>
Reopen ==
  /\ phase = "restart" /\ phase' = "done"
  /\ recorded' = (recorded /\ Mode # "RestoreForgets")
  /\ previous' = CASE Mode = "OtherRelease" -> <<61,3>>
                   [] Mode = "OtherActivation" -> <<62,7>>
                   [] OTHER -> previous
  /\ UNCHANGED <<fixed,request,intent,stopped,remote,late,result>>
Done == phase \in {"hold","done"}
Work == Dispatch \/ Crash \/ Recover \/ Reconcile \/ Resolve \/ Retry \/ Execute \/ Record \/ Reopen
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"new","apply","uncertain","stopped","halted","retry","fresh","observed","restart","hold","done"}
  /\ fate \in Fates /\ attempt \in 0..2 /\ remote \in 0..2
  /\ {native,visible,irreversible,stopped,intent,recorded,late,resolution} \subseteq BOOLEAN
  /\ answer \in {"none","NeverStarted","dedup","Applied","NotApplied","Unknown"}
  /\ {origin,observed} \subseteq {<<>>,Op,Other}
Once == remote <= 1
Settled == phase = "done" => remote = 1 /\ ~late /\ answer # "none"
Exact == answer # "none" => observed = Op
Guard == phase = "done" /\ irreversible => recorded
Identity == phase # "new" => origin = Op
Fresh == phase = "fresh" => attempt = 2
Stopped == answer # "none" => stopped
Protected == phase # "new" /\ irreversible => intent
PriorBound == previous = Prior
Authorized == resolution => operator = "authorized"
Held == answer = "Unknown" /\ phase \notin {"halted","hold"} => resolution
NoRepeat == answer = "Applied" => attempt = 1
Resolves == <>Done
NoRecovered == ~(phase = "done" /\ answer = "Applied" /\ attempt = 1)
NoRetried == ~(phase = "done" /\ answer = "NotApplied" /\ attempt = 2)
NoBlocked == ~(phase = "hold" /\ remote = 1)
NoUnknown == ~(phase = "hold" /\ remote = 0)
NoGuard == ~(phase = "done" /\ remote = 1 /\ recorded)
NoNever == ~(phase = "done" /\ answer = "NeverStarted" /\ attempt = 2)
NoPending == ~(phase = "halted" /\ late /\ answer = "Unknown")
NoDeduplicated == ~(phase = "done" /\ fate = "applied" /\ attempt = 2 /\ native)
NoOperator == ~(phase = "done" /\ resolution /\ answer = "Unknown")
==============================================================================
