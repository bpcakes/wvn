------------------------------- MODULE JobWire -------------------------------
EXTENDS Naturals
CONSTANT Mode
\* The origin comparison is checked independently by JobOrigin. Here all
\* fields refer to the same origin. Packs are verified physical identities.
Kinds == {"check","buildRelease","regenerate","deployStep","publish","qualify"}
Jobs == Kinds \ {"publish","qualify"}
Carriers == {"buildRelease","regenerate","publish","qualify"}
Members == {"blob","manifest","chunk","dictionary"}
Binding == <<72,5,63,<<1,72,16,63>>>>
VARIABLES kind, internal, cut, passed, phase, effect, outcome, retained, pins,
          uncertain, transitioned, applied, pending, decided
fixed == <<kind,internal,cut,passed>>
record == <<effect,outcome,retained,pins>>
v == <<fixed,phase,record,uncertain,transitioned,applied,pending,decided>>
Init ==
  /\ kind \in Kinds /\ cut \in SUBSET Members
  /\ internal \in BOOLEAN /\ (internal => kind \in Carriers)
  /\ passed \in BOOLEAN /\ (~passed => kind \in Jobs)
  /\ phase = "new" /\ effect = <<>> /\ outcome = "none"
  /\ retained = FALSE /\ pins = {} /\ uncertain = FALSE
  /\ transitioned = FALSE /\ applied = FALSE /\ pending = FALSE /\ decided = 0
\* DispatchJobRecord.deploy_effect is present exactly for DeployStep.
Dispatch ==
  /\ phase = "new" /\ phase' = "issued"
  /\ effect' = CASE kind # "deployStep" -> IF Mode = "Spurious" /\ kind \in Jobs THEN Binding ELSE <<>>
                 [] Mode = "Absent" -> <<>>
                 [] Mode = "WrongDeployment" -> [Binding EXCEPT ![1] = 71]
                 [] Mode = "WrongEnvironment" -> [Binding EXCEPT ![2] = 6]
                 [] Mode = "WrongRelease" -> [Binding EXCEPT ![3] = 64]
                 [] Mode = "WrongOperation" -> [Binding EXCEPT ![4][3] = 17]
                 [] OTHER -> Binding
  /\ pending' = (kind = "deployStep" /\ Mode # "NoPending")
  /\ UNCHANGED <<fixed,outcome,retained,pins,uncertain,transitioned,applied,decided>>
Execute ==
  /\ phase = "issued" /\ phase' = "finished"
  /\ applied' \in (IF kind = "deployStep" THEN BOOLEAN ELSE {FALSE})
  /\ UNCHANGED <<fixed,record,uncertain,transitioned,pending,decided>>
Requires == internal /\ passed
Record ==
  /\ phase = "finished" /\ phase' = "durable"
  /\ outcome' = IF kind \notin Jobs \/ Mode = "NoTerminal" THEN "none"
                ELSE IF passed THEN "passed" ELSE "failed"
  /\ retained' = (Requires /\ kind \in Jobs /\ Mode # "LostReceipt")
  /\ pins' = CASE ~Requires -> {}
               [] Mode = "ReuseCut" -> Members \ cut
               [] Mode = "NoDictionary" -> Members \ {"dictionary"}
               [] Mode = "SkipQualify" /\ kind = "qualify" -> {}
               [] Mode = "SkipRelease" /\ kind = "publish" -> {}
               [] Mode = "SkipSettlement" /\ kind \in Jobs -> {}
               [] OTHER -> Members
  /\ pending' = (pending /\ Mode # "SettlementClears")
  /\ UNCHANGED <<fixed,effect,uncertain,transitioned,applied,decided>>
\* Project an authenticated Applied decision at ordinal 8 after
\* DispatchJob at 5. TargetEffects checks the decision's sources.
Transition ==
  /\ (applied \/ Mode = "NoObservation") /\ pending
  /\ decided' = IF Mode = "SameOrdinal" THEN 5 ELSE 8
  /\ pending' = FALSE
  /\ phase = "durable" /\ kind = "deployStep" /\ phase' = "advanced"
  /\ transitioned' = TRUE
  /\ UNCHANGED <<fixed,record,uncertain,applied>>
Crash ==
  /\ phase \in {"finished","durable","advanced"} /\ phase' = "recovered"
  /\ uncertain' = (kind \in Jobs /\ outcome = "none")
  /\ UNCHANGED <<fixed,record,transitioned,applied,pending,decided>>
Work == Dispatch \/ Execute \/ Record \/ Transition \/ Crash
Next == Work \/ (phase = "recovered" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ kind \in Kinds /\ cut \subseteq Members /\ pins \subseteq Members
  /\ phase \in {"new","issued","finished","durable","advanced","recovered"}
  /\ {internal,passed,retained,uncertain,transitioned,applied,pending} \subseteq BOOLEAN /\ decided \in {0,5,8}
  /\ outcome \in {"none","passed","failed"}
ExactBinding == phase # "new" => effect = (IF kind = "deployStep" THEN Binding ELSE <<>>)
Terminal == phase = "durable" /\ kind \in Jobs => outcome = (IF passed THEN "passed" ELSE "failed")
Retention == phase = "durable" /\ kind \in Jobs /\ Requires => retained
SelfContained == phase = "durable" /\ Requires => pins = Members
Pending == pending = (kind = "deployStep" /\ phase # "new" /\ ~transitioned)
Observed == transitioned => applied /\ decided > 5
Terminates == <>(phase = "recovered")
NoRetained == ~(phase = "recovered" /\ kind = "regenerate" /\ retained /\ cut = Members /\ pins = Members)
NoRelease == ~(phase = "recovered" /\ kind = "publish" /\ pins = Members /\ cut = Members)
NoQualification == ~(phase = "recovered" /\ kind = "qualify" /\ pins = Members /\ cut = Members)
NoUnsettled == ~(phase = "recovered" /\ kind = "deployStep" /\ uncertain /\ applied)
\* Reachability probes. No automatic retry is authorized by this model.
\* Both external outcomes can produce identical durable job/transition state.
WaitingForDecision == phase = "recovered" /\ kind = "deployStep" /\ outcome = "failed" /\ ~transitioned /\ ~uncertain
NoPendingApplied == ~(WaitingForDecision /\ pending /\ applied)
NoPendingAbsent == ~(WaitingForDecision /\ pending /\ ~applied)
NoAdvanced == ~(phase = "recovered" /\ kind = "deployStep" /\ applied /\ transitioned)
==============================================================================
