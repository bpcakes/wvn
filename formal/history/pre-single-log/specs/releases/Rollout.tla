--------------------------- MODULE Rollout ---------------------------
EXTENDS Naturals
CONSTANT Mode
VARIABLES phase, mode, logged, protected, post, verified, webhook, waited,
          durable, history, percent, halted, restarted
v == <<phase,mode,logged,protected,post,verified,webhook,waited,durable,history,percent,halted,restarted>>
Phases == {"planned","approved","applying","external","verifying","rolling","active","failed","rolledBack","halted","blocked"}
Init ==
  /\ phase = "planned" /\ mode \in {"previous","forward"} /\ logged = "planned"
  /\ protected = FALSE /\ post \in BOOLEAN /\ verified = FALSE /\ webhook \in BOOLEAN
  /\ waited = FALSE /\ durable = FALSE /\ history = FALSE /\ percent = 0 /\ halted = FALSE
  /\ restarted = FALSE
Move(to) ==
  /\ phase' = to /\ logged' = IF Mode = "SkipJournal" THEN logged ELSE to
Approve ==
  /\ phase = "planned" /\ Move("approved")
  /\ UNCHANGED <<mode,protected,post,verified,webhook,waited,durable,history,percent,halted,restarted>>
Apply ==
  /\ phase = "approved" /\ Move("applying") /\ protected' = (Mode # "LeaseFirst")
  /\ UNCHANGED <<mode,post,verified,webhook,waited,durable,history,percent,halted,restarted>>
Record ==
  /\ phase = "applying" /\ ~durable /\ durable' = TRUE /\ history' = TRUE
  /\ UNCHANGED <<phase,mode,logged,protected,post,verified,webhook,waited,percent,halted,restarted>>
Receipt ==
  /\ phase = "applying" /\ \E t \in {"external","verifying","failed"} : Move(t)
  /\ waited' = (phase' = "external")
  /\ UNCHANGED <<mode,protected,post,verified,webhook,durable,history,percent,halted,restarted>>
Confirm ==
  /\ phase = "external"
  /\ Move(IF webhook \/ Mode = "Untrusted" THEN "verifying" ELSE "blocked")
  /\ UNCHANGED <<mode,protected,post,verified,webhook,waited,durable,history,percent,halted,restarted>>
Smoke ==
  /\ phase = "verifying" /\ verified' = post
  /\ IF post \/ Mode = "SkipSmoke"
       THEN /\ percent' \in {1,100} /\ Move(IF percent' = 100 THEN "active" ELSE "rolling")
       ELSE /\ percent' = 0 /\ Move("failed")
  /\ UNCHANGED <<mode,protected,post,webhook,waited,durable,history,halted,restarted>>
Roll ==
  /\ phase = "rolling" /\ halted' \in BOOLEAN
  /\ percent' = IF halted' \/ Mode = "PhaseJump" THEN percent ELSE 100
  /\ Move(IF halted' THEN "halted" ELSE "active")
  /\ UNCHANGED <<mode,protected,post,verified,webhook,waited,durable,history,restarted>>
Restart ==
  /\ phase \in {"applying","failed","external","verifying","rolling"} /\ ~restarted
  /\ restarted' = TRUE /\ phase' = logged /\ history' = (durable /\ Mode # "LoseState")
  /\ UNCHANGED <<mode,logged,protected,post,verified,webhook,waited,durable,percent,halted>>
Rollback ==
  /\ phase = "failed"
  /\ Move(IF (mode = "previous" \/ Mode = "WrongMode") /\ (~history \/ Mode = "IgnoreState")
          THEN "rolledBack" ELSE "blocked")
  /\ UNCHANGED <<mode,protected,post,verified,webhook,waited,durable,history,percent,halted,restarted>>
Done == phase \in {"active","blocked","rolledBack","halted"}
Work == Approve \/ Apply \/ Record \/ Receipt \/ Confirm \/ Smoke \/ Roll \/ Rollback \/ Restart
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ {phase,logged} \subseteq Phases /\ mode \in {"previous","forward"}
  /\ {protected,post,verified,webhook,waited,durable,history,halted,restarted} \subseteq BOOLEAN
  /\ percent \in {0,1,100}
Durable == phase = logged
Monotone == history = durable
Protected == phase = "applying" => protected
Authenticated == phase = "verifying" /\ waited => webhook
Verified == phase \in {"rolling","active","halted"} => verified
Full == phase = "active" => percent = 100
Compatible == phase = "rolledBack" => ~durable
Recoverable == phase = "rolledBack" => mode = "previous"
Resolves == <>Done
NoHalt == ~(phase = "halted" /\ percent = 1)
NoAsync == ~(phase = "active" /\ waited /\ webhook)
NoDirect == ~(phase = "active" /\ ~waited)
NoRollback == phase # "rolledBack"
NoRefused == ~(phase = "blocked" /\ durable /\ mode = "previous" /\ ~waited)
NoFailure == ~(phase = "failed" /\ ~post)
NoRecovered == ~(phase = "active" /\ restarted /\ history)
==============================================================================
