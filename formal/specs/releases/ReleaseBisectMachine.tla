---------------- MODULE ReleaseBisectMachine ----------------
EXTENDS Naturals
CONSTANT Mode
\* PS-PROJ-07. Pending release needs an explicit verdict in the log.
\* Batch tips are at 0, 2 and 4. Endpoints at 0 and 4 are determinate.
\* An unknown midpoint ends the session without an automatic revert.
\* Irreversible effects are append-only and survive view rebuild.
VARIABLES high, issued, status, promotion, effect, ever, lo, hi, stage, policy, restart, passIds, failIds
v == <<high,issued,status,promotion,effect,ever,lo,hi,stage,policy,restart,passIds,failIds>>
Init == high=0 /\ issued=0 /\ status=0 /\ promotion=0 /\ effect=FALSE /\ ever=FALSE
        /\ lo=0 /\ hi=4 /\ stage=0 /\ policy \in BOOLEAN /\ restart=FALSE /\ passIds=FALSE /\ failIds=FALSE
Resolved == stage=2 \/ stage=3
NeedProbe == status=3 /\ stage<2
Mid == (lo+hi) \div 2
Done == issued=2 /\ ((status=2 /\ effect) \/ stage>=4)
Issue ==
  /\ issued<2
  /\ high' = (IF Mode="Reuse" THEN 1 ELSE high+1)
  /\ issued' = issued+1
  /\ UNCHANGED <<status,promotion,effect,ever,lo,hi,stage,policy,restart,passIds,failIds>>
Publish ==
  /\ status=0 /\ high>=1
  /\ status' = (IF Mode="Implicit" THEN 2 ELSE 1)
  /\ UNCHANGED <<high,issued,promotion,effect,ever,lo,hi,stage,policy,restart,passIds,failIds>>
Verify ==
  /\ status=1 /\ (passIds \/ Mode="WrongReceipts")
  /\ status' = 2
  /\ promotion' = 2
  /\ UNCHANGED <<high,issued,effect,ever,lo,hi,stage,policy,restart,passIds,failIds>>
FailChecks ==
  /\ status=1 /\ (failIds \/ Mode="WrongFailures")
  /\ status' = 3
  /\ promotion' = 3
  /\ UNCHANGED <<high,issued,effect,ever,lo,hi,stage,policy,restart,passIds,failIds>>
RecordEffect ==
  /\ status=2 /\ ~effect
  /\ effect' = TRUE
  /\ ever' = TRUE
  /\ UNCHANGED <<high,issued,status,promotion,lo,hi,stage,policy,restart,passIds,failIds>>
PassMid ==
  /\ NeedProbe
  /\ lo' = Mid
  /\ stage' = stage+1
  /\ UNCHANGED <<high,issued,status,promotion,effect,ever,hi,policy,restart,passIds,failIds>>
FailMid ==
  /\ NeedProbe
  /\ hi' = Mid
  /\ stage' = stage+1
  /\ UNCHANGED <<high,issued,status,promotion,effect,ever,lo,policy,restart,passIds,failIds>>
Unknown ==
  /\ NeedProbe
  /\ stage' = 3
  /\ UNCHANGED <<high,issued,status,promotion,effect,ever,lo,hi,policy,restart,passIds,failIds>>
Decide ==
  /\ Resolved
  /\ stage' = (IF (stage=2 \/ Mode="Guess") /\ (~policy \/ Mode="PolicyChange") THEN 4 ELSE 5)
  /\ UNCHANGED <<high,issued,status,promotion,effect,ever,lo,hi,policy,restart,passIds,failIds>>
Rebuild ==
  /\ ~Done /\ ~restart
  /\ restart' = TRUE
  /\ effect' = (IF Mode="ForgetEffect" THEN FALSE ELSE effect)
  /\ UNCHANGED <<high,issued,status,promotion,ever,lo,hi,stage,policy,passIds,failIds>>
Receipts ==
  /\ status=1 /\ ~passIds
  /\ passIds' = TRUE
  /\ UNCHANGED <<high,issued,status,promotion,effect,ever,lo,hi,stage,policy,restart,failIds>>
Failures ==
  /\ status=1 /\ ~failIds
  /\ failIds' = TRUE
  /\ UNCHANGED <<high,issued,status,promotion,effect,ever,lo,hi,stage,policy,restart,passIds>>
Work == Issue \/ Publish \/ Verify \/ FailChecks \/ RecordEffect \/ PassMid \/ FailMid \/ Unknown \/ Decide \/ Rebuild \/ Receipts \/ Failures
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK == high \in 0..2 /\ issued \in 0..2 /\ status \in 0..3 /\ promotion \in {0,2,3}
          /\ lo \in 0..3 /\ hi \in 1..4 /\ stage \in 0..5
          /\ {effect,ever,policy,restart,passIds,failIds} \subseteq BOOLEAN
Aligned == status=2 => passIds
Relevant == status=3 => failIds
NoResolved == ~(Done /\ status=2 /\ failIds /\ passIds)
InOrder == high=issued
Explicit == status>=2 => promotion=status
Permanent == effect=ever
Adjacent == stage=4 => hi=lo+1
UnchangedPolicy == stage=4 => ~policy
Bracket == lo<hi
Finish == <>Done
NoVerified == ~(Done /\ effect /\ restart)
NoFirst == ~(Done /\ stage=4 /\ hi=1)
NoLast == ~(Done /\ stage=4 /\ hi=4)
NoAmbiguous == ~(Done /\ stage=5 /\ hi=lo+2 /\ ~policy)
NoChanged == ~(Done /\ stage=5 /\ hi=lo+1 /\ policy)
===========================================================================
