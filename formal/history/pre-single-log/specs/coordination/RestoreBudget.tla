---------------------------- MODULE RestoreBudget ----------------------------
EXTENDS Integers
CONSTANT Mode
\* The scaled reserve strictly exceeds the open cap plus retry margin.
\* A control frame may start two distinct revocations. Repository work
\* here is explicitly conditional on a bound on missing sync frames.
Limit == 12
Reserve == 5
Cap == 2
Margin == 2
Normal == Limit-2-Reserve
VARIABLES head, pending, phase, control, lost, remaining
v == <<head,pending,phase,control,lost,remaining>>
Init ==
  /\ head = 0 /\ pending = 0 /\ phase = "online"
  /\ control \in BOOLEAN /\ remaining = 0 /\ lost = 0
Permit(n,k) ==
  IF control THEN
     /\ head < Normal
     /\ (Mode = "CursorOnly" \/
         ((IF Mode = "Stale" THEN pending ELSE k) <= Cap /\ n+2+k+Margin < Limit))
  ELSE n+(IF Mode = "Current" THEN k ELSE Cap)+1+
       (IF Mode = "ForgetMargin" THEN 0 ELSE Margin)
       < (IF Mode = "Inclusive" THEN Limit+1 ELSE Limit)
Append ==
  /\ phase = "online" /\ head' = head+1
  /\ pending' \in (IF control THEN (pending..(pending+2)) \cup
                      (IF pending > 0 THEN {pending-1} ELSE {}) ELSE 0..Cap)
  /\ Permit(head',pending')
  /\ UNCHANGED <<phase,control,lost,remaining>>
Crash ==
  /\ phase = "online" /\ phase' = "restore"
  /\ remaining' \in (IF control THEN {pending} ELSE 0..Cap)
  /\ UNCHANGED <<head,pending,control,lost>>
Cost == IF control THEN 2 ELSE 1
Ready == head+Cost+remaining < Limit
Interrupt ==
  /\ phase = "restore" /\ Ready /\ lost < Margin
  /\ head' = head+1 /\ lost' = lost+1
  /\ UNCHANGED <<phase,pending,control,remaining>>
Pay ==
  /\ phase = "restore" /\ ~control /\ Ready /\ remaining > 0
  /\ head' = head+1 /\ remaining' = IF Mode = "DoublePay" THEN remaining ELSE remaining-1
  /\ UNCHANGED <<phase,pending,control,lost>>
Begin ==
  /\ phase = "restore"
  /\ IF Ready THEN phase' = "begun" /\ head' = head+Cost-1
              ELSE phase' = "refused" /\ head' = head
  /\ UNCHANGED <<pending,control,lost,remaining>>
Finalize ==
  /\ phase = "begun" /\ head' = head+remaining+1 /\ phase' = "done" /\ remaining' = 0
  /\ UNCHANGED <<pending,control,lost>>
Work == Append \/ Crash \/ Interrupt \/ Pay \/ Begin \/ Finalize
Terminal == phase \in {"done","refused"}
Next == Work \/ (Terminal /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ head \in 0..(Limit+4) /\ pending \in 0..10 /\ control \in BOOLEAN
  /\ phase \in {"online","restore","begun","done","refused"}
  /\ lost \in 0..Margin /\ remaining \in 0..10
Fits == head < Limit
OpenCap == pending <= Cap
Protected == phase # "refused"
Terminates == <>Terminal
NoLast == ~(control /\ phase = "done" /\ head = Limit-1 /\ lost = Margin)
NoBoundary == ~(control /\ phase = "online" /\ head = Normal /\ pending = Cap)
NoRepoLast == ~(~control /\ phase = "done" /\ head = Limit-1 /\ lost = Margin)
NoRetry == ~(~control /\ phase = "restore" /\ head = Limit-2 /\ lost = Margin /\ remaining = 0)
==============================================================================
