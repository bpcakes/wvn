---------------------------- MODULE InheritedReplay ----------------------------
EXTENDS Naturals, FiniteSets
CONSTANT Mode
\* Project one Repository. Eight finalized denials may predate creation.
\* After creation at most two operations are open. Some are already
\* synchronized. Count missing operations even when two fit in a frame.
Limit == 10
Cap == 2
Margin == 1
MaxRepo == Limit-2-Cap-Margin
VARIABLES phase, older, pending, head, start, opens, prior, paid, frames, lost, restarted
v == <<phase,older,pending,head,start,opens,prior,paid,frames,lost,restarted>>
Init ==
  /\ phase = "prior" /\ older = 0 /\ pending = FALSE /\ head = 0 /\ start = 0
  /\ opens = {} /\ prior = {} /\ paid = {} /\ frames = 0 /\ lost = 0 /\ restarted = FALSE
BeginRevoke ==
  /\ phase = "prior" /\ ~pending /\ older < 8 /\ pending' = TRUE
  /\ UNCHANGED <<phase,older,head,start,opens,prior,paid,frames,lost,restarted>>
FinalizeRevoke ==
  /\ phase = "prior" /\ pending /\ pending' = FALSE /\ older' = older+1
  /\ UNCHANGED <<phase,head,start,opens,prior,paid,frames,lost,restarted>>
CreateRepository ==
  /\ phase = "prior" /\ ~pending /\ phase' = "online"
  /\ UNCHANGED <<older,pending,head,start,opens,prior,paid,frames,lost,restarted>>
Append ==
  /\ phase = "online" /\ head+1+Cap+1+Margin < Limit /\ head' = head+1
  /\ UNCHANGED <<phase,older,pending,start,opens,prior,paid,frames,lost,restarted>>
BeginRestoreBarrier ==
  /\ phase = "online" /\ phase' = "scan" /\ start' = head
  /\ opens' \in SUBSET (1..Cap) /\ prior' \in SUBSET opens' /\ Cardinality(prior') <= head
  /\ UNCHANGED <<older,pending,head,paid,frames,lost,restarted>>
Inherited == (Cap+1)..(Cap+older)
Demand == IF Mode = "Backfill" \/
             (Mode = "ChargeAll" /\ older = 8 /\ start = MaxRepo /\ opens = {}) THEN opens \cup Inherited ELSE opens
Local == IF Mode = "Forget" /\ restarted THEN prior ELSE prior \cup paid
Missing == Demand \ Local
Room == head+Cardinality(Missing)+1 < Limit
Interrupt ==
  /\ phase = "scan" /\ ~restarted /\ Room
  /\ restarted' = TRUE /\ lost' \in (IF Missing = {} THEN 0..Margin ELSE {0})
  /\ head' = head + lost'
  /\ UNCHANGED <<phase,older,pending,start,opens,prior,paid,frames>>
SyncControl ==
  /\ phase = "scan" /\ Room /\ Missing # {}
  /\ \E batch \in SUBSET (IF Mode = "Repay" THEN Demand ELSE Missing):
       /\ Cardinality(batch) \in 1..2 /\ paid' = paid \cup batch
  /\ head' = head+1 /\ frames' = frames+1
  /\ UNCHANGED <<phase,older,pending,start,opens,prior,lost,restarted>>
RepoBarrier ==
  /\ phase = "scan" /\ (Missing = {} \/ Mode = "Early") /\ Room
  /\ head' = head+1 /\ phase' = "done"
  /\ UNCHANGED <<older,pending,start,opens,prior,paid,frames,lost,restarted>>
Refuse ==
  /\ phase = "scan" /\ ~Room /\ phase' = "offline"
  /\ UNCHANGED <<older,pending,head,start,opens,prior,paid,frames,lost,restarted>>
Work == BeginRevoke \/ FinalizeRevoke \/ CreateRepository \/ Append \/
        BeginRestoreBarrier \/ Interrupt \/ SyncControl \/ RepoBarrier \/ Refuse
Done == phase \in {"offline","done"}
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"prior","online","scan","done","offline"} /\ pending \in BOOLEAN
  /\ older \in 0..8 /\ head \in 0..Limit /\ start \in 0..MaxRepo /\ lost \in 0..Margin
  /\ opens \subseteq 1..Cap /\ prior \subseteq opens /\ paid \subseteq opens \cup Inherited
  /\ frames \in 0..Limit /\ restarted \in BOOLEAN
Fits == head < Limit
Covered == phase = "done" => opens \subseteq prior \cup paid
Protected == phase # "offline"
NoBackfill == paid \cap Inherited = {}
Preserved == paid \subseteq Local
Charged == frames <= Cardinality(paid \ prior)
Budget == phase = "scan" => head+Cardinality(Missing)+1+(Margin-lost) < Limit
Terminates == <>Done
NoInheritedCut == ~(phase = "done" /\ older = 8 /\ opens = {} /\ start = MaxRepo /\ paid = {})
NoCredited == ~(phase = "done" /\ older = 8 /\ opens = 1..Cap /\ start = MaxRepo
                /\ frames = 2 /\ lost = Margin /\ head = Limit-1)
NoPrior == ~(phase = "done" /\ prior = {1} /\ paid = {2} /\ frames = 1)
NoBatched == ~(phase = "done" /\ frames = 1 /\ paid = {1,2})
NoRescan == ~(phase = "scan" /\ restarted /\ paid = {1} /\ Missing = {2})
==============================================================================
