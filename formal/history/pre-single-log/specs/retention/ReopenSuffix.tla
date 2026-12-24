--------------------------- MODULE ReopenSuffix ---------------------------
EXTENDS Naturals, Sequences, FiniteSets
CONSTANT Mode
\* All three identities agree on the installation ending at C_f=6.
\* Repository b was created at ordinal 7. The same subject is later
\* revoked at 8 and 9 with distinct operation identities. These are
\* decoded durable facts. A restart loses only the volatile scan.
Repos == {"a","b"}
Ops == {8,9}
VARIABLES scanned, selected, log, cursor, finalized, crash, served
v == <<scanned,selected,log,cursor,finalized,crash,served>>
Seen(r,n) == {log[r][i] : i \in 1..n}
Written(r) == Seen(r,Len(log[r]))
Applied(r) == Seen(r,cursor[r])
Init ==
  /\ scanned = FALSE /\ selected = {} /\ finalized = {} /\ crash = FALSE /\ served = FALSE
  /\ log = [r \in Repos |-> IF r = "a" THEN <<8>> ELSE <<>>]
  /\ cursor = [r \in Repos |-> 0]
Scan ==
  /\ ~served /\ ~scanned /\ scanned' = TRUE /\ selected' = IF Mode = "StopAtBarrier" THEN {} ELSE Ops
  /\ UNCHANGED <<log,cursor,finalized,crash,served>>
Sync(r,op) ==
  /\ ~served /\ scanned /\ op \in selected \ finalized /\ op \notin Written(r)
  /\ log' = [log EXCEPT ![r] = Append(@,op)]
  /\ UNCHANGED <<scanned,selected,cursor,finalized,crash,served>>
Apply(r) ==
  /\ ~served /\ scanned /\ cursor[r] < Len(log[r]) /\ cursor' = [cursor EXCEPT ![r] = @+1]
  /\ UNCHANGED <<scanned,selected,log,finalized,crash,served>>
Finalize(op) ==
  /\ ~served /\ scanned /\ op \in selected \ finalized
  /\ \A r \in (IF Mode = "OldMap" THEN {"a"} ELSE Repos) :
       CASE Mode = "SubjectOnly" -> Applied(r) # {}
         [] Mode = "AckAfterPut" -> op \in Written(r)
         [] OTHER -> op \in Applied(r)
  /\ finalized' = finalized \cup {op}
  /\ UNCHANGED <<scanned,selected,log,cursor,crash,served>>
Restart ==
  /\ ~served /\ scanned /\ ~crash /\ crash' = TRUE /\ scanned' = FALSE /\ selected' = {}
  /\ UNCHANGED <<log,cursor,finalized,served>>
Serve ==
  /\ ~served /\ scanned /\ (selected \subseteq finalized \/ Mode = "ForgetFinal")
  /\ served' = TRUE /\ UNCHANGED <<scanned,selected,log,cursor,finalized,crash>>
Work == Scan \/ Restart \/ Serve \/ (\E r \in Repos : Apply(r)) \/
         (\E op \in Ops : Finalize(op) \/ (\E r \in Repos : Sync(r,op)))
Next == Work \/ (served /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ {scanned,crash,served} \subseteq BOOLEAN /\ selected \subseteq Ops /\ finalized \subseteq Ops
  /\ log \in [Repos -> Seq(Ops)] /\ cursor \in [Repos -> 0..2]
CurrentControl == scanned => selected = Ops
AtAck == \A r \in Repos : finalized \subseteq Written(r)
Projected == \A r \in Repos : finalized \subseteq Applied(r)
Prefix == \A r \in Repos : cursor[r] <= Len(log[r])
Unique == \A r \in Repos : Cardinality(Written(r)) = Len(log[r])
ResumeSafe == served => finalized = Ops /\ (\A r \in Repos : Applied(r) = Ops)
Ready == <>served
NoRecovered == ~(served /\ crash)
NoInterleaved == ~(served /\ log["a"] = <<8,9>> /\ log["b"] = <<9,8>>)
NoReplay == ~(crash /\ ~scanned /\ cursor["a"] = 1 /\ Len(log["a"]) = 2)
NoExtraRepository == ~(served /\ cursor["b"] = 2)
NoOneSettled == ~(crash /\ ~scanned /\ finalized = {9})
==============================================================================
