--------------------------- MODULE ControlAdmission ---------------------------
EXTENDS Integers, Sequences, FiniteSets
CONSTANT Mode
\* A small bound preserves the strict normal limit and a recovery reserve.
Limit == 11
Reserved == 5
Cap == 2
Margin == 1
NormalMax == Limit - 2 - Reserved
Entries == {"Create","BeginRevoke","BeginRestore","FinalizeRestore","FinalizeRevoke","Other"}
Samples == {<<i>> : i \in Entries} \cup {<<i,j>> : i,j \in Entries}
VARIABLES batch, head, guard, stage, clock, wrote, attempts, collided,
          recovery, outstanding, counted
v == <<batch,head,guard,stage,clock,wrote,attempts,collided,recovery,outstanding,counted>>
Has(k) == \E i \in 1..Len(batch) : batch[i] = k
Starts == Cardinality({i \in 1..Len(batch) : batch[i] = "BeginRevoke"})
Finishes == Cardinality({i \in 1..Len(batch) : batch[i] = "FinalizeRevoke"})
After == counted + Starts - Finishes
Current == IF Has("BeginRestore") THEN 0..Reserved ELSE 0..Cap
Init ==
  /\ batch \in Samples /\ head \in 2..(Limit-1) /\ guard = head /\ stage = "check"
  /\ clock \in {Limit-2,Limit-1} /\ wrote = FALSE /\ attempts = 0 /\ collided = FALSE
  /\ recovery \in BOOLEAN
  /\ (Has("BeginRestore") \/ Has("FinalizeRestore") => recovery)
  /\ (recovery => ~Has("Other") /\ ~Has("BeginRevoke") /\ ~Has("Create"))
  /\ outstanding \in Current
  /\ counted = outstanding
TimeFits == ~Has("FinalizeRestore") \/ clock+1 < Limit
Admit ==
  /\ (guard < Limit-1 \/ Mode = "Inclusive")
  /\ (recovery \/ guard < NormalMax \/ Mode = "SpendReserve")
  /\ (Mode = "NoMatch" \/ Finishes <= counted)
  /\ (recovery \/ Mode = "DropCap" \/ (IF Mode = "PerFrame" /\ Starts > 0
                                         THEN counted+1-Finishes ELSE After) <= Cap)
  /\ (recovery \/ guard+1+2+After+Margin < Limit)
  /\ (~Has("FinalizeRestore") \/ Mode = "OpenAtSeal" \/ counted = Finishes)
  /\ (~Has("FinalizeRestore") \/ Len(batch) = 1 \/ Has("FinalizeRevoke") \/ Mode = "MultipleSeals")
  /\ (TimeFits \/ Mode = "LateClock")
  /\ (~Has("BeginRestore") \/ Mode = "NoRoom" \/
      guard + 2 + (IF Mode = "IgnoreCount" THEN 0 ELSE counted) < Limit)
  /\ (Len(batch) = 1 \/ ~Has("BeginRestore") \/ Mode = "MixedBegin")
  /\ (~Has("FinalizeRestore") \/ ~Has("FinalizeRevoke") \/ Mode = "SameOrdinal")
  /\ (Len(batch) = 1 \/ ~Has("Create") \/ Mode = "MixedCreate")
Check ==
  /\ stage = "check" /\ stage' = IF Admit THEN "send" ELSE "refused"
  /\ UNCHANGED <<batch,head,guard,clock,wrote,attempts,collided,recovery,outstanding,counted>>
Race ==
  /\ stage = "send" /\ ~collided /\ head < Limit - 1
  /\ head' = head+1 /\ collided' = TRUE
  /\ outstanding' \in Current
  /\ UNCHANGED <<batch,stage,guard,clock,wrote,attempts,recovery,counted>>
Send ==
  /\ stage = "send" /\ attempts' = attempts + 1
  /\ wrote' = (head = guard)
  /\ head' = IF wrote' THEN head+1 ELSE head
  /\ guard' = IF wrote' THEN guard ELSE head
  /\ counted' = IF Mode = "StaleCount" THEN counted ELSE outstanding
  /\ stage' = IF wrote' THEN "committed"
              ELSE IF Mode = "Blind" /\ head = Limit-1 THEN "send" ELSE "check"
  /\ UNCHANGED <<batch,clock,collided,recovery,outstanding>>
Work == Check \/ Race \/ Send
Done == stage \in {"committed","refused"}
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ stage \in {"check","send","committed","refused"}
  /\ batch \in Samples /\ {head,guard} \subseteq 2..Limit /\ clock \in (Limit-2)..(Limit-1)
  /\ {wrote,collided,recovery} \subseteq BOOLEAN /\ attempts \in 0..2
  /\ {counted,outstanding} \subseteq 0..Reserved
Writable == stage = "send" => guard+1 < Limit
Normal == stage = "send" /\ ~recovery => guard < NormalMax
Matches == stage = "send" => Finishes <= counted
Post == stage = "send" /\ ~recovery => After <= Cap /\ guard+1+2+After+Margin < Limit
Reserve == stage = "send" /\ Has("BeginRestore") => guard+2+counted < Limit
Recount == stage = "check" => guard = head /\ counted = outstanding
Clock == stage = "send" => TimeFits
PriorRevoke == stage = "send" /\ Has("FinalizeRestore") => ~Has("FinalizeRevoke")
Resolved == stage = "send" /\ Has("FinalizeRestore") => counted = Finishes
OneSeal == stage = "send" /\ Has("FinalizeRestore") /\ ~Has("FinalizeRevoke") => Len(batch) = 1
Creation == stage = "send" /\ Has("Create") => Len(batch) = 1
BeginOnly == stage = "send" /\ Has("BeginRestore") => Len(batch) = 1
Projected == wrote => head = guard+1 /\ head < Limit
Completes == <>Done
NoTwoClosed == ~(wrote /\ recovery /\ Finishes = 2 /\ counted = 2)
NoUnpaid == ~(stage = "refused" /\ batch = <<"FinalizeRestore">> /\ counted = 1 /\ TimeFits)
NoMixed == ~(wrote /\ ~recovery /\ counted = Cap /\ Starts = 1 /\ Finishes = 1)
NoCapRefusal == ~(stage = "refused" /\ guard = NormalMax-1 /\ counted = 1 /\ Starts = 2)
NoLast == ~(wrote /\ guard = NormalMax-1 /\ Has("Create"))
NoRoomLeft == ~(stage = "refused" /\ attempts = 1 /\ head = Limit-1)
NoBatch == ~(wrote /\ Len(batch) = 2 /\ collided)
NoBegin == ~(wrote /\ Has("BeginRestore") /\ guard = NormalMax /\ counted = Reserved-1)
NoClock == ~(stage = "refused" /\ Has("FinalizeRestore") /\ ~TimeFits /\ attempts = 0)
NoFinal == ~(wrote /\ batch = <<"FinalizeRestore">> /\ guard = Limit-2)
NoBoundary == ~(stage = "refused" /\ guard = NormalMax /\ counted = Reserved /\ attempts = 0)
NoRecheck == ~(stage = "refused" /\ guard = NormalMax /\ counted = Reserved /\ attempts = 1)
NoRecovery == ~(wrote /\ guard > NormalMax /\ Has("BeginRestore") /\ counted = 1)
==============================================================================
