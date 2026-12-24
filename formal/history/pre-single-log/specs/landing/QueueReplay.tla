---------------------------- MODULE QueueReplay ----------------------------
EXTENDS Naturals, Sequences
CONSTANT Mode
\* Fixed repo, branch, Change and current base. Start after a valid
\* first admission. Each pair is a distinct signed attempt's projected
\* admission and head. See QueueRestore for the allocator.
\* events counts only failure delivery. Withdrawal already blocks the
\* stack. With no intervening allocations each stack consumes three
\* QueueAdmissionIds in parent-before-child order.
VARIABLES phase, admission, head, high, children, reports, forwarded, status, events, stack, again, leftQueue
v == <<phase,admission,head,high,children,reports,forwarded,status,events,stack,again,leftQueue>>
Init ==
  /\ phase = "issued" /\ admission = 1 /\ head = 3 /\ high = 3 /\ children = <<2,3>>
  /\ reports = <<<<1,3>>>> /\ forwarded = 1 /\ status = "Queued"
  /\ events = 0 /\ stack = "Queued" /\ again = FALSE /\ leftQueue = FALSE
Leave ==
  /\ phase = "issued" /\ phase' = "gone" /\ status' \in {"Landed","Approved"} /\ leftQueue' = TRUE
  /\ stack' = IF status' = "Approved" /\ Mode # "LeaveChild" THEN "BlockedOnParentStack" ELSE stack
  /\ UNCHANGED <<admission,head,high,children,reports,forwarded,events,again>>
Reenter ==
  /\ phase = "gone" /\ status = "Approved" /\ phase' = "new" /\ status' = "Queued"
  /\ high' = high+3 /\ admission' = IF Mode = "Reuse" THEN 1 ELSE high+1
  /\ children' = IF Mode = "ReuseChild" THEN <<children[1],high+3>> ELSE <<high+2,high+3>>
  /\ head' \in {3,4} /\ again' = TRUE
  /\ stack' = "Queued"
  /\ UNCHANGED <<reports,forwarded,events,leftQueue>>
Complete ==
  /\ phase \in {"issued","gone","new"} /\ phase' = "received"
  /\ forwarded' \in {1,admission}
  /\ reports' \in {<<<<1,3>>,<<1,3>>>>,<<<<1,3>>,<<admission,head>>>>,
                    <<<<admission,head>>,<<admission,head>>>>,<<<<admission,head>>>>,
                    <<<<admission,3>>,<<admission,3>>>>}
  /\ UNCHANGED <<admission,head,high,children,status,events,stack,again,leftQueue>>
Live == forwarded = admission /\ Len(reports) = 2 /\
          \A i \in 1..Len(reports) : reports[i] = <<admission,head>>
Eligible ==
  /\ (status = "Queued" \/ Mode = "AfterExit")
  /\ (forwarded = admission \/ Mode = "WrongEntry")
  /\ (Len(reports) = 2 \/ Mode = "Short")
  /\ \A i \in 1..Len(reports) :
       /\ (reports[i][1] = admission \/ Mode = "Mixed")
       /\ (reports[i][2] = head \/ Mode = "StaleHead")
Deliver ==
  /\ phase = "received" /\ phase' = "applied"
  /\ events' = IF Eligible THEN 3 ELSE IF Mode = "Notify" THEN 1 ELSE 0
  /\ status' = IF Eligible THEN "NeedsRepair" ELSE status
  /\ stack' = IF Eligible THEN "BlockedOnParentStack" ELSE stack
  /\ UNCHANGED <<admission,head,high,children,reports,forwarded,again,leftQueue>>
Duplicate ==
  /\ phase = "applied" /\ phase' = "done"
  /\ events' = IF Mode = "Twice" /\ events = 3 THEN 6 ELSE events
  /\ UNCHANGED <<admission,head,high,children,reports,forwarded,status,stack,again,leftQueue>>
Work == Leave \/ Reenter \/ Complete \/ Deliver \/ Duplicate
Next == Work \/ (phase = "done" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"issued","gone","new","received","applied","done"}
  /\ high \in {3,6} /\ children \in [1..2 -> 1..6]
  /\ {admission,forwarded} \subseteq 1..4 /\ head \in {3,4} /\ {again,leftQueue} \subseteq BOOLEAN
  /\ status \in {"Approved","Queued","Landed","NeedsRepair"} /\ events \in 0..6
  /\ stack \in {"Queued","BlockedOnParentStack"} /\ Len(reports) \in 1..2
Fresh == again => admission > 3
StackIDs == /\ high = (IF again THEN 6 ELSE 3)
            /\ children = <<admission+1,admission+2>> /\ children[2] = high
Exact == events >= 3 => Live /\ status = "NeedsRepair"
Once == events \in {0,3}
Atomic == status # "Approved" => (events >= 3) = (stack = "BlockedOnParentStack")
Withdrawn == status = "Approved" => stack = "BlockedOnParentStack"
Left == leftQueue /\ ~again => events < 3
Terminates == <>(phase = "done")
NoOld == ~(phase = "done" /\ again /\ head = 3 /\ forwarded = 1 /\ events = 0)
NoForwarded == ~(phase = "done" /\ again /\ head = 3 /\ forwarded = 4 /\
                  Len(reports) = 2 /\ reports[1][1] = 1 /\ reports[2][1] = 4 /\ events = 0)
NoFresh == ~(phase = "done" /\ again /\ head = 3 /\ events = 3)
NoGone == ~(phase = "done" /\ status = "Landed" /\ events = 0)
NoWithdraw == ~(phase = "done" /\ status = "Approved" /\ stack = "BlockedOnParentStack" /\ events=0)
==============================================================================
