----------------------------- MODULE ShardIO -----------------------------
EXTENDS Naturals, Sequences
CONSTANT Mode
\* A and B share a Repository. C writes control. Only process A can
\* crash, while C is idle. Its submitted request can still reach storage.
VARIABLES a, b, c, aa, bb, pa, pb, log, wal, stale
v == <<a,b,c,aa,bb,pa,pb,log,wal,stale>>
Init ==
  /\ a = "waiting" /\ b = "waiting" /\ c = "waiting"
  /\ aa = 0 /\ bb = 0 /\ pa = 0 /\ pb = 0
  /\ log = <<>> /\ wal = 0 /\ stale = FALSE
Fresh == wal = Len(log)
Previous == IF wal = 0 \/ Mode = "WrongLink" THEN 0 ELSE log[wal]
Can(other) == (other # "busy" \/ Mode = "SkipBusy") /\ (Fresh \/ Mode = "NoProject")
OpenA ==
  /\ a = "waiting" /\ Can(b)
  /\ a' = "busy" /\ aa' = wal /\ pa' = Previous /\ stale' = ~Fresh
  /\ UNCHANGED <<b,c,bb,pb,log,wal>>
OpenB ==
  /\ b = "waiting" /\ Can(a)
  /\ b' = "busy" /\ bb' = wal /\ pb' = Previous /\ stale' = ~Fresh
  /\ UNCHANGED <<a,c,aa,pa,log,wal>>
OpenC ==
  /\ c = "waiting" /\ c' = "busy"
  /\ UNCHANGED <<a,b,aa,bb,pa,pb,log,wal,stale>>
Restart ==
  /\ a = "busy" /\ b = "waiting" /\ c # "busy" /\ a' = "late"
  /\ UNCHANGED <<b,c,aa,bb,pa,pb,log,wal,stale>>
PutA ==
  /\ a \in {"busy","late"}
  /\ log' = IF aa = Len(log) \/ (Mode = "LateSlot" /\ a = "late")
               THEN Append(log,1) ELSE log
  /\ a' = IF aa = Len(log) \/ Mode = "LostOutcome" THEN "won" ELSE "collision"
  /\ UNCHANGED <<b,c,aa,bb,pa,pb,wal,stale>>
PutB ==
  /\ b = "busy"
  /\ log' = IF bb = Len(log) THEN Append(log,2) ELSE log
  /\ b' = IF bb = Len(log) THEN "won" ELSE "collision"
  /\ UNCHANGED <<a,c,aa,bb,pa,pb,wal,stale>>
PutC ==
  /\ c = "busy" /\ c' = "won"
  /\ UNCHANGED <<a,b,aa,bb,pa,pb,log,wal,stale>>
Project ==
  /\ wal < Len(log) /\ wal' = wal + (IF Mode = "SkipCursor" THEN 2 ELSE 1)
  /\ UNCHANGED <<a,b,c,aa,bb,pa,pb,log,stale>>

Done == {a,b} \subseteq {"won","collision"} /\ c = "won" /\ Fresh
Work == OpenA \/ OpenB \/ OpenC \/ Restart \/ PutA \/ PutB \/ PutC \/ Project
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)

TypeOK ==
  /\ {a,b,c} \subseteq {"waiting","busy","late","won","collision"}
  /\ {aa,bb,pa,pb,wal} \subseteq 0..3 /\ stale \in BOOLEAN
  /\ Len(log) <= 2 /\ \A i \in 1..Len(log) : log[i] \in {1,2}
OneLive == ~(a = "busy" /\ b = "busy")
Projected == ~stale
Cursor == wal <= Len(log)
Exact == \A i \in 1..Len(log) : (IF log[i] = 1 THEN aa ELSE bb) = i-1
Chain == \A i \in 1..Len(log) : (IF log[i] = 1 THEN pa ELSE pb) = (IF i = 1 THEN 0 ELSE log[i-1])
Reply == /\ a = "won" => aa < Len(log) /\ log[aa+1] = 1
         /\ b = "won" => bb < Len(log) /\ log[bb+1] = 2
Complete == <>Done
NoParallel == ~(a = "busy" /\ c = "busy")
NoPending == ~(a = "late" /\ b = "busy")
NoLateWin == ~(b = "collision" /\ a = "won")
NoLateLose == ~(a = "collision" /\ b = "won")
NoJoin == ~(Done /\ log = <<1,2>>)
NoReverse == ~(Done /\ log = <<2,1>>)
NoGap == ~(a = "won" /\ wal < Len(log))
=============================================================================
