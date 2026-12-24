----------------------------- MODULE ReleaseIds -----------------------------
EXTENDS Naturals
CONSTANT Mode
\* Two Repository offers. Safe is a proposed shared reservation before
\* either PUT. The two provider keys still advance independently. A
\* restart keeps the committed high-water mark. Restore changes lineage.
VARIABLES generation, high, a, b, putA, putB, reboot, lateA, lateB
v == <<generation,high,a,b,putA,putB,reboot,lateA,lateB>>
Init == generation=1 /\ high=0 /\ a=0 /\ b=0
        /\ putA=FALSE /\ putB=FALSE /\ reboot=FALSE /\ lateA=FALSE /\ lateB=FALSE
Done == putA /\ putB
Key(n) == (IF Mode="ReuseGeneration" THEN 4 ELSE generation*4) + n
Propose(other, visible) ==
  IF Mode="HistoryOnly" THEN
    IF visible /\ other=Key(1) THEN Key(2) ELSE Key(1)
  ELSE IF Mode="Unbound" /\ other#0 /\ ~visible THEN other
  ELSE Key(high+1)
ReserveA ==
  /\ a=0 /\ a'=Propose(b, putB) /\ high'=high+1
  /\ UNCHANGED <<generation,b,putA,putB,reboot,lateA,lateB>>
ReserveB ==
  /\ b=0 /\ b'=Propose(a, putA) /\ high'=high+1
  /\ UNCHANGED <<generation,a,putA,putB,reboot,lateA,lateB>>
WinA ==
  /\ a#0 /\ ~putA /\ putA'=TRUE /\ lateA'=(generation=2 /\ a<8)
  /\ UNCHANGED <<generation,high,a,b,putB,reboot,lateB>>
WinB ==
  /\ b#0 /\ ~putB /\ putB'=TRUE /\ lateB'=(generation=2 /\ b<8)
  /\ UNCHANGED <<generation,high,a,b,putA,reboot,lateA>>
Restart ==
  /\ ~Done /\ ~reboot /\ reboot'=TRUE
  /\ high'=(IF Mode="ForgetWAL" THEN 0 ELSE high)
  /\ UNCHANGED <<generation,a,b,putA,putB,lateA,lateB>>
Install ==
  /\ ~Done /\ generation=1 /\ generation'=2 /\ high'=0
  /\ UNCHANGED <<a,b,putA,putB,reboot,lateA,lateB>>
Work == ReserveA \/ ReserveB \/ WinA \/ WinB \/ Restart \/ Install
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK == generation \in 1..2 /\ high \in 0..2 /\ a \in {0,5,6,9,10} /\ b \in {0,5,6,9,10}
          /\ {putA,putB,reboot,lateA,lateB} \subseteq BOOLEAN
Unique == Done => a#b
Finish == <>Done
NoPending == ~(~putA /\ ~putB /\ a=5 /\ b=6 /\ generation=1)
NoLateA == ~(Done /\ lateA /\ b=9)
NoLateB == ~(Done /\ lateB /\ a=9)
NoBothLate == ~(Done /\ lateA /\ lateB /\ reboot)
NoReboot == ~(Done /\ generation=1 /\ a=6 /\ b=5 /\ reboot)
NoAdvanced == ~(Done /\ a=9 /\ b=10)
=============================================================================
