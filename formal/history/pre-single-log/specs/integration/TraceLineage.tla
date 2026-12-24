----------------------------- MODULE TraceLineage -----------------------------
EXTENDS Naturals
CONSTANT Mode
\* sharded PROJ-00. A Project/Clear pair is one atomic Landing. A reset
\* replaces the WAL outbox, which can be shorter, equal or longer.
VARIABLES phase, old, size, restored, fresh, generation, outbox, mark, delta, delivered
v == <<phase,old,size,restored,fresh,generation,outbox,mark,delta,delivered>>
Init ==
  /\ phase=0 /\ old \in 0..3 /\ size \in 1..2 /\ restored \in 0..6 /\ fresh \in 2..3
  /\ generation=1 /\ outbox=old /\ mark=old /\ delta=0 /\ delivered=0
Project ==
  /\ phase \in {0,3} /\ phase'=phase+1 /\ outbox'=outbox+size
  /\ delta'=IF Mode="Suppressed" THEN 0
            ELSE IF Mode="Reemit" THEN outbox' ELSE outbox'-mark
  /\ mark'=outbox' /\ delivered'=delivered+delta'
  /\ UNCHANGED <<old,size,restored,fresh,generation>>
Clear ==
  /\ phase \in {1,4} /\ phase'=phase+1
  /\ delta'=IF Mode="Duplicate" THEN delta ELSE 0
  /\ delivered'=delivered+delta'
  /\ UNCHANGED <<old,size,restored,fresh,generation,outbox,mark>>
RestoreLineageReset ==
  /\ phase=2 /\ phase'=3
  /\ generation'=IF Mode="Stale" THEN generation ELSE fresh
  /\ outbox'=restored /\ mark'=IF Mode="OldMark" THEN mark ELSE restored
  /\ delta'=IF Mode="OldDrop" THEN IF restored>mark THEN restored-mark ELSE 0 ELSE 0
  /\ delivered'=delivered+delta'
  /\ UNCHANGED <<old,size,restored,fresh>>
Work == Project \/ Clear \/ RestoreLineageReset
Next == Work \/ (phase=5 /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK == phase \in 0..5 /\ old \in 0..3 /\ size \in 1..2 /\ restored \in 0..6
          /\ fresh \in 2..3 /\ generation \in 1..3 /\ outbox \in 0..8
          /\ mark \in 0..8 /\ delta \in 0..8 /\ delivered \in 0..16
Baseline == mark=outbox
Lineage == generation=(IF phase<3 THEN 1 ELSE fresh)
ResetSilent == phase=3 => delta=0
ClearSilent == phase \in {2,5} => delta=0
Projected == phase \in {1,4} => delta=size
Total == delivered=(IF phase<1 THEN 0 ELSE IF phase<4 THEN size ELSE 2*size)
Finish == <>(phase=5)
NoShorter == ~(phase=5 /\ restored<old+size /\ fresh=3)
NoEqual == ~(phase=5 /\ restored=old+size)
NoLonger == ~(phase=5 /\ restored>old+size /\ size=2)
NoZero == ~(phase=5 /\ old=0 /\ restored=0)
===============================================================================
