---------------- MODULE FailoverCheckpointMachine ----------------
EXTENDS Naturals
CONSTANT Mode
\* PS-PROJ-02. Frames append their digit to the materialized value.
\* Checkpoint at length two may be absent, damaged, byte-correct but
\* semantically wrong, or valid. A valid checkpoint requires prefix evidence.
\* An authenticated catalog pass precedes the semantic fold. Extend can
\* invalidate completion of that pass until the new suffix is scanned.
\* The old writer can win once during replay. The claim contributes digit 9.
VARIABLES len, cp, cursor, view, started, crashed, serving, scanned
v == <<len,cp,cursor,view,started,crashed,serving,scanned>>
Init == len=2 /\ cp \in 0..3 /\ cursor=0 /\ view=0 /\ scanned=0
        /\ started=FALSE /\ crashed=FALSE /\ serving=FALSE
Prior(n) == CASE n=0 -> 0 [] n=1 -> 1 [] n=2 -> 12 [] OTHER -> 123
Base == cp=3 \/ (Mode="ByteOnly" /\ cp=2) \/ (Mode="Damaged" /\ cp=1)
Done == serving
Boot ==
  /\ ~started
  /\ started' = TRUE
  /\ scanned' = (IF Base THEN 2 ELSE 0)
  /\ cursor' = (IF Base THEN 2 ELSE 0)
  /\ view' = (IF Base THEN IF cp=3 THEN 12 ELSE 21 ELSE 0)
  /\ UNCHANGED <<len,cp,crashed,serving>>
Project ==
  /\ ~serving /\ started /\ cursor<len /\ (scanned=len \/ Mode="Premature")
  /\ cursor' = cursor+1
  /\ view' = (IF Mode="Skip" THEN view ELSE view*10+cursor+1)
  /\ UNCHANGED <<len,cp,started,crashed,serving,scanned>>
Extend ==
  /\ ~serving /\ len=2
  /\ len' = 3
  /\ UNCHANGED <<cp,cursor,view,started,crashed,serving,scanned>>
Purge ==
  /\ ~serving /\ cp#0
  /\ cp' = 0
  /\ UNCHANGED <<len,cursor,view,started,crashed,serving,scanned>>
Crash ==
  /\ ~serving /\ started /\ ~crashed
  /\ started' = FALSE
  /\ crashed' = TRUE
  /\ scanned' = 0
  /\ cursor' = 0
  /\ view' = 0
  /\ UNCHANGED <<len,cp,serving>>
Claim ==
  /\ ~serving /\ started /\ (cursor=len \/ Mode="StaleClaim")
  /\ scanned' = len+1
  /\ view' = view*10+9
  /\ cursor' = cursor+1
  /\ len' = len+1
  /\ serving' = TRUE
  /\ UNCHANGED <<cp,started,crashed>>
Scan ==
  /\ ~serving /\ started /\ scanned<len
  /\ scanned' = scanned+1
  /\ UNCHANGED <<len,cp,cursor,view,started,crashed,serving>>
Work == Boot \/ Project \/ Extend \/ Purge \/ Crash \/ Claim \/ Scan
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK == len \in 2..4 /\ cp \in 0..3 /\ cursor \in 0..len /\ view \in 0..9999
          /\ {started,crashed,serving} \subseteq BOOLEAN
ExactFold == view = (IF serving THEN Prior(cursor-1)*10+9 ELSE Prior(cursor))
Scanned == cursor<=scanned /\ scanned<=len
NoIncomplete == ~(scanned=2 /\ len=3 /\ cursor=1)
NoLostTail == serving => cursor=len
Finish == <>Done
NoRebuild == ~(cp=0 /\ serving /\ crashed /\ view=1239)
NoFastStart == ~(started /\ cp=3 /\ cursor=2)
NoBadViewFallback == ~(cp=2 /\ serving /\ view=129)
NoRace == ~(started /\ cp=3 /\ cursor=2 /\ len=3)
===========================================================================
