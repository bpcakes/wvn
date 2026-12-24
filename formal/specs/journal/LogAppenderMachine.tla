---------------- MODULE LogAppenderMachine ----------------
EXTENDS Naturals
CONSTANT Mode
\* PS-PROJ-01. A tick represents five elapsed seconds. The safe model
\* requires an inline cut at the first missing ordinal. The StrictGreater
\* control waits one ordinal too long. Three post-claim ticks are
\* the first sampled instant past 10.5 seconds. Lean checks individual ms.
VARIABLES len, epoch, clock, tick, cursor, last, halted, overlap, offered, revoked, read, minimum, width, claimed, ack
v == <<len,epoch,clock,tick,cursor,last,halted,overlap,offered,revoked,read,minimum,width,claimed,ack>>
Init == len=1 /\ epoch=1 /\ clock=0 /\ tick=0 /\ cursor=1 /\ last=0
        /\ halted=FALSE /\ offered=FALSE /\ revoked=FALSE /\ read=0 /\ overlap \in BOOLEAN /\ minimum \in BOOLEAN /\ width=0 /\ claimed=0 /\ ack=FALSE
CanPut == epoch=1 /\ cursor=len
Lease == ~halted /\ tick<last+2
CaughtUp == ~minimum \/ cursor=len
Done == epoch=2 /\ revoked /\ offered /\ tick=claimed+3 /\ ack /\ read#0 /\ halted
Offer ==
  /\ ~offered /\ epoch=1
  /\ len' = (IF CanPut THEN len+1 ELSE len)
  /\ cursor' = cursor+1
  /\ offered' = TRUE
  /\ width' = (IF overlap /\ Mode#"SameFrame" THEN 1 ELSE 2)
  /\ UNCHANGED <<epoch,clock,tick,last,halted,overlap,revoked,read,minimum,claimed,ack>>
Claim ==
  /\ epoch=1
  /\ epoch' = 2
  /\ claimed' = tick
  /\ clock' = (IF Mode="ShortClock" THEN 1 ELSE 2)
  /\ len' = len+1
  /\ UNCHANGED <<tick,cursor,last,halted,overlap,offered,revoked,read,minimum,width,ack>>
RejectOld ==
  /\ ~offered /\ epoch=2
  /\ offered' = TRUE
  /\ len' = (IF Mode="IgnoreEpoch" THEN len+1 ELSE len)
  /\ UNCHANGED <<epoch,clock,tick,cursor,last,halted,overlap,revoked,read,minimum,width,claimed,ack>>
Revoke ==
  /\ epoch=2 /\ ~revoked
  /\ len' = len+1
  /\ revoked' = TRUE
  /\ UNCHANGED <<epoch,clock,tick,cursor,last,halted,overlap,offered,read,minimum,width,claimed,ack>>
Tick ==
  /\ (IF epoch=1 THEN tick<4 ELSE tick<claimed+3)
  /\ tick' = tick+1
  /\ UNCHANGED <<len,epoch,clock,cursor,last,halted,overlap,offered,revoked,read,minimum,width,claimed,ack>>
Refresh ==
  /\ ~halted /\ tick>last /\ epoch=1
  /\ last' = tick
  /\ UNCHANGED <<len,epoch,clock,tick,cursor,halted,overlap,offered,revoked,read,minimum,width,claimed,ack>>
Halt ==
  /\ ~halted /\ epoch=2
  /\ halted' = TRUE
  /\ UNCHANGED <<len,epoch,clock,tick,cursor,last,overlap,offered,revoked,read,minimum,width,claimed,ack>>
Serve ==
  /\ read=0 /\ ~halted /\ (Lease \/ Mode="Expired" \/ (Mode="AtBoundary" /\ tick=last+2)) /\ (CaughtUp \/ Mode="IgnoreCursor" \/ (Mode="StrictGreater" /\ minimum /\ cursor+1=len))
  /\ read' = (IF ~Lease THEN 3 ELSE IF ~CaughtUp THEN 4 ELSE IF ack THEN 6 ELSE IF revoked THEN 2 ELSE 1)
  /\ UNCHANGED <<len,epoch,clock,tick,cursor,last,halted,overlap,offered,revoked,minimum,width,claimed,ack>>
Deny ==
  /\ read=0 /\ ~(Lease /\ CaughtUp)
  /\ read' = 5
  /\ UNCHANGED <<len,epoch,clock,tick,cursor,last,halted,overlap,offered,revoked,minimum,width,claimed,ack>>
Acknowledge ==
  /\ revoked /\ ~ack /\ (tick=claimed+3 \/ Mode="EarlyAck")
  /\ ack' = TRUE
  /\ UNCHANGED <<len,epoch,clock,tick,cursor,last,halted,overlap,offered,revoked,read,minimum,width,claimed>>
Work == Offer \/ Claim \/ RejectOld \/ Revoke \/ Tick \/ Refresh \/ Halt \/ Serve \/ Deny \/ Acknowledge
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK == len \in 1..4 /\ epoch \in 1..2 /\ clock \in 0..2 /\ tick \in 0..7 /\ claimed \in 0..4
          /\ cursor \in 1..2 /\ last \in 0..tick /\ read \in 0..6 /\ width \in 0..2
          /\ {halted,overlap,offered,revoked,minimum,ack} \subseteq BOOLEAN
SingleWriter == len = cursor + (epoch-1) + (IF revoked THEN 1 ELSE 0)
ClockFence == epoch=2 => clock=2
BoundedAge == read#3
PostAck == read#6
ClientFence == read#4
Disjoint == overlap => width<2
Finish == <>Done
NoStaleRead == read#2
NoEqualReject == ~(read=5 /\ tick=last+2 /\ ~minimum /\ epoch=1)
NoLateReject == ~(read=5 /\ tick=4 /\ ~minimum /\ epoch=1)
NoPriorOffer == ~(Done /\ cursor=2)
NoCollision == ~(Done /\ cursor=1)
NoGroup == width#2
NoDrain == ~(ack /\ tick=claimed+3 /\ read=5 /\ ~halted)
===========================================================================
