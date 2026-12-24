----------------------------- MODULE DrainRace -----------------------------
EXTENDS Naturals
CONSTANT Mode
VARIABLES phase, gen, now, granted, epoch, owner, start, stop, denied, deadline
v == <<phase,gen,now,granted,epoch,owner,start,stop,denied,deadline>>
Init ==
  /\ phase=0 /\ gen=1 /\ now=1 /\ granted=TRUE
  /\ epoch=1 /\ owner=1 /\ start=1 /\ stop=2 /\ denied=FALSE /\ deadline=0
Live == epoch=gen /\ start <= now /\ now < stop
Tick ==
  /\ phase<3 /\ now<4 /\ now'=now+1
  /\ UNCHANGED <<phase,gen,granted,epoch,owner,start,stop,denied,deadline>>
Revoke ==
  /\ phase<3 /\ granted /\ granted'=FALSE
  /\ UNCHANGED <<phase,gen,now,epoch,owner,start,stop,denied,deadline>>
Install ==
  /\ phase<3 /\ gen=1 /\ gen'=2
  /\ UNCHANGED <<phase,now,granted,epoch,owner,start,stop,denied,deadline>>
Renew ==
  /\ phase=0 /\ owner=1 /\ stop=2
  /\ (granted \/ Mode="IgnoreDenial") /\ (gen=epoch \/ Mode="OldLineage")
  /\ (now < stop \/ (Mode="ClosedInterval" /\ now=stop))
  /\ stop'=3 /\ denied'=(~granted \/ gen#epoch \/ now>=stop)
  /\ UNCHANGED <<phase,gen,now,granted,epoch,owner,start,deadline>>
Acquire ==
  /\ owner=1 /\ ~Live /\ now<4 /\ granted
  /\ (phase=0 \/ (Mode="ReopenAfterWait" /\ phase=2))
  /\ owner'=2 /\ epoch'=gen /\ start'=now /\ stop'=4
  /\ UNCHANGED <<phase,gen,now,granted,denied,deadline>>
Drain ==
  /\ phase=0 /\ phase'=1 /\ deadline'=stop
  /\ UNCHANGED <<gen,now,granted,epoch,owner,start,stop,denied>>
Deploy ==
  /\ phase=1 /\ (~Live \/ Mode="SkipWait") /\ phase'=2
  /\ UNCHANGED <<gen,now,granted,epoch,owner,start,stop,denied,deadline>>
Finish ==
  /\ phase=2 /\ phase'=3
  /\ UNCHANGED <<gen,now,granted,epoch,owner,start,stop,denied,deadline>>
Work == Tick \/ Revoke \/ Install \/ Renew \/ Acquire \/ Drain \/ Deploy \/ Finish
Next == Work \/ (phase=3 /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK == phase \in 0..3 /\ {gen,epoch,owner} \subseteq 1..2 /\
          {granted,denied} \subseteq BOOLEAN /\ {now,start,stop} \subseteq 1..4 /\
          deadline \in 0..4 /\ start<=now /\ start<stop /\ epoch<=gen
Authorized == ~denied
Held == phase<1 \/ stop=deadline
Separated == phase<2 \/ ~Live
Completed == <>(phase=3)
NoExpiry == ~(phase=2 /\ now=2 /\ gen=1)
NoFresh == ~(phase=3 /\ owner=2 /\ epoch=2)
NoRenew == ~(phase=2 /\ stop=3 /\ now=3)
NoReset == ~(phase=2 /\ epoch=1 /\ gen=2 /\ now<stop)
NoRevoked == ~(phase=1 /\ ~granted /\ Live)
=============================================================================
