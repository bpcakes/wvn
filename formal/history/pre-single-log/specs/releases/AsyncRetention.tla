------------------------- MODULE AsyncRetention -------------------------
EXTENDS Naturals
CONSTANT Mode
\* sharded WIRE-CHK-04 and sharded WIRE-REL-01. Observe both the specified rule
\* and an explicit alternative. Strict, duplicate-safe async Checks
\* under the specified rule cannot leave PendingChecks on a clean pass.
VARIABLES phase, amended, pureJob, required, same, later, closed, current,
          dispatched, retained, verified, replayed
v == <<phase,amended,pureJob,required,same,later,closed,current,
       dispatched,retained,verified,replayed>>
Init ==
  /\ phase=0 /\ amended \in BOOLEAN /\ pureJob \in BOOLEAN /\ required \in BOOLEAN
  /\ same \in BOOLEAN /\ later \in BOOLEAN /\ closed \in BOOLEAN /\ current \in BOOLEAN
  /\ dispatched=FALSE /\ retained=FALSE /\ verified=FALSE /\ replayed=FALSE
Context == <<amended,pureJob,required,same,later,closed,current>>
Lease ==
  /\ phase=0 /\ phase'=1
  /\ dispatched'=(~pureJob \/ (required /\ amended /\ Mode # "SkipRetention"))
  /\ UNCHANGED <<Context,retained,verified,replayed>>
Persist ==
  /\ phase=1 /\ phase'=2
  /\ retained'=(dispatched /\ (same \/ Mode="Foreign") /\ (later \/ Mode="SameFrame")
                 /\ (closed \/ Mode="MissingPack"))
  /\ UNCHANGED <<Context,dispatched,verified,replayed>>
Promote ==
  /\ phase=2 /\ phase'=3
  /\ verified'=(required /\ (retained \/ Mode="UseWal") /\ (current \/ Mode="Stale"))
  /\ UNCHANGED <<Context,dispatched,retained,replayed>>
Restore ==
  /\ phase=3 /\ phase'=4 /\ replayed'=(verified /\ retained /\ Mode # "Forget")
  /\ UNCHANGED <<Context,dispatched,retained,verified>>
Done == phase=4
Work == Lease \/ Persist \/ Promote \/ Restore
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK == phase \in 0..4 /\ {amended,pureJob,required,same,later,closed,current,
          dispatched,retained,verified,replayed} \subseteq BOOLEAN
LeaseRule == phase>=1 => (dispatched=(~pureJob \/ (required /\ amended)))
Origin == retained => same
Later == retained => later
Closure == retained => closed
Durable == verified => retained
Fresh == verified => current
Replayed == Done /\ verified => replayed
Advances == Done /\ amended /\ required /\ same /\ later /\ closed /\ current => verified
Observed == Done /\ ~amended /\ required /\ pureJob => ~verified
Ends == <>Done
NoBlocked == ~(Done /\ ~amended /\ required /\ pureJob /\ same /\ later /\ closed /\ current /\ ~verified)
NoRepair == ~(Done /\ amended /\ pureJob /\ replayed)
NoOrdinary == ~(Done /\ amended /\ ~required /\ pureJob /\ ~dispatched)
NoStateful == ~(Done /\ ~amended /\ ~pureJob /\ replayed)
NoRefusal == ~(Done /\ amended /\ required /\ same /\ later /\ closed /\ ~current /\ ~verified)
=======================================================================
