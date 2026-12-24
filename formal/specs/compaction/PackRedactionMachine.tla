---------------- MODULE PackRedactionMachine ----------------
EXTENDS Naturals
CONSTANT Mode
\* PS-PROJ-04. The original contains a target and a surviving WholeBlob.
\* The staged replacement has either the right kind or a digest alias.
\* Expiry and a failed kind check leave an orphan. Redaction fences new use
\* at commit. Acknowledgment additionally requires all physical purges.
\* The positive model requires a final ordinal outcome before orphan
\* classification and a drained physical PUT stream before deletion.
VARIABLES phase, correct, pinned, target, deleting, absent, finished, cache, checkpoint, crashed, ack, offer, pendingPut, late, tip
v == <<phase,correct,pinned,target,deleting,absent,finished,cache,checkpoint,crashed,ack,offer,pendingPut,late,tip>>
Init == phase=0 /\ correct \in BOOLEAN /\ pinned=TRUE /\ target=FALSE
        /\ deleting=FALSE /\ absent=FALSE /\ finished=FALSE /\ cache=TRUE
        /\ checkpoint=TRUE /\ crashed=FALSE /\ ack=FALSE
        /\ offer=FALSE /\ pendingPut=FALSE /\ late=FALSE /\ tip=FALSE
Due == target \/ phase=5
Clean == finished /\ (~target \/ (~cache /\ ~checkpoint))
Done == ack
Reserve ==
  /\ phase=0
  /\ phase' = 1
  /\ UNCHANGED <<correct,pinned,target,deleting,absent,finished,cache,checkpoint,crashed,ack,offer,pendingPut,late,tip>>
Put ==
  /\ phase=1
  /\ phase' = 2
  /\ offer' = FALSE
  /\ pendingPut' = TRUE
  /\ UNCHANGED <<correct,pinned,target,deleting,absent,finished,cache,checkpoint,crashed,ack,late,tip>>
Expire ==
  /\ phase=2
  /\ phase' = 4
  /\ UNCHANGED <<correct,pinned,target,deleting,absent,finished,cache,checkpoint,crashed,ack,offer,pendingPut,late,tip>>
Age ==
  /\ phase=4
  /\ phase' = 5
  /\ UNCHANGED <<correct,pinned,target,deleting,absent,finished,cache,checkpoint,crashed,ack,offer,pendingPut,late,tip>>
Redact ==
  /\ phase=2 /\ offer
  /\ phase' = 3
  /\ target' = TRUE
  /\ offer' = FALSE
  /\ UNCHANGED <<correct,pinned,deleting,absent,finished,cache,checkpoint,crashed,ack,pendingPut,late,tip>>
Drain ==
  /\ pinned /\ ~ack
  /\ pinned' = FALSE
  /\ UNCHANGED <<phase,correct,target,deleting,absent,finished,cache,checkpoint,crashed,ack,offer,pendingPut,late,tip>>
Intent ==
  /\ (Due \/ (phase=4 /\ Mode="TooEarly")) /\ (target \/ tip \/ Mode="BlindTip") /\ (~pinned \/ ~target \/ Mode="IgnorePin") /\ ~deleting /\ (~offer \/ Mode="IgnoreOffer") /\ (~pendingPut \/ Mode="IgnorePut")
  /\ deleting' = TRUE
  /\ UNCHANGED <<phase,correct,pinned,target,absent,finished,cache,checkpoint,crashed,ack,offer,pendingPut,late,tip>>
Remove ==
  /\ Due /\ ~absent /\ (deleting \/ Mode="BlindDelete")
  /\ absent' = TRUE
  /\ UNCHANGED <<phase,correct,pinned,target,deleting,finished,cache,checkpoint,crashed,ack,offer,pendingPut,late,tip>>
Receipt ==
  /\ absent /\ ~finished
  /\ finished' = TRUE
  /\ UNCHANGED <<phase,correct,pinned,target,deleting,absent,cache,checkpoint,crashed,ack,offer,pendingPut,late,tip>>
PurgeCache ==
  /\ target /\ ~ack /\ cache
  /\ cache' = FALSE
  /\ UNCHANGED <<phase,correct,pinned,target,deleting,absent,finished,checkpoint,crashed,ack,offer,pendingPut,late,tip>>
PurgeCheckpoint ==
  /\ target /\ ~ack /\ checkpoint
  /\ checkpoint' = FALSE
  /\ UNCHANGED <<phase,correct,pinned,target,deleting,absent,finished,cache,crashed,ack,offer,pendingPut,late,tip>>
Restart ==
  /\ Due /\ ~ack /\ ~crashed
  /\ crashed' = TRUE
  /\ tip' = (tip /\ deleting)
  /\ finished' = (IF Mode="ForgetDebt" THEN TRUE ELSE finished)
  /\ UNCHANGED <<phase,correct,pinned,target,deleting,absent,cache,checkpoint,ack,offer,pendingPut,late>>
Acknowledge ==
  /\ ~ack /\ (Clean \/ (Mode="EarlyAck" /\ finished))
  /\ ack' = TRUE
  /\ UNCHANGED <<phase,correct,pinned,target,deleting,absent,finished,cache,checkpoint,crashed,offer,pendingPut,late,tip>>
DeliverPut ==
  /\ ~ack /\ pendingPut
  /\ pendingPut' = FALSE
  /\ offer' = (phase=2 /\ (correct \/ Mode="DigestOnly"))
  /\ absent' = FALSE
  /\ UNCHANGED <<phase,correct,pinned,target,deleting,finished,cache,checkpoint,crashed,ack,late,tip>>
ResolveLoss ==
  /\ offer /\ phase \in {4,5}
  /\ offer' = FALSE
  /\ UNCHANGED <<phase,correct,pinned,target,deleting,absent,finished,cache,checkpoint,crashed,ack,pendingPut,late,tip>>
ResolveWin ==
  /\ offer /\ phase \in {4,5} /\ ~deleting
  /\ offer' = FALSE
  /\ target' = TRUE
  /\ phase' = 3
  /\ late' = TRUE
  /\ UNCHANGED <<correct,pinned,deleting,absent,finished,cache,checkpoint,crashed,ack,pendingPut,tip>>
ConfirmTip ==
  /\ phase \in {4,5} /\ ~tip /\ ~deleting
  /\ tip' = TRUE
  /\ UNCHANGED <<phase,correct,pinned,target,deleting,absent,finished,cache,checkpoint,crashed,ack,offer,pendingPut,late>>
Work == Reserve \/ Put \/ Expire \/ Age \/ Redact \/ Drain \/ Intent \/ Remove \/ Receipt \/ PurgeCache \/ PurgeCheckpoint \/ Restart \/ Acknowledge \/ DeliverPut \/ ResolveLoss \/ ResolveWin \/ ConfirmTip
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK == phase \in 0..5
          /\ {correct,pinned,target,deleting,absent,finished,cache,checkpoint,crashed,ack,offer,pendingPut,late,tip} \subseteq BOOLEAN
Survival == target => correct
OldEnough == deleting => Due
ReaderDrain == (target /\ deleting) => ~pinned
PriorIntent == absent => deleting
Confirmed == finished => absent
Removed == ack => Clean
Resolved == deleting => ~offer
SettledPut == (deleting \/ offer) => ~pendingPut
TipCheck == (deleting /\ ~target) => tip
Finish == <>Done
NoOrphan == ~(ack /\ ~target /\ pinned)
NoResume == ~(absent /\ ~finished /\ crashed /\ target)
NoPurged == ~(ack /\ target /\ crashed)
NoReader == ~(target /\ pinned /\ ~cache /\ ~checkpoint)
NoOldOffer == ~(phase=5 /\ offer /\ ~pendingPut /\ crashed)
NoTimedOut == ~(phase=5 /\ pendingPut /\ tip /\ ~deleting)
NoLateWin == ~(late /\ crashed /\ target /\ ack /\ correct)
===========================================================================
