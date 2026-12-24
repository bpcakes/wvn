------------------------- MODULE PromotionOrder -------------------------
EXTENDS Naturals
CONSTANT Mode
\* sharded MUT-CHK-02 and sharded MUT-REL-01. Evaluate both the published
\* SettleJobRecord selectors and a proposed promotion-aware extension.
\* One conflicting peer at a time. 0 = prior signer, 1 = own signer,
\* 2/3 = scope/epoch, 4 = qualification, 5/6 = track/Release,
\* 7 = other required job, 8 = independent signer.
VARIABLES phase, peer, amended, reverse, together, current, promoted, reconstructed
v == <<phase,peer,amended,reverse,together,current,promoted,reconstructed>>
Init ==
  /\ phase=0 /\ peer \in 0..8 /\ amended \in BOOLEAN /\ reverse \in BOOLEAN
  /\ together=FALSE /\ current=TRUE /\ promoted=FALSE /\ reconstructed=FALSE
Drop == CASE peer=0 -> Mode="Prior"
          [] peer=1 -> Mode="Own"
          [] peer=2 -> Mode="Scope"
          [] peer=3 -> Mode="Epoch"
          [] peer=4 -> Mode="Qual"
          [] peer=5 -> Mode="Track"
          [] peer=6 -> Mode="Release"
          [] peer=7 -> Mode="Job"
          [] OTHER -> FALSE
Admit ==
  /\ phase=0 /\ phase'=1
  /\ together'=(IF amended THEN peer=8 \/ Drop ELSE peer # 1)
  /\ UNCHANGED <<peer,amended,reverse,current,promoted,reconstructed>>
\* For peer 0, replay the last Check before or after a prior signer's
\* revocation. Record the promotion event, not later re-evaluation.
Project ==
  /\ phase=1 /\ phase'=2
  /\ current'=~(together /\ peer=0)
  /\ promoted'=(together /\ ~(reverse /\ peer=0))
  /\ UNCHANGED <<peer,amended,reverse,together,reconstructed>>
Restore ==
  /\ phase=2 /\ phase'=3
  /\ reconstructed'=(promoted /\ (Mode # "ReplayNow" \/ current))
  /\ UNCHANGED <<peer,amended,reverse,together,current,promoted>>
Done == phase=3
Work == Admit \/ Project \/ Restore
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK == phase \in 0..3 /\ peer \in 0..8 /\
          {amended,reverse,together,current,promoted,reconstructed} \subseteq BOOLEAN
PriorGuard == amended /\ peer=0 => ~together
OwnGuard == peer=1 => ~together
ScopeGuard == amended /\ peer=2 => ~together
EpochGuard == amended /\ peer=3 => ~together
QualGuard == amended /\ peer=4 => ~together
TrackGuard == amended /\ peer=5 => ~together
ReleaseGuard == amended /\ peer=6 => ~together
JobGuard == amended /\ peer=7 => ~together
Replay == Done => promoted=reconstructed
Separate == phase>0 /\ peer=8 => together
Faithful == phase>0 /\ ~amended => together=(peer # 1)
Ends == <>Done
NoPromotion == ~(Done /\ ~amended /\ peer=0 /\ promoted)
NoPriorBlock == ~(Done /\ ~amended /\ peer=0 /\ ~promoted)
NoNewGuard == ~(Done /\ amended /\ peer=0 /\ ~together)
NoIndependent == ~(Done /\ amended /\ peer=8 /\ promoted)
=======================================================================
