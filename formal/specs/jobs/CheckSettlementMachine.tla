---------------- MODULE CheckSettlementMachine ----------------
EXTENDS Naturals
CONSTANT Mode
\* PS-PROJ-05. Dispatch precedes the lease. A stopped first attempt
\* cannot start on a late delivery. The passing attempt needs kinds 8, 9 and
\* 10 plus its kind 14 page. Only the earlier catalog or its own delta counts.
\* One narrow strict Receipt has generation zero and a different root.
\* loss is a missing parity or negative Runner grant at one of
\* 1 settlement, 2 qualification or 3 reuse. Zero keeps all three.
\* Disjoint JobKind 3 branch. job 6 is an empty operation, 7 the
\* first prior dispatch, 8 the local tombstone, 9 its logged settlement,
\* 10 an alternative logged terminal, 11 a retry, 12 a final stop.
\* terminal selects Passed, Failed, Cancelled, NeverStarted or 4 for
\* the independent Check branch. late in this branch records recovery.
VARIABLES job, stop, late, index, settled, qualified, repoTaint, scopeTaint, verdict, page, dispatched, loss, terminal
v == <<job,stop,late,index,settled,qualified,repoTaint,scopeTaint,verdict,page,dispatched,loss,terminal>>
Init == ((loss \in 0..3 /\ job=0 /\ terminal=4) \/ (loss=0 /\ job=6 /\ terminal \in 0..3))
         /\ stop=0 /\ late=FALSE /\ index=0 /\ settled=FALSE
        /\ qualified=FALSE /\ repoTaint=FALSE /\ scopeTaint=FALSE /\ verdict=0 /\ page=FALSE /\ dispatched=FALSE
Eligible == loss#1 /\ loss#2
Live == loss=0 /\ qualified /\ ~repoTaint /\ ~scopeTaint
Ready == job=2 \/ job=5
Done == verdict#0 \/ job=11 \/ job=12
Dispatch ==
  /\ job=0
  /\ job' = 1 /\ dispatched' = TRUE
  /\ UNCHANGED <<stop,late,index,settled,qualified,repoTaint,scopeTaint,verdict,page,loss,terminal>>
Start ==
  /\ job=1 \/ (job=0 /\ Mode="NoDispatch")
  /\ job' = 2
  /\ UNCHANGED <<stop,late,index,settled,qualified,repoTaint,scopeTaint,verdict,page,dispatched,loss,terminal>>
NeverStarted ==
  /\ job=1
  /\ job' = 3
  /\ stop' = 1
  /\ UNCHANGED <<late,index,settled,qualified,repoTaint,scopeTaint,verdict,page,dispatched,loss,terminal>>
Terminate ==
  /\ job=2 /\ ~settled
  /\ job' = 3
  /\ stop' = 2
  /\ UNCHANGED <<late,index,settled,qualified,repoTaint,scopeTaint,verdict,page,dispatched,loss,terminal>>
Replace ==
  /\ ~settled /\ (job=3 \/ (job=2 /\ Mode="RetryRunning"))
  /\ job' = 4
  /\ UNCHANGED <<stop,late,index,settled,qualified,repoTaint,scopeTaint,verdict,page,dispatched,loss,terminal>>
BeginNext ==
  /\ job=4
  /\ job' = 5
  /\ UNCHANGED <<stop,late,index,settled,qualified,repoTaint,scopeTaint,verdict,page,dispatched,loss,terminal>>
Delayed ==
  /\ job>=3 /\ job<=5 /\ ~late /\ ~Done
  /\ late' = TRUE
  /\ stop' = (IF Mode="ForgetStop" THEN 0 ELSE stop)
  /\ UNCHANGED <<job,index,settled,qualified,repoTaint,scopeTaint,verdict,page,dispatched,loss,terminal>>
Publish ==
  /\ job<=5 /\ ~Done /\ index=0
  /\ index' = 1
  /\ UNCHANGED <<job,stop,late,settled,qualified,repoTaint,scopeTaint,verdict,page,dispatched,loss,terminal>>
SettleActive ==
  /\ Ready /\ ~settled /\ (index=1 \/ Mode="Sibling") /\ (page \/ Mode="SiblingPage")
  /\ settled' = TRUE
  /\ UNCHANGED <<job,stop,late,index,qualified,repoTaint,scopeTaint,verdict,page,dispatched,loss,terminal>>
SettleOwn ==
  /\ Ready /\ ~settled /\ index=0
  /\ settled' = TRUE
  /\ index' = 2 /\ page' = TRUE
  /\ UNCHANGED <<job,stop,late,qualified,repoTaint,scopeTaint,verdict,dispatched,loss,terminal>>
Qualify ==
  /\ settled /\ ~qualified /\ ~Done
  /\ Eligible \/ (loss=1 /\ Mode="SkipSettlementGrant") \/ (loss=2 /\ Mode="SkipParityGrant")
  /\ qualified' = TRUE
  /\ UNCHANGED <<job,stop,late,index,settled,repoTaint,scopeTaint,verdict,page,dispatched,loss,terminal>>
BumpRepo ==
  /\ job<=5 /\ ~Done /\ ~repoTaint
  /\ repoTaint' = TRUE
  /\ UNCHANGED <<job,stop,late,index,settled,qualified,scopeTaint,verdict,page,dispatched,loss,terminal>>
BumpScope ==
  /\ job<=5 /\ ~Done /\ ~scopeTaint
  /\ scopeTaint' = TRUE
  /\ UNCHANGED <<job,stop,late,index,settled,qualified,repoTaint,verdict,page,dispatched,loss,terminal>>
Reuse ==
  /\ settled /\ ~Done /\ (qualified \/ Mode="CrossRoot") /\ (~scopeTaint \/ Mode="OldScope") /\ (~repoTaint \/ Mode="OldEpoch")
  /\ loss#3 \/ Mode="SkipCurrentGrant"
  /\ verdict' = 1
  /\ UNCHANGED <<job,stop,late,index,settled,qualified,repoTaint,scopeTaint,page,dispatched,loss,terminal>>
Reject ==
  /\ settled /\ ~Done /\ ~Live
  /\ verdict' = 2
  /\ UNCHANGED <<job,stop,late,index,settled,qualified,repoTaint,scopeTaint,page,dispatched,loss,terminal>>
PublishPage ==
  /\ job<=5 /\ ~Done /\ ~page
  /\ page' = TRUE
  /\ UNCHANGED <<job,stop,late,index,settled,qualified,repoTaint,scopeTaint,verdict,dispatched,loss,terminal>>
OfferEffect ==
  /\ job=6 /\ job'=7 /\ dispatched'=TRUE
  /\ UNCHANGED <<stop,late,index,settled,qualified,repoTaint,scopeTaint,verdict,page,loss,terminal>>
ObserveStop ==
  /\ job=7 /\ terminal=3 /\ job'=8 /\ stop'=1
  /\ UNCHANGED <<late,index,settled,qualified,repoTaint,scopeTaint,verdict,page,dispatched,loss,terminal>>
RecordNever ==
  /\ job=8 /\ job'=9 /\ index'=2
  /\ UNCHANGED <<stop,late,settled,qualified,repoTaint,scopeTaint,verdict,page,dispatched,loss,terminal>>
RecordOther ==
  /\ job=7 /\ terminal#3 /\ job'=10 /\ index'=2 /\ stop'=2
  /\ UNCHANGED <<late,settled,qualified,repoTaint,scopeTaint,verdict,page,dispatched,loss,terminal>>
Redispatch ==
  /\ job=9 \/ (job=8 /\ Mode="UnloggedStop") \/ (job=10 /\ Mode="RetryOther")
           \/ (job=6 /\ Mode="DoubleOffer") \/ (job=7 /\ Mode="PendingRetry")
  /\ job'=11 /\ dispatched'=TRUE
  /\ UNCHANGED <<stop,late,index,settled,qualified,repoTaint,scopeTaint,verdict,page,loss,terminal>>
FinishOther ==
  /\ job=10 /\ job'=12
  /\ UNCHANGED <<stop,late,index,settled,qualified,repoTaint,scopeTaint,verdict,page,dispatched,loss,terminal>>
RecoverLedger ==
  /\ (job=8 \/ job=9) /\ ~late /\ late'=TRUE
  /\ stop' = IF Mode="LostLedger" THEN 0 ELSE stop
  /\ UNCHANGED <<job,index,settled,qualified,repoTaint,scopeTaint,verdict,page,dispatched,loss,terminal>>
Work == Dispatch \/ Start \/ NeverStarted \/ Terminate \/ Replace \/ BeginNext \/ Delayed \/ Publish \/ SettleActive \/ SettleOwn \/ Qualify \/ BumpRepo \/ BumpScope \/ Reuse \/ Reject \/ PublishPage \/ OfferEffect \/ ObserveStop \/ RecordNever \/ RecordOther \/ Redispatch \/ FinishOther \/ RecoverLedger
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK == loss \in 0..3 /\ job \in 0..12 /\ terminal \in 0..4 /\ (job<6 <=> terminal=4) /\ stop \in 0..2 /\ index \in 0..2 /\ verdict \in 0..2
          /\ {late,settled,qualified,repoTaint,scopeTaint,page,dispatched} \subseteq BOOLEAN
OneExecution == job>=3 /\ job<=5 => stop#0
OwnClosure == settled => index#0
HasPage == settled => page
HasDispatch == job>=2 /\ job#6 => dispatched
NoPriorPage == ~(verdict=1 /\ index=1 /\ page)
AtProof == qualified => Eligible
NoGrantChange == ~(verdict=2 /\ qualified /\ loss=3 /\ ~repoTaint /\ ~scopeTaint)
NoRestoredGrant == ~(verdict=2 /\ ~qualified /\ loss=1 /\ ~repoTaint /\ ~scopeTaint)
Satisfied == verdict=1 => Live
EffectFence == job=11 => terminal=3 /\ stop=1 /\ index=2
NoRestartRetry == ~(job=11 /\ late)
NoPassedStop == ~(job=12 /\ terminal=0)
NoFailedStop == ~(job=12 /\ terminal=1)
NoCancelledStop == ~(job=12 /\ terminal=2)
Finish == <>Done
NoRecovery == ~(verdict=1 /\ stop=1 /\ late)
NoTermination == ~(verdict=1 /\ stop=2 /\ index=1)
NoLocal == ~(verdict=1 /\ stop=0 /\ index=2)
NoRedaction == ~(verdict=2 /\ qualified /\ repoTaint /\ scopeTaint)
===========================================================================
