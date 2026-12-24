---------------- MODULE ParallelMergeTrainMachine ----------------
EXTENDS Naturals, Heads
CONSTANT Mode
\* PS-PROJ-06. A sibling lane can change the branch tip indefinitely.
\* Its parity is excluded from the failure key. A distinct scope or a Pass
\* can reset a period once each. The two-target group revalidates both tips
\* and its approval at a single ordinal. Fair progress requires a stable key.
\* qualified=0 solo, 1 both clear, 2 left selects right, 3 right selects
\* left, 4 mutual selection using the two prospective touched path sets.
VARIABLES tip, scope, fails, period, veto, queued, winner, other, approval, raced, qualified, blocked, phase, high, leftLive, rightLive, rightView, expected, withheld, sameId, caller, eviction, exact, head, used, leftFirst, rightFirst, accepted, stopped, callerLive, parentLive, cause, constrained, denial, trial, archiveLive, metadataLive, releaseLive
extras == <<constrained,denial,trial,archiveLive,metadataLive,releaseLive>>
permissions == <<extras,stopped,callerLive,parentLive,cause>>
train == <<tip,scope,fails,period,veto,queued,winner,other,approval,raced,qualified,blocked>>
pair == <<permissions,phase,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
v == <<train,pair>>
Init == tip=FALSE /\ scope=FALSE /\ fails=0 /\ period=0 /\ veto=0
        /\ queued=TRUE /\ winner=FALSE /\ other=FALSE /\ approval=TRUE /\ raced=FALSE
        /\ qualified \in 0..4 /\ blocked=FALSE
        /\ constrained=FALSE /\ denial=0 /\ trial=0 /\ archiveLive=TRUE /\ metadataLive=TRUE /\ releaseLive=TRUE
        /\ stopped=FALSE /\ callerLive=TRUE /\ parentLive=TRUE /\ cause=0
        /\ phase \in 0..1 /\ (phase=1 => qualified=0)
        /\ high=0 /\ leftLive=FALSE /\ rightLive=FALSE /\ rightView=FALSE
        /\ expected=0 /\ withheld=0 /\ sameId=TRUE /\ caller=TRUE /\ eviction=FALSE
        /\ exact=TRUE /\ head=0 /\ used=0 /\ leftFirst=FALSE /\ rightFirst=FALSE /\ accepted=FALSE
Committed == winner \/ other
Free == queued /\ veto#1 /\ fails<2
Done == (~queued /\ Committed) \/ phase \in {8,9,11,16,17,22,26,27,28,29,32,33,36,39,40,43,45} \/ (phase=35 /\ head=1)
Sibling ==
  /\ phase=0 /\ UNCHANGED pair
  /\ queued /\ (qualified=1 \/ Mode="Unqualified" \/ (Mode="LeftOnly" /\ qualified=3) \/ (Mode="RightOnly" /\ qualified=2))
  /\ tip' = ~tip
  /\ fails' = (IF Mode="TipReset" THEN 0 ELSE fails)
  /\ UNCHANGED <<scope,period,veto,queued,winner,other,approval,raced,qualified,blocked>>
ScopeChange ==
  /\ phase=0 /\ UNCHANGED pair
  /\ queued /\ ~scope /\ veto#1
  /\ scope' = TRUE
  /\ fails' = (IF Mode="MixKeys" THEN fails ELSE 0)
  /\ period' = 0
  /\ UNCHANGED <<tip,veto,queued,winner,other,approval,raced,qualified,blocked>>
Pass ==
  /\ phase=0 /\ UNCHANGED pair
  /\ queued /\ veto=0
  /\ veto' = 1
  /\ period' = 0
  /\ fails' = (IF Mode="Revive" THEN fails ELSE 0)
  /\ UNCHANGED <<tip,scope,queued,winner,other,approval,raced,qualified,blocked>>
Expire ==
  /\ phase=0 /\ UNCHANGED pair
  /\ veto=1
  /\ veto' = 2
  /\ UNCHANGED <<tip,scope,fails,period,queued,winner,other,approval,raced,qualified,blocked>>
Fail ==
  /\ phase=0 /\ UNCHANGED pair
  /\ Free \/ (Mode="IgnorePass" /\ veto=1)
  /\ fails' = fails+1
  /\ period' = period+1
  /\ UNCHANGED <<tip,scope,veto,queued,winner,other,approval,raced,qualified,blocked>>
Evict ==
  /\ phase=0 /\ UNCHANGED pair
  /\ queued /\ fails=2 /\ veto#1
  /\ queued' = FALSE /\ blocked' = (Mode#"OrphanStack")
  /\ UNCHANGED <<tip,scope,fails,period,veto,winner,other,approval,raced,qualified>>
Race ==
  /\ phase=0 /\ UNCHANGED pair
  /\ ~Committed /\ ~raced
  /\ raced' = TRUE
  /\ approval' = FALSE
  /\ UNCHANGED <<tip,scope,fails,period,veto,queued,winner,other,qualified,blocked>>
LiveHeads == IF ~raced THEN {1} ELSE IF approval THEN Resolved ELSE Diverged
Review ==
  /\ phase=0 /\ UNCHANGED pair
  /\ CanReconcile(LiveHeads, LiveHeads, LiveHeads)
  /\ ~approval /\ ~Committed
  /\ approval' = TRUE
  /\ UNCHANGED <<tip,scope,fails,period,veto,queued,winner,other,raced,qualified,blocked>>
Commit ==
  /\ phase=0 /\ UNCHANGED pair
  /\ ~Committed /\ (ApprovedHead(LiveHeads, IF raced THEN 3 ELSE 1) \/ Mode="StaleWindow")
  /\ winner' = TRUE
  /\ other' = (Mode#"PartialCommit")
  /\ UNCHANGED <<tip,scope,fails,period,veto,queued,approval,raced,qualified,blocked>>
\* Ring 0 admission. A third member can be missing. Each local exit
\* leaves its other Repository and the other filtered view undisturbed.
\* The train above observes a replaceable scheduler and caller commit.
\* LandPair below is autonomous and requires current queue authority.
JoinPair ==
  /\ phase=1 /\ phase'=2 /\ high'=1
  /\ expected' \in {2,3}
  /\ leftLive'=TRUE /\ rightLive'=TRUE /\ rightView'=TRUE
  /\ UNCHANGED <<train,permissions,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
WithdrawLeft ==
  /\ phase=2 /\ phase'=3
  /\ leftLive'=FALSE /\ rightLive'=(Mode \notin {"Cascade","HiddenCascade"})
  /\ rightView'=(Mode#"Cascade") /\ caller'=(Mode#"AutoWithdrawal")
  /\ UNCHANGED <<train,permissions,high,expected,withheld,sameId,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
ClearRight ==
  /\ phase=2 /\ phase'=4
  /\ leftLive'=TRUE /\ rightLive'=FALSE /\ rightView'=FALSE
  /\ UNCHANGED <<train,permissions,high,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
EvictLeft ==
  /\ phase=2 /\ phase'=7 /\ eviction'=TRUE
  /\ leftLive'=FALSE /\ rightLive'=(Mode#"EvictPartner") /\ rightView'=rightLive'
  /\ UNCHANGED <<train,permissions,high,expected,withheld,sameId,caller,exact,head,used,leftFirst,rightFirst,accepted>>
RestartPair ==
  /\ phase \in {3,4,7} /\ phase'=5
  /\ UNCHANGED <<train,permissions,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
RequeueOne ==
  /\ phase=5 /\ leftLive#rightLive
  /\ phase'=6 /\ high'=(IF Mode="ReuseAdmission" THEN high ELSE high+1)
  /\ leftLive'=TRUE /\ rightLive'=TRUE /\ rightView'=TRUE
  /\ UNCHANGED <<train,permissions,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
WithdrawAgain ==
  /\ phase=6 /\ phase'=8
  /\ leftLive'=FALSE /\ rightLive'=TRUE /\ rightView'=TRUE
  /\ UNCHANGED <<train,permissions,high,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
LandPair ==
  /\ phase \in {2,6,10} /\ leftLive /\ rightLive
  /\ (expected=2 \/ Mode="Underfilled")
  /\ phase'=9 /\ sameId'=(Mode#"SplitLanding") /\ exact'=(Mode#"Substitute")
  /\ withheld'=(IF Mode="NoStub" THEN 0 ELSE 1)
  /\ used'=(IF Mode="OldRevision" THEN 0 ELSE head)
  /\ leftLive'=FALSE /\ rightLive'=FALSE /\ rightView'=FALSE
  /\ UNCHANGED <<train,permissions,high,expected,caller,eviction,head,leftFirst,rightFirst,accepted>>
AdvanceHead ==
  /\ phase=2 /\ expected=2 /\ phase'=10 /\ head'=1
  /\ leftLive'=(Mode#"DropAdmission")
  /\ UNCHANGED <<train,permissions,high,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,used,leftFirst,rightFirst,accepted>>
AttemptRevoked ==
  /\ phase=3 /\ Mode="ApprovalOnly" /\ approval /\ ~leftLive
  /\ phase'=12
  /\ UNCHANGED <<train,permissions,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
\* S03. Same Repository, two Branches and a shared Group. Withdraw
\* followed by Enqueue succeeds. The reverse order fails. The RepoQueueSeq
\* pre-frame reservation rejects this batch in either order. The
\* Sequential control uses the first serial verdict as admission.
CurrentMembers == IF leftLive THEN {"x"} ELSE {}
LeaveFirst(q) == "x" \in q /\ (q \ {"x"}) = {}
AdmitFirst(q) == q = {} /\ "x" \in (q \cup {"y"})
ObserveExchange ==
  /\ phase=2 /\ phase'=11
  /\ leftFirst'=LeaveFirst(CurrentMembers) /\ rightFirst'=AdmitFirst(CurrentMembers)
  /\ accepted'=(IF Mode="Sequential" THEN leftFirst' ELSE FALSE)
  /\ UNCHANGED <<train,permissions,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used>>
\* The second order discrepancy is local to one branch and uses no
\* group. In phases 13..17 X and B occupy the left and right cells.
\* C stays queued and names B. The B row, if present, still names X.
JoinStack ==
  /\ phase=1 /\ phase'=13 /\ high'=3
  /\ leftLive'=TRUE /\ rightLive'=TRUE /\ rightView'=TRUE
  /\ UNCHANGED <<train,permissions,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
WithdrawRoot ==
  /\ phase=13 /\ phase'=14 /\ leftLive'=FALSE
  /\ UNCHANGED <<train,permissions,high,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
CanAttach(middle) ==
  LET first == "C"
      second == "B"
      third == IF middle THEN "X" ELSE "gap"
  IN "X" \notin {first,second,third}
ObserveDependency ==
  /\ phase=14 /\ phase'=16 /\ ~leftLive /\ rightLive
  /\ leftFirst'=CanAttach(FALSE) /\ rightFirst'=CanAttach(rightLive)
  /\ accepted'=(IF Mode="OnlyParent" THEN leftFirst' ELSE FALSE)
  /\ UNCHANGED <<train,permissions,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used>>
ClearAncestor ==
  /\ phase=14 /\ phase'=15 /\ rightLive'=FALSE /\ rightView'=FALSE
  /\ UNCHANGED <<train,permissions,high,leftLive,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
RetryRoot ==
  /\ phase=15 /\ phase'=17 /\ CanAttach(rightLive)
  /\ leftLive'=TRUE /\ high'=high+1
  /\ UNCHANGED <<train,permissions,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
\* The group and the solo tests have independent initial choices. The
\* caller grants the solo slot after a withdrawal (1), eviction (2),
\* or clearing approvals (3). A writer publication cannot re-grant it.
OpenSolo ==
  /\ phase=1 /\ phase'=18 /\ high'=1 /\ leftLive'=TRUE
  /\ UNCHANGED <<train,permissions,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
StopSolo ==
  /\ phase=18 /\ phase'=19 /\ cause' \in 1..3 /\ stopped'=TRUE /\ leftLive'=FALSE
  /\ UNCHANGED <<train,extras,callerLive,parentLive,high,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
RestackSolo ==
  /\ phase=19 /\ phase'=20 /\ head'=1
  /\ stopped'=(stopped /\ Mode#"RestackResets")
  /\ UNCHANGED <<train,extras,cause,callerLive,parentLive,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,used,leftFirst,rightFirst,accepted>>
ResumeSolo ==
  /\ phase \in {19,20} /\ phase'=21 /\ stopped'=(stopped /\ Mode#"RestartResets")
  /\ UNCHANGED <<train,extras,cause,callerLive,parentLive,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
AttemptAuto ==
  /\ phase=21 /\ phase'=22
  /\ accepted'=(~stopped \/ Mode="AutoRetry")
  /\ leftLive'=accepted' /\ high'=(IF accepted' THEN high+1 ELSE high)
  /\ UNCHANGED <<train,permissions,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst>>
CallerReturns ==
  /\ phase=21 /\ phase'=23 /\ stopped'=(Mode="MissedReset") /\ leftLive'=TRUE /\ high'=high+1
  /\ UNCHANGED <<train,extras,cause,callerLive,parentLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
RevokeCaller ==
  /\ phase \in {18,23} /\ phase'=24 /\ callerLive'=FALSE
  /\ UNCHANGED <<train,extras,cause,stopped,parentLive,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
RetractParent ==
  /\ phase \in {18,23} /\ phase'=25 /\ parentLive'=FALSE
  /\ UNCHANGED <<train,extras,cause,stopped,callerLive,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
DecideSolo ==
  /\ phase \in {18,23,24,25,34} /\ phase'=26
  /\ accepted'=(leftLive /\ (callerLive \/ Mode="OldSponsor") /\ (parentLive \/ Mode="HistoricalParent")
                /\ (denial=0 \/ (denial=1 /\ Mode="LeafOnly") \/ (denial=3 /\ Mode="IgnoreRole")))
  /\ leftLive'=(leftLive /\ ~accepted') /\ used'=head
  /\ UNCHANGED <<train,permissions,high,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,leftFirst,rightFirst>>
\* The old serial decisions agree for unrelated Changes. A shared
\* RepoQueueSeq read still conflicts with a new Enqueue in that frame.
ObserveNeutral ==
  /\ phase=18 /\ phase'=27 /\ leftFirst'=TRUE /\ rightFirst'=TRUE
  /\ accepted'=(Mode="NoSequenceRead")
  /\ UNCHANGED <<train,permissions,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used>>
\* A third Repository proposes the same group ID at the landing cut.
ObserveConsumed ==
  /\ phase=2 /\ expected=2 /\ phase'=28
  /\ accepted'=(Mode="ReuseGroup")
  /\ UNCHANGED <<train,permissions,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst>>
\* The writer head has a landed base but its caller predecessor does not.
\* The alternate case is NeedsRepair on a different, unblocked Branch.
ObserveStack ==
  /\ phase=1 /\ phase'=29 /\ eviction' \in BOOLEAN
  /\ accepted'=(IF eviction' THEN Mode="SkipRepair" ELSE Mode="HeadBaseOnly")
  /\ UNCHANGED <<train,permissions,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,exact,head,used,leftFirst,rightFirst>>
\* The two nullable fields are independent. In this branch trial is
\* 0 for solo, 1 for a dependency, 2 for a group, 3 for both.
\* A caller fix can follow admission directly or after an ordinary exit.
DeclareConstraints ==
  /\ phase=1 /\ phase'=30 /\ trial' \in 0..3 /\ leftLive'=TRUE /\ high'=1
  /\ constrained'=(((trial' \in {1,3} /\ Mode#"SkipDependency")
                \/ (trial' \in {2,3} /\ Mode#"SkipGroup")
                \/ Mode="BlockPlain") /\ ~(trial'=3 /\ Mode="ExclusiveOr"))
  /\ UNCHANGED <<train,denial,archiveLive,metadataLive,releaseLive,stopped,callerLive,parentLive,cause,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
ExitBeforeFix ==
  /\ phase=30 /\ phase'=44 /\ cause'=1 /\ leftLive'=FALSE /\ stopped'=TRUE
  /\ UNCHANGED <<train,extras,callerLive,parentLive,high,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
PublishAfterEntry ==
  /\ phase \in {30,44} /\ phase'=31 /\ constrained'=(constrained /\ Mode#"PublishDrops")
  /\ leftLive'=FALSE /\ head'=1 /\ stopped'=FALSE
  /\ UNCHANGED <<train,denial,trial,archiveLive,metadataLive,releaseLive,callerLive,parentLive,cause,high,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,used,leftFirst,rightFirst,accepted>>
ResumeAfterFix ==
  /\ phase=31 /\ phase'=46 /\ constrained'=(constrained /\ Mode#"RestartDrops")
  /\ UNCHANGED <<train,denial,trial,archiveLive,metadataLive,releaseLive,stopped,callerLive,parentLive,cause,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
SoloAttempt ==
  /\ phase=46 /\ phase'=32 /\ accepted'=(~stopped /\ (~constrained \/ Mode="BypassConstraint"))
  /\ leftLive'=accepted' /\ high'=(IF accepted' THEN high+1 ELSE high)
  /\ UNCHANGED <<train,permissions,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst>>
ExplicitSolo ==
  /\ phase=46 /\ phase'=33 /\ accepted'=TRUE /\ constrained'=(constrained /\ Mode="KeepConstraint")
  /\ leftLive'=TRUE /\ high'=high+1
  /\ UNCHANGED <<train,denial,trial,archiveLive,metadataLive,releaseLive,stopped,callerLive,parentLive,cause,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst>>
\* The CommitLanding has already met the dependency and partner checks.
LandAdmitted ==
  /\ phase=30 /\ phase'=45 /\ leftLive'=FALSE /\ constrained'=(constrained /\ Mode="KeepAfterLanding")
  /\ UNCHANGED <<train,denial,trial,archiveLive,metadataLive,releaseLive,stopped,callerLive,parentLive,cause,high,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
\* The queue sponsor remains unrevoked. Losing an ancestor (1), the
\* leaf actor (2) or the last QueueManage grant (3) is independently fatal.
LoseGrant ==
  /\ phase=18 /\ phase'=34 /\ denial' \in 1..3
  /\ UNCHANGED <<train,constrained,trial,archiveLive,metadataLive,releaseLive,stopped,callerLive,parentLive,cause,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
AbandonHead ==
  /\ phase=1 /\ phase'=35 /\ head' \in 0..1
  /\ accepted'=(head'=0 \/ Mode="SoleHead")
  /\ UNCHANGED <<train,permissions,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,used,leftFirst,rightFirst>>
FollowupChild ==
  /\ phase=35 /\ head=0 /\ accepted /\ phase'=36
  /\ parentLive'=(parentLive /\ Mode#"DropAbandoned")
  /\ UNCHANGED <<train,extras,stopped,callerLive,cause,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
\* The second Revision is observed both at CommitLanding and after a
\* later erasure. Cases 1 and 4 roll back one file or several paths.
\* 2 is a clean inverse and 3 an unchanged tip. In 5 a full rollback
\* is also a clean inverse. In 6 the unchanged tip equals the old Tree.
FullTree(i) == i \in {1,4,5,6}
SameTip(i) == i \in {3,6}
KeepDependency(i) == SameTip(i) \/ ~FullTree(i)
RetractRange ==
  /\ phase=1 /\ phase'=37 /\ trial' \in 1..6
  /\ releaseLive'=(Mode="ReleaseSelective" /\ KeepDependency(trial'))
  /\ parentLive'=(Mode#"OneIndex" /\ KeepDependency(trial'))
  /\ UNCHANGED <<train,constrained,denial,archiveLive,metadataLive,stopped,callerLive,cause,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
EraseLater ==
  /\ phase=37 /\ phase'=38
  /\ UNCHANGED <<train,permissions,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
RebuildRange ==
  /\ phase=38 /\ phase'=39
  /\ archiveLive'=(IF Mode="UnstablePriority" THEN trial#4
                     ELSE IF Mode="RollbackFirst" THEN ~FullTree(trial)
                     ELSE KeepDependency(trial))
  /\ metadataLive'=(trial \in {2,3,6})
  /\ UNCHANGED <<train,constrained,denial,trial,releaseLive,stopped,callerLive,parentLive,cause,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
ErasedAtCut ==
  /\ phase=1 /\ phase'=40 /\ accepted'=(Mode="EraseTooSoon")
  /\ UNCHANGED <<train,permissions,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst>>
\* PS-WIRE-LOG-05, MergeConflict. Trials 7..9 have one equal pair.
\* 10 merges, 11 conflicts, 12 deletes, 13 is chunked, 14 changes mode,
\* 15 is a different entry kind, 16 is binary, 17 already lacks bytes.
ObserveEdit ==
  /\ phase=1 /\ phase'=41 /\ trial' \in 7..17
  /\ UNCHANGED <<train,constrained,denial,archiveLive,metadataLive,releaseLive,stopped,callerLive,parentLive,cause,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst,accepted>>
DecideEdit ==
  /\ phase=41 /\ phase'=42
  /\ accepted'=((trial>=11 /\ (Mode#"MergeChunk" \/ trial#13))
                 \/ (Mode="OneSide" /\ trial=7)
                 \/ (Mode="IgnoreClean" /\ trial=10))
  /\ UNCHANGED <<train,permissions,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,eviction,exact,head,used,leftFirst,rightFirst>>
\* An eviction is replayed only if it was committed. Now the base and
\* candidate have both lost their bytes. The two Tree entries remain.
ReplayEdit ==
  /\ phase=42 /\ phase'=43
  /\ eviction'=(accepted /\ trial>=10 /\ (Mode#"EmptyFallback" \/ trial#11))
  /\ UNCHANGED <<train,permissions,high,leftLive,rightLive,rightView,expected,withheld,sameId,caller,exact,head,used,leftFirst,rightFirst,accepted>>
BothChanged == phase=42 /\ accepted => trial \notin 7..9
CleanRefused == phase=42 /\ trial=10 => ~accepted
ActualConflict == phase=42 /\ trial \in 11..17 => accepted
AfterErase == phase=43 => (eviction=accepted)
NoStableRollback == ~(phase=39 /\ trial=1 /\ ~archiveLive /\ ~parentLive)
NoFullInverse == ~(phase=39 /\ trial=5 /\ ~archiveLive /\ ~parentLive)
NoTipOverlap == ~(phase=39 /\ trial=6 /\ archiveLive /\ parentLive)
NoCleanRefusal == ~(phase=43 /\ trial=10 /\ ~eviction)
NoDoubleErase == ~(phase=43 /\ trial=11 /\ eviction)
NoChunkEviction == ~(phase=43 /\ trial=13 /\ eviction)
NoEarlierErase == ~(phase=43 /\ trial=17 /\ eviction)
ConstraintSet == phase \in {30,44} => constrained=(trial#0) /\ stopped=(phase=44)
ConstraintPersists == phase \in {31,46} => constrained=(trial#0) /\ ~stopped /\ ~leftLive
ConstraintBlocked == phase=32 => accepted=(trial=0) /\ leftLive=accepted
                     /\ high=(IF accepted THEN 2 ELSE 1) /\ constrained=(trial#0)
ExplicitReset == phase=33 => accepted /\ high=2 /\ ~constrained /\ leftLive
LandingReset == phase=45 => ~leftLive /\ ~constrained /\ ~stopped
EveryActor == phase=26 /\ denial \in {1,2} => ~accepted
LiveQueueRole == phase=26 /\ denial=3 => ~accepted
ProtectAllHeads == phase=35 => (accepted = (head=0))
FollowupParent == phase=36 => parentLive
DependencyScope == phase=37 => (parentLive = (trial \in {2,3,6}))
FullReleaseCut == phase \in {37,38,39} => ~releaseLive
FixedProjection == phase=39 => archiveLive=parentLive /\ metadataLive=parentLive
ErasureCut == phase=40 => ~accepted
NoPairStop == ~(phase=31 /\ trial=2 /\ constrained /\ ~stopped)
NoPairDenial == ~(phase=32 /\ trial=2 /\ cause=1 /\ ~accepted)
NoDependencyDenial == ~(phase=32 /\ trial=1 /\ cause=0 /\ ~accepted)
NoCombinedDenial == ~(phase=32 /\ trial=3 /\ cause=1 /\ ~accepted)
NoPlainReturn == ~(phase=32 /\ trial=0 /\ cause=1 /\ accepted)
NoSoloReset == ~(phase=33 /\ trial=1 /\ cause=0 /\ accepted /\ ~constrained)
NoLandingReset == ~(phase=45 /\ trial=3 /\ ~constrained)
NoParentDenial == ~(phase=26 /\ denial=1 /\ ~accepted)
NoLeafDenial == ~(phase=26 /\ denial=2 /\ ~accepted)
NoRoleLoss == ~(phase=26 /\ denial=3 /\ ~accepted)
NoMixedHead == ~(phase=35 /\ head=1 /\ ~accepted)
NoFollowup == ~(phase=36 /\ parentLive)
\* The live dependency and release projections can differ after a retraction.
NoCleanErase == ~(phase=39 /\ trial=2 /\ archiveLive /\ ~releaseLive)
NoForwardDependency == ~(phase=39 /\ trial=3 /\ archiveLive /\ ~releaseLive)
NoFullErase == ~(phase=39 /\ trial=4 /\ ~archiveLive)
NoEarlyReject == ~(phase=40 /\ ~accepted)
StopPersists == phase \in {19,20,21} => stopped /\ ~leftLive
NoImplicitGrant == phase=22 => ~accepted /\ ~leftLive /\ high=1
FreshCaller == phase=23 => leftLive /\ high=2 /\ ~stopped
CurrentConsent == phase=26 /\ accepted => callerLive
LiveDependency == phase=26 /\ accepted => parentLive
RepairedOnly == phase=29 /\ eviction => ~accepted
SequenceRead == phase=27 => ~accepted
SpentAtCut == phase=28 => ~accepted
CheckEveryBase == phase=29 /\ ~eviction => ~accepted
NoResumeStop == ~(phase=21 /\ head=1 /\ cause=3 /\ stopped)
NoDeniedAuto == ~(phase=22 /\ stopped /\ ~accepted)
NoCallerRetry == ~(phase=23 /\ high=2 /\ cause=1)
NoCredentialStop == ~(phase=26 /\ ~callerLive /\ ~accepted)
NoDependencyStop == ~(phase=26 /\ ~parentLive /\ ~accepted)
NoValidSolo == ~(phase=26 /\ high=2 /\ accepted)
NoRepairStop == ~(phase=29 /\ eviction /\ ~accepted)
NoConsumed == ~(phase=28 /\ ~accepted)
NoNeutral == ~(phase=27 /\ ~accepted)
NoStackStop == ~(phase=29 /\ ~eviction /\ ~accepted)
PairVisible == rightLive=rightView
CallerOnly == phase=3 => caller
LocalRemoval == (phase \in {3,7,8} => ~leftLive /\ rightLive)
             /\ (phase=4 => leftLive /\ ~rightLive)
FreshPair == phase=6 => high=2
ExactGroup == phase=9 => expected=2
PartnerSlots == phase=9 => withheld+1>=expected
OneLanding == phase=9 => sameId
Members == phase=9 => exact
ActiveRow == phase#12
CurrentHead == phase=9 => used=head
KeepAdmission == phase=10 => leftLive /\ high=1
Reserved == phase=11 /\ accepted => leftFirst=rightFirst
AncestorsReserved == phase=16 /\ accepted => leftFirst=rightFirst
NoAncestorGap == ~(phase=16 /\ leftFirst#rightFirst /\ ~accepted)
NoAncestorRetry == ~(phase=17 /\ leftLive /\ ~rightLive /\ high=4)
NoPartialPair == ~(phase=2 /\ expected=3)
NoGroupLanding == phase#9
NoRewithdraw == phase#8
NoEvictLeft == phase#7
NoLeftRemoval == phase#3
NoRightRemoval == phase#4
NoRequeue == phase#6
NoAdvancedLanding == ~(phase=9 /\ used=1)
NoExchange == ~(phase=11 /\ leftFirst#rightFirst /\ ~accepted)
Work == Sibling \/ ScopeChange \/ Pass \/ Expire \/ Fail \/ Evict \/ Race \/ Review \/ Commit \/ JoinPair \/ WithdrawLeft \/ ClearRight \/ EvictLeft \/ RestartPair \/ RequeueOne \/ WithdrawAgain \/ LandPair \/ AdvanceHead \/ AttemptRevoked \/ ObserveExchange \/ JoinStack \/ WithdrawRoot \/ ObserveDependency \/ ClearAncestor \/ RetryRoot \/ OpenSolo \/ StopSolo \/ RestackSolo \/ ResumeSolo \/ AttemptAuto \/ CallerReturns \/ RevokeCaller \/ RetractParent \/ DecideSolo \/ ObserveNeutral \/ ObserveConsumed \/ ObserveStack \/ DeclareConstraints \/ PublishAfterEntry \/ SoloAttempt \/ ExplicitSolo \/ LoseGrant \/ AbandonHead \/ FollowupChild \/ RetractRange \/ EraseLater \/ RebuildRange \/ ErasedAtCut \/ ObserveEdit \/ DecideEdit \/ ReplayEdit \/ ExitBeforeFix \/ LandAdmitted \/ ResumeAfterFix
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work) /\ WF_v(Fail) /\ WF_v(Evict) /\ WF_v(Expire) /\ WF_v(Review) /\ WF_v(Commit)
TypeOK == fails \in 0..2 /\ period \in 0..2 /\ veto \in 0..2
          /\ qualified \in 0..4 /\ phase \in 0..46 /\ cause \in 0..3 /\ high \in 0..4
          /\ trial \in 0..17 /\ denial \in 0..3
          /\ {constrained,archiveLive,metadataLive,releaseLive} \subseteq BOOLEAN
          /\ expected \in 0..3 /\ withheld \in 0..1 /\ head \in 0..1 /\ used \in 0..1
          /\ {stopped,callerLive,parentLive,leftLive,rightLive,rightView,sameId,caller,eviction,exact,leftFirst,rightFirst,accepted} \subseteq BOOLEAN
          /\ {tip,scope,queued,winner,other,approval,raced,blocked} \subseteq BOOLEAN
LaneEligible == tip => qualified=1
ChildBlocked == blocked = ~queued
NoSolo == ~(Done /\ qualified=0 /\ blocked)
NoProspective == ~(Done /\ qualified=3 /\ ~tip /\ blocked)
NoOverlap == ~(Done /\ qualified=4 /\ ~tip /\ blocked)
CurrentPeriod == fails=period
LiveVeto == veto=1 => fails=0
Atomic == winner=other
Reviewed == Committed => approval
HeadSafety == HeadLaw /\ (approval = ApprovedHead(LiveHeads, IF raced THEN 3 ELSE 1))
Explicit == ~queued => period=2
Finish == <>Done
NoTipChange == ~(tip /\ fails=2 /\ ~queued)
NoReview == ~(Done /\ raced)
NoVeto == ~(Done /\ scope /\ veto=2)
NoConflict == ~(raced /\ ~approval /\ ~queued)
===========================================================================
