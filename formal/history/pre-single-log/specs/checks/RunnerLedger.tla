--------------------------- MODULE RunnerLedger --------------------------
EXTENDS Naturals
CONSTANT Mode
\* sharded WIRE-CHK-03 and sharded MUT-CHK-03. Race a delayed lease against
\* RecoverJob on the same four-field ledger key. The attempt may be
\* cancelled after a durable NeverStarted, never before.
VARIABLES state, pending, launched, crashed, signedNever, finished, leaseSeen, replaced
v == <<state,pending,launched,crashed,signedNever,finished,leaseSeen,replaced>>
Init ==
  /\ state="empty" /\ pending=FALSE /\ launched=FALSE /\ crashed=FALSE
  /\ signedNever=FALSE /\ finished=FALSE /\ leaseSeen=FALSE /\ replaced=FALSE
Query ==
  /\ state="empty" /\ ~pending /\ pending'=TRUE
  /\ signedNever'=IF Mode="EarlyReply" THEN TRUE ELSE signedNever
  /\ UNCHANGED <<state,launched,crashed,finished,leaseSeen,replaced>>
Commit ==
  /\ pending /\ (state="empty" \/ Mode="StaleRead")
  /\ state'="never" /\ pending'=FALSE
  /\ UNCHANGED <<launched,crashed,signedNever,finished,leaseSeen,replaced>>
Reply ==
  /\ state="never" /\ ~signedNever /\ signedNever'=TRUE
  /\ UNCHANGED <<state,pending,launched,crashed,finished,leaseSeen,replaced>>
Offer ==
  /\ ~leaseSeen /\ leaseSeen'=TRUE
  /\ launched'=(state="empty" \/ Mode="LateLaunch")
  /\ state'=IF launched' /\ state="empty" THEN "running" ELSE state
  /\ pending'=(pending /\ Mode="StaleRead")
  /\ UNCHANGED <<crashed,signedNever,finished,replaced>>
Finish ==
  /\ state="running" /\ state'="settled" /\ finished'=TRUE
  /\ UNCHANGED <<pending,launched,crashed,signedNever,leaseSeen,replaced>>
Reboot ==
  /\ ~crashed /\ crashed'=TRUE /\ pending'=FALSE
  /\ state'=IF Mode="Volatile" /\ state="never" THEN "empty" ELSE state
  /\ UNCHANGED <<launched,signedNever,finished,leaseSeen,replaced>>
Replace ==
  /\ ~replaced /\ (signedNever \/ finished \/ (pending /\ Mode="Provisional"))
  /\ replaced'=TRUE
  /\ UNCHANGED <<state,pending,launched,crashed,signedNever,finished,leaseSeen>>
Done == replaced /\ crashed /\ leaseSeen
Work == Query \/ Commit \/ Reply \/ Offer \/ Finish \/ Reboot \/ Replace
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK == state \in {"empty","running","never","settled"} /\
          {pending,launched,crashed,signedNever,finished,leaseSeen,replaced} \subseteq BOOLEAN
BeforeReply == signedNever => state="never"
Exclusion == state="never" => ~launched
Pinned == launched => state # "empty"
Replacement == replaced => signedNever \/ finished
MutuallyExclusive == ~(finished /\ signedNever)
Terminates == <>Done
NoBlocked == ~(Done /\ signedNever /\ ~launched)
NoExecuted == ~(Done /\ finished /\ ~signedNever)
NoInterrupted == ~(crashed /\ state="never" /\ ~signedNever)
NoReply == ~(signedNever /\ ~leaseSeen)
NoStaleQuery == ~(pending /\ crashed)
==========================================================================
