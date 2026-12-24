----------------------------- MODULE RevertCommit -----------------------------
EXTENDS Naturals
CONSTANT Mode
Busy == 3
\* One Check admitted at generation zero on a shared narrow ScopeDigest.
\* A revert affects that digest and the reverted root. A verified result
\* can settle independently, including while wvnd is offline. All other
\* CheckSatisfied conditions are true. This is one decision after recovery.
\*
\* CommitLanding with Retract and a restore Barrier contend for one
\* ordinal. A local restart can close an unresolved slot with AbortLanding.
\* Both installation paths must replay the inverse and both increments.
VARIABLES phase, slot, pending, inverse, root, narrow, ack, how, winner, interrupted,
          oldBinding, afterRevert, accepted
v == <<phase,slot,pending,inverse,root,narrow,ack,how,winner,interrupted,oldBinding,afterRevert,accepted>>
Init ==
    /\ phase = "begin" /\ slot = "empty" /\ pending = FALSE
    /\ inverse = FALSE /\ root = 0 /\ narrow = 0 /\ ack = FALSE
    /\ how = "none" /\ winner = 0 /\ interrupted = "none"
    /\ oldBinding = Busy /\ afterRevert = FALSE /\ accepted = FALSE

Send ==
    /\ phase = "begin" /\ phase' = "waiting" /\ pending' = TRUE
    /\ ack' = (Mode = "ReplyOnSend")
    /\ UNCHANGED <<slot,inverse,root,narrow,how,winner,interrupted,oldBinding,afterRevert,accepted>>
Deliver ==
    /\ pending /\ pending' = FALSE
    /\ slot' = IF slot = "empty" \/ Mode = "LateWinner" THEN "revert" ELSE slot
    /\ UNCHANGED <<phase,inverse,root,narrow,ack,how,winner,interrupted,oldBinding,afterRevert,accepted>>
Project ==
    /\ phase = "waiting" /\ slot = "revert" /\ inverse' = TRUE
    /\ phase' = IF Mode = "SplitInverse" THEN "split" ELSE "durable"
    /\ root' = IF Mode = "SplitInverse" THEN 0 ELSE 1
    /\ narrow' = root'
    /\ UNCHANGED <<slot,pending,ack,how,winner,interrupted,oldBinding,afterRevert,accepted>>
Reply ==
    /\ phase = "durable" /\ phase' = "replied" /\ ack' = TRUE
    /\ UNCHANGED <<slot,pending,inverse,root,narrow,how,winner,interrupted,oldBinding,afterRevert,accepted>>

\* Interrupt once before delivery, after a lost reply, after projection
\* or after client acknowledgement. No further work is dispatched.
Interrupt ==
    /\ phase \in {"waiting","split","durable","replied"} /\ phase' = "offline"
    /\ interrupted' = phase
    /\ how' \in {"restart","restore"}
    /\ inverse' = (how' = "restart" /\ inverse)
    /\ root' = IF how' = "restart" THEN root ELSE 0
    /\ narrow' = IF how' = "restart" THEN narrow ELSE 0
    /\ UNCHANGED <<slot,pending,ack,winner,oldBinding,afterRevert,accepted>>
Fence ==
    /\ phase = "offline" /\ phase' = "fenced"
    /\ slot' = IF slot # "empty" THEN slot ELSE IF how = "restore" THEN "barrier" ELSE "abort"
    /\ winner' = IF slot = "revert" THEN 1 ELSE 0
    /\ UNCHANGED <<pending,inverse,root,narrow,ack,how,interrupted,oldBinding,afterRevert,accepted>>
Rebuild ==
    /\ phase = "fenced" /\ phase' = "ready"
    /\ inverse' = (winner = 1 /\ (IF how = "restart" THEN Mode # "LostInverse" ELSE Mode # "RestoreWithoutTip"))
    /\ LET omit == how = "restore" /\ ack /\ Mode = "LocalOnly"
           duplicate == how = "restart" /\ root = 1 /\ Mode = "IncrementAgain"
       IN /\ root' = IF omit \/ (how = "restore" /\ Mode = "SkipRoot") THEN 0 ELSE IF duplicate THEN 2 ELSE winner
          /\ narrow' = CASE how = "restore" /\ ack /\ Mode = "RootOnly" -> 0
                          [] how = "restore" /\ Mode = "RevokeOnDispatch" -> 1
                          [] how = "restore" /\ Mode = "SkipRoot" -> winner
                          [] OTHER -> root'
    /\ UNCHANGED <<slot,pending,ack,how,winner,interrupted,oldBinding,afterRevert,accepted>>

\* The signed generation comes from admission, never from settlement.
Settle ==
    /\ oldBinding = Busy /\ afterRevert' = (slot = "revert")
    /\ oldBinding' = IF Mode = "Restamp" /\ afterRevert' THEN 1 ELSE 0
    /\ UNCHANGED <<phase,slot,pending,inverse,root,narrow,ack,how,winner,interrupted,accepted>>
Test ==
    /\ phase = "ready" /\ oldBinding # Busy /\ phase' = "tested"
    /\ accepted' = (oldBinding = narrow)
    /\ UNCHANGED <<slot,pending,inverse,root,narrow,ack,how,winner,interrupted,oldBinding,afterRevert>>

End == phase = "tested" /\ ~pending
Work == Send \/ Project \/ Reply \/ Interrupt \/ Fence \/ Rebuild \/ Test
Next == Work \/ Deliver \/ Settle \/ (End /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work) /\ WF_v(Deliver) /\ WF_v(Settle)
TypeOK ==
    /\ phase \in {"begin","waiting","split","durable","replied","offline","fenced","ready","tested"}
    /\ interrupted \in {"none","waiting","split","durable","replied"}
    /\ slot \in {"empty","revert","barrier","abort"} /\ how \in {"none","restart","restore"}
    /\ {pending,inverse,ack,afterRevert,accepted} \subseteq BOOLEAN
    /\ {root,narrow} \subseteq 0..2 /\ winner \in 0..1 /\ oldBinding \in {0,1,Busy}
Together == phase \in {"split","durable","replied"} => (inverse /\ root = 1 /\ narrow = 1)
DurableAck == ack => slot = "revert"
FinalWinner == phase \in {"fenced","ready","tested"} => ((winner = 1) = (slot = "revert"))
RestartPair == (phase \in {"ready","tested"} /\ how = "restart") =>
    (inverse = (winner = 1) /\ root = winner /\ narrow = winner)
RestoredTip == (phase \in {"ready","tested"} /\ how = "restore") => (inverse = (winner = 1))
Eligibility == phase = "tested" => (root = winner /\ narrow = winner /\ (accepted = (winner = 0)))
Settles == <>End
NoLostReply == ~(End /\ how = "restart" /\ interrupted = "durable" /\ ~ack /\ inverse /\ narrow = 1 /\ ~accepted)
NoExternalOnly == ~(End /\ how = "restart" /\ interrupted = "waiting" /\ inverse /\ ~accepted)
NoCancelled == ~(End /\ how = "restore" /\ slot = "barrier" /\ accepted)
NoLateReceipt == ~(End /\ how = "restore" /\ ack /\ inverse /\ afterRevert /\ ~accepted)
NoEarlyReceipt == ~(End /\ how = "restore" /\ ack /\ inverse /\ ~afterRevert /\ ~accepted)
NoAcknowledgedRestart == ~(End /\ how = "restart" /\ ack /\ inverse /\ root = 1 /\ ~accepted)
=============================================================================
