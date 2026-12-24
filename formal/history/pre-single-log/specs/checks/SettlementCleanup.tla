----------------------- MODULE SettlementCleanup -----------------------
EXTENDS Naturals
CONSTANT Mode
\* sharded MUT-CHK-02..03, guarded reading of RFC 6.4. One pre-dispatched
\* job. Test a signed settlement, a tombstone, and every subset of
\* the two finalized fences plus termination confirmation. Replacement
\* after a crash can see only the projected record and effect decision.
VARIABLES phase, reported, same, proof, fences, deploy, effect, fresh,
          recorded, available, retry
v == <<phase,reported,same,proof,fences,deploy,effect,fresh,recorded,available,retry>>
Context == <<reported,same,proof,fences,deploy,effect,fresh>>
Init ==
  /\ phase=0 /\ reported \in {"failed","cancelled","never"}
  /\ same \in BOOLEAN /\ proof \in BOOLEAN /\ fences \in 0..7
  /\ deploy \in BOOLEAN /\ effect \in BOOLEAN /\ fresh \in BOOLEAN
  /\ recorded=FALSE /\ available=FALSE /\ retry=FALSE
\* For NeverStarted, proof means the local ledger committed first.
\* Otherwise it means verified terminal cleanup. Bits 1,2,4 are
\* RevokeSigner, FenceRunner and confirmed termination, respectively.
Append ==
  /\ phase=0 /\ phase'=1
  /\ recorded'=((same \/ Mode="DifferentOrigin")
       /\ (proof \/ (Mode="ExitAlone" /\ reported # "never") \/
                   (Mode="EarlyNever" /\ reported = "never") \/
           fences=7 \/ (Mode="SignerOnly" /\ fences=1) \/
                       (Mode="SkipConfirmation" /\ fences=3)))
  /\ UNCHANGED <<Context,available,retry>>
Reopen ==
  /\ phase=1 /\ phase'=2 /\ available'=(recorded /\ Mode # "LostRecord")
  /\ UNCHANGED <<Context,recorded,retry>>
Decide ==
  /\ phase=2 /\ phase'=3
  /\ retry'=((available \/ Mode="SkipLocal") /\ (fresh \/ Mode="SameAttempt")
          /\ (~deploy \/ effect \/ Mode="BypassTarget"))
  /\ UNCHANGED <<Context,recorded,available>>
Done == phase=3
Work == Append \/ Reopen \/ Decide
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK == phase \in 0..3 /\ reported \in {"failed","cancelled","never"} /\
          fences \in 0..7 /\ {same,proof,deploy,effect,fresh,recorded,available,retry} \subseteq BOOLEAN
Matching == recorded => same
Confirmed == recorded => proof \/ fences=7
Replayed == phase>=2 => available=recorded
StopFirst == retry => available
Current == retry => fresh
Separate == retry /\ deploy => effect
Exact == Done => retry=(same /\ (proof \/ fences=7) /\ fresh /\ (~deploy \/ effect))
Terminates == <>Done
NoExitHold == ~(Done /\ same /\ reported="failed" /\ ~proof /\ fences=0 /\ ~deploy /\ fresh /\ ~retry)
NoCancel == ~(retry /\ reported="cancelled" /\ proof /\ fences=0)
NoLedger == ~(retry /\ reported="never" /\ proof /\ fences=0)
NoFenced == ~(retry /\ ~proof /\ fences=7 /\ deploy)
NoTargetHold == ~(Done /\ available /\ deploy /\ ~effect /\ fresh /\ ~retry)
NoProjected == ~(phase=2 /\ available /\ ~proof)
=======================================================================
