--------------------------- MODULE WindowTrain ---------------------------
EXTENDS Naturals, Sequences
CONSTANT Mode
\* Each natural number identifies one Change and its sole proposed Revision.
VARIABLES phase, policy, revert, tip, k, queueEnd, pinned, frozen, changed, frames,
          flags, bases, crash, evidence, paused, rejected
v == <<phase,policy,revert,tip,k,queueEnd,pinned,frozen,changed,frames,flags,bases,crash,evidence,paused,rejected>>
Special == {policy,revert} \ {0}
Init ==
  /\ phase = "idle" /\ policy \in 0..4 /\ revert \in 0..4 /\ tip = 0 /\ k = 0
  /\ queueEnd = 0 /\ pinned = {} /\ frozen = {} /\ changed = {} /\ frames = <<>>
  /\ flags = {} /\ bases = <<>> /\ crash = FALSE /\ paused = FALSE /\ rejected = FALSE
  /\ evidence \in {"all","oldOnly","newOnly","sameDigest"}
IdleArrival ==
  /\ phase = "idle" /\ queueEnd' = 1 /\ k' = 1 /\ pinned' = {1}
  /\ phase' = "checks" /\ paused' = (Mode = "WaitIdle")
  /\ UNCHANGED <<policy,revert,tip,frozen,changed,frames,flags,bases,crash,evidence,rejected>>
Burst ==
  /\ phase = "checks" /\ queueEnd = 1 /\ queueEnd' = 4
  /\ UNCHANGED <<phase,policy,revert,tip,k,pinned,frozen,changed,frames,flags,bases,crash,evidence,paused,rejected>>
Start ==
  /\ phase = "next" /\ tip < queueEnd
  /\ LET room == queueEnd-tip
         solo == tip+1 \in Special
         two == tip+2 \in Special
     IN k' = IF Mode = "Mixed" THEN room
             ELSE IF solo \/ two THEN 1
             ELSE IF 4 \in Special /\ room = 3 THEN 2 ELSE room
  /\ phase' = "checks" /\ pinned' = IF Mode = "NoPin" THEN {} ELSE (tip+1)..(tip+k')
  /\ UNCHANGED <<policy,revert,tip,queueEnd,frozen,changed,frames,flags,bases,crash,evidence,paused,rejected>>
W == (tip+1)..(tip+k)
Invalidate ==
  /\ phase \in {"checks","reserved"} /\ changed = {}
  /\ \E i \in W : (i \notin frozen \/ Mode = "Unlock") /\ changed' = {i}
  /\ UNCHANGED <<phase,policy,revert,tip,k,queueEnd,pinned,frozen,frames,flags,bases,crash,evidence,paused,rejected>>
Eligible ==
  /\ changed = {} \/ Mode = "OldHeads"
  /\ tip = 0 \/ evidence = "all" \/ (Mode = "DigestOnly" /\ evidence = "sameDigest")
       \/ (Mode = "DeltaOnly" /\ evidence = "newOnly")
Reserve ==
  /\ phase = "checks" /\ queueEnd = 4
  /\ phase' = IF Eligible THEN "reserved" ELSE "done"
  /\ frozen' = IF Eligible THEN W ELSE {}
  /\ rejected' = ~Eligible
  /\ UNCHANGED <<policy,revert,tip,k,queueEnd,pinned,changed,frames,flags,bases,crash,evidence,paused>>
Win ==
  /\ phase = "reserved" /\ phase' = "won"
  /\ frames' = Append(frames, IF Mode = "SplitCommit" THEN {tip+1} ELSE W)
  /\ flags' = flags \cup (IF Mode = "TipEvery" THEN W ELSE {tip+k})
  /\ bases' = bases \o [j \in 1..k |-> IF Mode = "SkipParent" /\ j > 1 THEN tip ELSE tip+j-1]
  /\ UNCHANGED <<policy,revert,tip,k,queueEnd,pinned,frozen,changed,crash,evidence,paused,rejected>>
Crash ==
  /\ phase = "won" /\ ~crash /\ crash' = TRUE
  /\ phase' = IF Mode = "LoseOnCrash" THEN "done" ELSE "resume"
  /\ UNCHANGED <<policy,revert,tip,k,queueEnd,pinned,frozen,changed,frames,flags,bases,evidence,paused,rejected>>
Project ==
  /\ phase \in {"won","resume"} /\ tip' = tip+k /\ pinned' = {} /\ frozen' = {}
  /\ phase' = IF tip' = queueEnd THEN "done" ELSE "next"
  /\ UNCHANGED <<policy,revert,k,queueEnd,changed,frames,flags,bases,crash,evidence,paused,rejected>>
Work == IdleArrival \/ Burst \/ Start \/ Invalidate \/ Reserve \/ Win \/ Crash \/ Project
Next == Work \/ (phase = "done" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"idle","checks","next","reserved","won","resume","done"}
  /\ {policy,revert,tip,k,queueEnd} \subseteq 0..4 /\ Len(frames) \in 0..4
  /\ {pinned,frozen,changed,flags} \subseteq SUBSET (1..4)
  /\ {crash,paused,rejected} \subseteq BOOLEAN /\ evidence \in {"all","oldOnly","newOnly","sameDigest"}
Bounded == phase \in {"checks","reserved"} => k \in 1..3 /\ tip+k <= queueEnd
Immediate == ~paused /\ (phase = "checks" /\ tip = 0 => k = 1)
Boundary == phase = "checks" /\ W \cap Special # {} => k = 1
Speculative == phase = "checks" => pinned = W /\ Len(bases) = tip
Frozen == phase \in {"reserved","won","resume"} => frozen = W /\ changed \cap W = {}
Ordered == \A i \in DOMAIN bases : bases[i]+1 = i
OneFrame == phase = "won" => frames[Len(frames)] = W
TipMarker == phase = "won" => flags \cap W = {tip+k}
Restored == phase = "done" => tip = Len(bases)
Lineage == phase = "done" /\ frozen = {} => UNION {frames[i] : i \in DOMAIN frames} = 1..tip
Qualified == phase = "reserved" /\ tip > 0 => evidence # "sameDigest"
PolicyPair == phase = "reserved" /\ tip > 0 => evidence \notin {"oldOnly","newOnly"}
Settled == <>(phase = "done")
NoBurst == ~(tip = 4 /\ Len(frames) = 2)
NoQueue == ~(phase = "checks" /\ queueEnd = 4 /\ k = 1 /\ tip = 0)
NoPolicy == ~(tip = 4 /\ policy = 3 /\ Len(frames) = 4)
NoRecover == ~(tip = 4 /\ crash)
NoStopped == ~(phase = "done" /\ rejected /\ changed # {})
NoSolo == ~(tip = 4 /\ revert = 2 /\ Len(frames) = 3)
NoRejected == ~(phase = "done" /\ rejected /\ tip = 1 /\ evidence = "sameDigest")
==============================================================================
