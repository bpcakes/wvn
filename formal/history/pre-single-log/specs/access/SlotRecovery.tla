----------------------------- MODULE SlotRecovery -----------------------------
EXTENDS Naturals
CONSTANT Mode
\* UID 1 owns the old Slot. UID 2 is already retired and UID 3 is busy
\* in another Slot. The one available UID is 4. Positive audits are sound.
VARIABLES phase, per, restricted, stopped, spare, blocker, uid, retired, fence, hints, again, issued
v == <<phase,per,restricted,stopped,spare,blocker,uid,retired,fence,hints,again,issued>>
Init ==
  /\ phase=0
  /\ per \in BOOLEAN /\ restricted \in BOOLEAN /\ stopped \in BOOLEAN
  /\ spare \in 1..4 /\ blocker \in 0..4
  /\ uid=1 /\ retired=FALSE /\ fence=TRUE /\ hints=TRUE /\ again=FALSE /\ issued=FALSE
Boot ==
  /\ phase=0 /\ phase'=1 /\ fence'=(Mode="TrustBoot") /\ hints'=(Mode="StaleHints")
  /\ UNCHANGED <<per,restricted,stopped,spare,blocker,uid,retired,again,issued>>
Audit ==
  /\ phase=1 /\ phase'=2 /\ fence'=(stopped \/ uid=4)
  /\ UNCHANGED <<per,restricted,stopped,spare,blocker,uid,retired,hints,again,issued>>
CanRotate == (per \/ Mode="SharedUid") /\ (spare=4 \/ (Mode="Recycle" /\ spare=2) \/
              (Mode="Sibling" /\ spare=3) \/ (Mode="OldUid" /\ spare=1))
Prepare ==
  /\ phase=2
  /\ phase'=IF fence \/ CanRotate THEN 3 ELSE 4
  /\ uid'=IF ~fence /\ CanRotate THEN spare ELSE uid
  /\ retired'=IF ~fence /\ CanRotate THEN TRUE ELSE retired
  /\ fence'=(fence \/ CanRotate)
  /\ UNCHANGED <<per,restricted,stopped,spare,blocker,hints,again,issued>>
Interrupt ==
  /\ phase=3 /\ ~again /\ again'=TRUE /\ phase'=0
  /\ retired'=(retired /\ Mode # "LostRetirement")
  /\ UNCHANGED <<per,restricted,stopped,spare,blocker,uid,fence,hints,issued>>
Handoff ==
  /\ phase=3 /\ phase'=4
  /\ issued'=(fence /\ (~restricted \/ per \/ Mode="SharedRestricted") /\
       (blocker=0 \/ (blocker=1 /\ Mode="NoRecheck") \/ (blocker=2 /\ Mode="IgnoreRetained")
        \/ (blocker=3 /\ Mode="NoWalk") \/ (blocker=4 /\ Mode="NoEquality")))
  /\ fence'=~issued' /\ hints'=FALSE
  /\ UNCHANGED <<per,restricted,stopped,spare,blocker,uid,retired,again>>
Work == Boot \/ Audit \/ Prepare \/ Interrupt \/ Handoff
Next == Work \/ (phase=4 /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK == phase \in 0..4 /\ {per,restricted,stopped,retired,fence,hints,again,issued} \subseteq BOOLEAN
          /\ {spare,uid} \subseteq 1..4 /\ blocker \in 0..4
Reaudit == phase=1 => ~fence
Invalidated == phase=1 => ~hints
PerUid == retired => per
NewOwner == retired => uid # 1
NeverRetired == uid # 2
NoSibling == uid # 3
History == uid=4 => retired
Scope == issued /\ restricted => per
Authorized == issued => blocker # 1
Kept == issued => blocker # 2
Scan == issued => blocker # 3
Tree == issued => blocker # 4
Consumed == issued => ~fence /\ ~hints /\ (stopped \/ retired)
Finish == <>(phase=4)
NoFresh == ~(issued /\ restricted /\ retired /\ uid=4)
NoAudit == ~(issued /\ again /\ retired /\ ~stopped)
NoWorkstation == ~(issued /\ ~restricted /\ ~per)
NoMissingUid == ~(phase=4 /\ per /\ ~stopped /\ spare=2 /\ ~issued)
NoSurvivor == ~(phase=4 /\ ~per /\ ~stopped /\ ~issued)
NoDenied == ~(phase=4 /\ ~issued /\ blocker=2 /\ uid=4)
===============================================================================
