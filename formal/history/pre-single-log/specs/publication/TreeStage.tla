--------------------------- MODULE TreeStage ---------------------------
EXTENDS Naturals
CONSTANT Mode
\* The candidate has one byte reference, possibly an LFS pointer or a
\* Conflict side. Physical membership alone grants no permission.
VARIABLES phase, ref, origin, reserved, sent, blocked, lost, committed, changed
v == <<phase,ref,origin,reserved,sent,blocked,lost,committed,changed>>
Keys == {"tree","data"}
Needed == IF origin = "supplied" THEN Keys ELSE {"tree"}
Init ==
  /\ phase = "prepare" /\ ref \in {"file","pointer","side"}
  /\ origin \in {"supplied","readable","hidden","foreign","draft"}
  /\ blocked \in SUBSET Keys /\ reserved = {} /\ sent = {}
  /\ lost = FALSE /\ committed = FALSE /\ changed = FALSE
Authorized ==
  \/ origin = "supplied"
  \/ (origin = "readable" /\ ~lost)
  \/ (ref = "pointer" /\ Mode = "SkipPointer")
  \/ (ref = "side" /\ Mode = "SkipSide")
  \/ (origin = "foreign" /\ Mode = "CrossRepo")
  \/ (origin = "draft" /\ Mode = "Unpublished")
  \/ (origin = "hidden" /\ Mode = "ActiveOnly")
Prepare ==
  /\ phase = "prepare"
  /\ phase' = IF Authorized THEN "reserve" ELSE "done"
  /\ UNCHANGED <<ref,origin,reserved,sent,blocked,lost,committed,changed>>
Reserve ==
  /\ phase = "reserve"
  /\ LET enabled == blocked \cap Needed = {} \/ Mode = "IgnoreDeleting"
     IN /\ reserved' = IF ~enabled THEN {} ELSE IF Mode = "DataOnly" THEN Needed \ {"tree"} ELSE Needed
        /\ phase' = IF enabled THEN "write" ELSE "done"
  /\ UNCHANGED <<ref,origin,sent,blocked,lost,committed,changed>>
Put(k) ==
  /\ phase = "write" /\ k \in Needed \ sent /\ sent' = sent \cup {k}
  /\ phase' = IF sent' = Needed THEN "publish" ELSE phase
  /\ UNCHANGED <<ref,origin,reserved,blocked,lost,committed,changed>>
ChangeRights ==
  /\ phase \in {"reserve","write","publish"} /\ ~lost /\ lost' = TRUE
  /\ UNCHANGED <<phase,ref,origin,reserved,sent,blocked,committed,changed>>
Expire ==
  /\ phase = "publish" /\ ~changed /\ changed' = TRUE
  /\ reserved' = reserved \ {"tree"}
  /\ UNCHANGED <<phase,ref,origin,sent,blocked,lost,committed>>
Publish ==
  /\ phase = "publish" /\ phase' = "done"
  /\ committed' = ((Authorized \/ Mode = "NoRecheck") /\
        (reserved = Needed \/ Mode = "MissingRow") /\ blocked \cap Needed = {})
  /\ UNCHANGED <<ref,origin,reserved,sent,blocked,lost,changed>>
Work == Prepare \/ Reserve \/ (\E k \in Keys : Put(k)) \/ ChangeRights \/ Expire \/ Publish
Next == Work \/ (phase = "done" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"prepare","reserve","write","publish","done"}
  /\ {sent,reserved,blocked} \subseteq SUBSET Keys /\ {changed,lost,committed} \subseteq BOOLEAN
BeforePut == ~changed => sent \subseteq reserved
Fenced == blocked \cap reserved = {}
Custody == committed => sent = Needed /\ reserved = sent
Readable == committed => origin = "supplied" \/ (origin = "readable" /\ ~lost)
Completes == <>(phase = "done")
NoTreeOnly == ~(committed /\ origin = "readable" /\ sent = {"tree"} /\ ref = "file")
NoSupplied == ~(committed /\ ref = "side" /\ origin = "supplied" /\ lost)
NoPointer == ~(committed /\ ref = "pointer" /\ origin = "readable")
NoRevoked == ~(phase = "done" /\ lost /\ origin = "readable" /\ sent = {"tree"} /\ ~committed)
NoLapsed == ~(phase = "done" /\ changed /\ ~committed)
NoDeny == ~(phase = "done" /\ origin = "hidden" /\ sent = {})
==============================================================================
