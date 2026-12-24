---------------------------- MODULE Coframe ----------------------------
EXTENDS Naturals
CONSTANT Mode
\* Two proposals at one fresh prefix. s = same scope (Repository,
\* sequence or Task), k = same key (signer or idempotency key),
\* a = same runner or actor. Distinct Claim event IDs and request hashes.
\* Safe uses global signer and Runner history, a durable actor and a per-entry index.
VARIABLES kind, s, k, a, phase, count, owners, ledger, received, replayed
v == <<kind,s,k,a,phase,count,owners,ledger,received,replayed>>
Init ==
  /\ kind \in {"enroll","issue","claim"} /\ s \in BOOLEAN /\ k \in BOOLEAN /\ a \in BOOLEAN
  /\ phase="check" /\ count=0 /\ owners=0 /\ ledger=0 /\ received=0 /\ replayed=FALSE
Enroll == kind="enroll"
LocalOnly == IF Enroll THEN ~(s /\ k) ELSE ~s
Fits ==
  IF Enroll THEN (~k \/ Mode="LocalSigner") /\ (~a \/ Mode="MissingRunner")
  ELSE ~(a /\ k) \/ (kind="issue" /\ Mode="ScopedSequence") \/ (kind="claim" /\ Mode="ClaimTaskOnly")
Put ==
  /\ phase="check" /\ phase'="stored"
  /\ count'=IF LocalOnly /\ Fits THEN 2 ELSE 1
  /\ UNCHANGED <<kind,s,k,a,owners,ledger,received,replayed>>
Crash ==
  /\ phase="stored" /\ phase'="restore"
  /\ UNCHANGED <<kind,s,k,a,count,owners,ledger,received,replayed>>
Project ==
  /\ phase \in {"stored","restore"} /\ phase'="current"
  /\ owners'=IF Mode="OmitActor" /\ ~Enroll /\ phase="restore" THEN 0 ELSE count
  /\ ledger'=IF Mode="OrdinalOnly" /\ kind="issue" THEN 1 ELSE count
  /\ replayed'=(phase="restore")
  /\ UNCHANGED <<kind,s,k,a,count,received>>
Retry ==
  /\ phase="current" /\ phase'="answered"
  /\ received'=IF Enroll THEN 0 ELSE IF owners=count THEN 1 ELSE 2
  /\ UNCHANGED <<kind,s,k,a,count,owners,ledger,replayed>>
Done == phase="answered"
Work == Put \/ Crash \/ Project \/ Retry
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"check","stored","restore","current","answered"}
  /\ kind \in {"enroll","issue","claim"} /\ {s,k,a,replayed} \subseteq BOOLEAN
  /\ {count,owners,ledger,received} \subseteq 0..2
Signer == Enroll /\ count=2 => ~k
Runner == Enroll /\ count=2 => ~a
SeqKey == kind="issue" /\ count=2 => ~(a /\ k)
ClaimKey == kind="claim" /\ count=2 => ~(a /\ k)
Lossless == Done => ledger=count
Once == Done /\ ~Enroll => received=1
Terminates == <>Done
NoEnrolled == ~(Done /\ Enroll /\ count=2 /\ replayed)
NoPair == ~(Done /\ kind="issue" /\ count=2 /\ k /\ ~a /\ replayed)
NoSingle == ~(Done /\ kind="issue" /\ count=1 /\ k /\ a /\ ~s)
NoClaim == ~(Done /\ kind="claim" /\ count=2 /\ replayed)
NoLocal == ~(Done /\ Enroll /\ ~s /\ ~a /\ k /\ count=1)
NoRunner == ~(Done /\ Enroll /\ ~k /\ a /\ count=1)
==============================================================================
