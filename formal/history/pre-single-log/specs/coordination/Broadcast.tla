--------------------------- MODULE Broadcast ---------------------------
EXTENDS Naturals
CONSTANT Mode
Repos == {"a","b"}
VARIABLES roster, phase, synced, projected, staged, sent, landed, refused,
          before, crashed, service, birth, atBegin
v == <<roster,phase,synced,projected,staged,sent,landed,refused,
       before,crashed,service,birth,atBegin>>
Init ==
  /\ roster = {"a"} /\ phase = "idle" /\ synced = {} /\ projected = {}
  /\ staged = {} /\ sent = {} /\ landed = {} /\ refused = {} /\ before = {}
  /\ crashed = FALSE /\ service = TRUE /\ birth = "none" /\ atBegin = {}
Final == phase = "ack"
Seen == synced \cup (IF birth = "ack" /\ Mode # "NoInherit" THEN {"b"} ELSE {})
New ==
  /\ "b" \notin roster /\ roster' = Repos /\ birth' = phase
  /\ UNCHANGED <<phase,synced,projected,staged,sent,landed,refused,before,crashed,service,atBegin>>
Begin ==
  /\ phase = "idle" /\ phase' = "open" /\ atBegin' = roster
  /\ UNCHANGED <<roster,synced,projected,staged,sent,landed,refused,before,crashed,service,birth>>
\* Each conditional win occupies the next ordinal on one shard. A pending
\* L1 for that shard observed the previous length and must now collide.
Sync(r) ==
  /\ phase = "open" /\ r \in roster \ synced /\ synced' = synced \cup {r}
  /\ UNCHANGED <<roster,phase,projected,staged,sent,landed,refused,before,crashed,service,birth,atBegin>>
Apply(r) ==
  /\ r \in synced \ projected /\ projected' = projected \cup {r}
  /\ UNCHANGED <<roster,phase,synced,staged,sent,landed,refused,before,crashed,service,birth,atBegin>>
Finalize ==
  /\ phase = "open"
  /\ CASE Mode = "FrozenAtBegin" -> atBegin \subseteq projected
       [] Mode = "AckOnWin" -> roster \subseteq synced
       [] OTHER -> roster \subseteq projected
  /\ phase' = "ack" /\ service' = TRUE
  /\ UNCHANGED <<roster,synced,projected,staged,sent,landed,refused,before,crashed,birth,atBegin>>
Reserve(r) ==
  /\ service /\ r \in (IF Mode = "NoCreate" THEN Repos ELSE roster)
  /\ r \notin (staged \cup projected \cup landed \cup refused)
  /\ ~(birth = "ack" /\ r = "b" /\ Mode # "NoInherit")
  /\ staged' = staged \cup {r}
  /\ UNCHANGED <<roster,phase,synced,projected,sent,landed,refused,before,crashed,service,birth,atBegin>>
Deliver(r) ==
  /\ r \in staged \ sent /\ sent' = sent \cup {r}
  /\ LET wins == r \notin Seen \/ Mode = "ChooseLateSlot"
     IN /\ landed' = IF wins THEN landed \cup {r} ELSE landed
        /\ refused' = IF wins THEN refused ELSE refused \cup {r}
        /\ before' = IF wins /\ r \notin Seen /\ ~Final THEN before \cup {r} ELSE before
  /\ UNCHANGED <<roster,phase,synced,projected,staged,crashed,service,birth,atBegin>>
Crash ==
  /\ phase = "open" /\ ~crashed /\ crashed' = TRUE /\ service' = (Mode = "ForgetOnRestart")
  /\ UNCHANGED <<roster,phase,synced,projected,staged,sent,landed,refused,before,birth,atBegin>>
Done == Final /\ roster = Repos /\ staged = sent
Work == Begin \/ New \/ Finalize \/ Crash \/
        (\E r \in Repos : Sync(r) \/ Apply(r) \/ Reserve(r) \/ Deliver(r))
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ {roster,synced,projected,staged,sent,landed,refused,before,atBegin} \subseteq SUBSET Repos
  /\ phase \in {"idle","open","ack"} /\ birth \in {"none","idle","open","ack"}
  /\ {crashed,service} \subseteq BOOLEAN
ClosedRoster == staged \subseteq roster
AllAtAck == Final => (roster \ (IF birth = "ack" THEN {"b"} ELSE {})) \subseteq synced
DurableSync == Final => synced \subseteq projected
Inherited == birth = "ack" => "b" \in Seen
NoLateUse == landed = before
NoEarlyServe == crashed /\ ~Final => ~service
Completes == <>Done
NoCollision == ~(Done /\ "a" \in refused)
NoBefore == ~(Done /\ landed = Repos)
NoLateCreate == ~(Done /\ birth = "ack")
NoRecovered == ~(Done /\ crashed /\ service /\ projected = Repos)
NoMiddleCreate == ~(Done /\ birth = "open" /\ projected = Repos)
==============================================================================
