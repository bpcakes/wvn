--------------------------- MODULE ProjectionCut ---------------------------
EXTENDS Naturals
CONSTANT Mode
Shards == {"control","a","b"}
Zero == [s \in Shards |-> 0]
Goal == [s \in Shards |-> IF s = "a" THEN 2 ELSE 1]
VARIABLES journal, applied, booked, copied, cursor, phase, tip, increments, keys
v == <<journal,applied,booked,copied,cursor,phase,tip,increments,keys>>
Packs(cut) == {"base"} \cup (IF cut["a"] > 0 THEN {"p"} ELSE {})
             \cup (IF cut["b"] > 0 THEN {"q"} ELSE {})
Init ==
  /\ journal = Zero /\ applied = Zero /\ booked = Zero /\ copied = Zero /\ cursor = Zero
  /\ phase = "open" /\ tip = 0 /\ increments = Zero /\ keys = {"base"}
Win(s) ==
  /\ journal[s] < Goal[s] /\ journal' = [journal EXCEPT ![s] = @ + 1]
  /\ UNCHANGED <<applied,booked,copied,cursor,phase,tip,increments,keys>>
Project(s) ==
  /\ phase \in {"open","pinned","sealed"} /\ applied[s] < journal[s]
  /\ applied' = [applied EXCEPT ![s] = @ + 1]
  /\ UNCHANGED <<journal,booked,copied,cursor,phase,tip,increments,keys>>
Book ==
  /\ phase = "open" /\ phase' = "pinned" /\ booked' = applied
  /\ cursor' = CASE Mode = "RemoteTip" -> journal [] Mode = "StartAtZero" -> Zero
                 [] Mode = "Scalar" -> [s \in Shards |-> applied["a"]]
                 [] OTHER -> applied
  /\ UNCHANGED <<journal,applied,copied,tip,increments,keys>>
Copy ==
  /\ phase = "pinned" /\ phase' = "sealed"
  /\ copied' = IF Mode = "FreshReader" THEN applied ELSE booked
  /\ UNCHANGED <<journal,applied,booked,cursor,tip,increments,keys>>
Recover ==
  /\ phase = "sealed" /\ journal = Goal /\ phase' = "replaying"
  /\ tip' = copied["a"] /\ keys' = Packs(copied)
  /\ increments' = IF Mode = "EarlyPrefix" THEN Zero ELSE copied
  /\ cursor' = IF Mode = "UseHeadAtRecovery" /\ copied["a"] = 0 THEN journal ELSE cursor
  /\ UNCHANGED <<journal,applied,booked,copied>>
Replay(s) ==
  /\ phase = "replaying" /\ cursor[s] < journal[s]
  /\ cursor' = [cursor EXCEPT ![s] = @ + 1]
  /\ tip' = IF s = "a" THEN cursor["a"]+1 ELSE tip
  /\ increments' = [increments EXCEPT ![s] = @ + 1]
  /\ keys' = IF Mode = "LoseKeys" THEN keys ELSE keys \cup (IF s = "a" THEN {"p"} ELSE IF s = "b" THEN {"q"} ELSE {})
  /\ UNCHANGED <<journal,applied,booked,copied,phase>>
Install ==
  /\ phase = "replaying" /\ cursor = journal /\ phase' = "installed"
  /\ UNCHANGED <<journal,applied,booked,copied,cursor,tip,increments,keys>>
Work == Book \/ Copy \/ Recover \/ Install \/ (\E s \in Shards : Win(s) \/ Project(s) \/ Replay(s))
Next == Work \/ (phase = "installed" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ {journal,applied,booked,copied,cursor,increments} \subseteq [Shards -> 0..4]
  /\ phase \in {"open","pinned","sealed","replaying","installed"}
  /\ tip \in 0..2 /\ keys \subseteq {"base","p","q"}
CutMatches == phase = "sealed" => copied = booked
NoSkippedPrefix == phase = "pinned" => \A s \in Shards : cursor[s] <= booked[s]
CompleteReplay == phase = "installed" => tip = 2
Once == phase = "installed" /\ tip = 2 => increments = Goal
ExactPacks == phase = "installed" /\ tip = 2 => keys = {"base","p","q"}
Installed == <>(phase = "installed")
NoProjectionLag == ~(phase = "pinned" /\ journal = Goal /\ booked = Zero /\ cursor = Zero)
NoBefore == ~(phase = "installed" /\ booked = Zero)
NoAfter == ~(phase = "installed" /\ booked = Goal)
NoSkew == ~(phase = "installed" /\ booked = [a |-> 1,b |-> 0,control |-> 1])
NoOverlap == ~(phase = "sealed" /\ copied # applied /\ cursor = copied)
==============================================================================
