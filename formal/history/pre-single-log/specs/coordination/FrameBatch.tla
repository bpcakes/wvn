--------------------------- MODULE FrameBatch ---------------------------
EXTENDS Naturals
CONSTANT Mode
Shards == {"a","b"}
Kinds == {"one","two","full","wide","zero","sync","foreign","clock"}
Count(k) == CASE k = "zero" -> 0 [] k = "full" -> 32 [] k = "wide" -> 33
              [] k = "one" -> 1 [] OTHER -> 2
VARIABLES phase, shard, kind, head, checked, rechecked, won, cursor, effects, crashed, again
v == <<phase,shard,kind,head,checked,rechecked,won,cursor,effects,crashed,again>>
Init ==
  /\ phase = "l1" /\ shard \in Shards /\ kind \in Kinds
  /\ head = [s \in Shards |-> 0] /\ checked = 0 /\ rechecked = FALSE
  /\ won = FALSE /\ cursor = 0 /\ effects = 0 /\ crashed = FALSE /\ again = FALSE
\* sync writes a signer fact the sibling CommitLanding reads.
Accept ==
  /\ (Count(kind) > 0 \/ Mode = "Empty") /\ (Count(kind) <= 32 \/ Mode = "Oversized")
  /\ (kind # "sync" \/ Mode = "IgnoreRead") /\ (kind # "foreign" \/ Mode = "Foreign")
  /\ (kind # "clock" \/ Mode = "ClockDrift")
L1 ==
  /\ phase = "l1" /\ phase' = IF Accept THEN "l2" ELSE "done"
  /\ checked' = head[shard] /\ cursor' = head[shard]
  /\ UNCHANGED <<shard,kind,head,rechecked,won,effects,crashed,again>>
External(s) ==
  /\ phase = "l2" /\ head[s] = 0 /\ head' = [head EXCEPT ![s] = 1]
  /\ UNCHANGED <<phase,shard,kind,checked,rechecked,won,cursor,effects,crashed,again>>
Retry ==
  /\ phase = "l2" /\ head[shard] # checked
  /\ checked' = head[shard] /\ cursor' = head[shard] /\ rechecked' = (Mode # "SkipCheck")
  /\ phase' = IF kind = "two" /\ Mode # "SkipCheck" THEN "done" ELSE "l2"
  /\ UNCHANGED <<shard,kind,head,won,effects,crashed,again>>
Win ==
  /\ phase = "l2" /\ (head[shard] = checked \/ Mode = "Stale")
  /\ phase' = "l3" /\ won' = TRUE /\ head' = [head EXCEPT ![shard] = @ + 1]
  /\ UNCHANGED <<shard,kind,checked,rechecked,cursor,effects,crashed,again>>
Crash ==
  /\ phase = "l3" /\ ~crashed /\ crashed' = TRUE
  /\ UNCHANGED <<phase,shard,kind,head,checked,rechecked,won,cursor,effects,again>>
Project ==
  /\ phase = "l3" /\ phase' = "done"
  /\ cursor' = cursor + (IF Mode = "CountEntries" THEN Count(kind) ELSE 1)
  /\ effects' = IF Mode = "HalfApply" THEN 1 ELSE Count(kind)
  /\ UNCHANGED <<shard,kind,head,checked,rechecked,won,crashed,again>>
Repeat ==
  /\ phase = "done" /\ won /\ ~again /\ again' = TRUE
  /\ effects' = IF Mode = "ReplayTwice" THEN effects+Count(kind) ELSE effects
  /\ UNCHANGED <<phase,shard,kind,head,checked,rechecked,won,cursor,crashed>>
Work == L1 \/ Retry \/ Win \/ Crash \/ Project \/ Repeat \/ (\E s \in Shards : External(s))
Next == Work \/ (phase = "done" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"l1","l2","l3","done"} /\ shard \in Shards /\ kind \in Kinds
  /\ {crashed,again,won,rechecked} \subseteq BOOLEAN /\ head \in [Shards -> 0..2]
  /\ {cursor,checked,effects} \subseteq 0..66
Prefix == won => head[shard] = checked+1
Bound == won => Count(kind) \in 1..32
Local == won => kind # "foreign"
Clock == won => kind # "clock"
Independent == won => kind # "sync"
EveryEntry == won /\ checked > 0 => rechecked /\ kind # "two"
Atomic == won /\ phase = "done" /\ ~again => cursor = head[shard] /\ effects = Count(kind)
ExactlyOnce == again => effects = Count(kind)
Ends == <>(phase = "done" /\ (~won \/ again))
NoMax == ~(again /\ effects = 32)
NoSolo == ~(again /\ effects = 1)
NoPair == ~(again /\ effects = 2)
NoBoth == ~(again /\ head["a"] > 0 /\ head["b"] > 0 /\ ~rechecked)
NoRetry == ~(again /\ rechecked)
NoLoss == ~(phase = "done" /\ ~won /\ rechecked /\ kind = "two")
NoRestart == ~(again /\ crashed)
==============================================================================
