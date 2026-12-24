---------------------------- MODULE QueueRestore ----------------------------
EXTENDS Naturals, Sequences
CONSTANT Mode
\* sys.queue_admissions for one Repository and two Branches. An Issue
\* can win before SQLite projects it. Restore may start from any cut.
\* The all-zero tuple denotes an empty transient QueueEntry.
VARIABLES phase, shard, high, assigned, active, cut, requests, retired, fired
v == <<phase,shard,high,assigned,active,cut,requests,retired,fired>>
Empty == <<0,0>>
Init ==
  /\ phase = "issued" /\ shard = <<1>> /\ high = 1 /\ assigned = <<1>>
  /\ active = <<1,1>> /\ cut = 0 /\ requests = 0 /\ retired = 0 /\ fired = FALSE
Win ==
  /\ phase = "issued" /\ phase' = "won"
  /\ shard' = Append(shard,2)
  /\ UNCHANGED <<high,assigned,active,cut,requests,retired,fired>>
Publish ==
  /\ phase = "won" /\ phase' = "published"
  /\ high' = 2 /\ assigned' = shard /\ active' = <<2,2>>
  /\ UNCHANGED <<shard,cut,requests,retired,fired>>
Restore ==
  /\ phase \in {"issued","won","published"} /\ phase' = "restoring"
  /\ cut' \in 0..high /\ retired' = Len(shard) /\ high' = cut'
  /\ assigned' = SubSeq(shard,1,cut')
  /\ active' = IF Mode = "Resurrect" THEN active ELSE Empty
  /\ UNCHANGED <<shard,requests,fired>>
Replay ==
  /\ phase = "restoring" /\ high < Len(shard)
  /\ high' = high+1 /\ assigned' = Append(assigned,shard[high+1])
  /\ UNCHANGED <<phase,shard,active,cut,requests,retired,fired>>
Serve ==
  /\ phase = "restoring" /\ (high = Len(shard) \/ Mode = "SkipSuffix")
  /\ phase' = "online"
  /\ assigned' = IF Mode = "LostLedger" THEN <<>> ELSE assigned
  /\ UNCHANGED <<high,shard,active,cut,requests,retired,fired>>
Retry ==
  /\ phase = "online" /\ phase' = "retried"
  /\ requests' = assigned[1]
  /\ active' = IF Mode = "Readmit" THEN <<1,requests'>> ELSE active
  /\ UNCHANGED <<shard,high,assigned,cut,retired,fired>>
Admit ==
  /\ phase = "retried" /\ phase' = "live"
  /\ high' = CASE Mode = "Reuse" -> retired
                [] Mode = "Zero" -> 0
                [] OTHER -> high+1
  /\ shard' = Append(shard,high') /\ assigned' = Append(assigned,high')
  /\ active' \in {<<1,high'>>,<<2,high'>>}
  /\ UNCHANGED <<cut,requests,retired,fired>>
OldReport ==
  /\ phase = "live" /\ phase' = "reported"
  /\ fired' = (active = <<1,1>> \/ (Mode = "IgnoreAdmission" /\ active[1]=1))
  /\ UNCHANGED <<shard,high,assigned,active,cut,requests,retired>>
Exhaust ==
  /\ phase = "reported" /\ phase' = "done"
  /\ high' = IF high<3 \/ Mode="Wrap" THEN high+1 ELSE high
  /\ shard' = IF high'=high THEN shard ELSE Append(shard,high')
  /\ assigned' = shard'
  /\ UNCHANGED <<active,cut,requests,retired,fired>>
Work == Win \/ Publish \/ Restore \/ Replay \/ Serve \/ Retry \/ Admit \/ OldReport \/ Exhaust
Next == Work \/ (phase = "done" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"issued","won","published","restoring","online","retried","live","reported","done"}
  /\ {high,retired,requests,cut} \subseteq 0..4 /\ fired \in BOOLEAN
  /\ active \in [1..2 -> 0..4] /\ shard \in Seq(0..4) /\ assigned \in Seq(0..4)
Complete == phase \in {"online","retried"} => high = retired /\ assigned = shard
EmptyQueue == phase \in {"restoring","online","retried"} => active = Empty
Fresh == phase \in {"live","reported","done"} => active[2] > retired /\ active[2] \in 1..3
Once == phase \in {"retried","live","reported","done"} => requests = 1
Bounded == high < 4
SafeDelivery == ~fired
Terminates == <>(phase = "done")
NoGap == ~(phase = "online" /\ retired=2 /\ cut=0 /\ high=2)
NoCut == ~(phase = "online" /\ retired=2 /\ cut=2)
NoOther == ~(phase = "done" /\ active = <<2,3>>)
NoSame == ~(phase = "done" /\ active = <<1,2>> /\ ~fired)
NoFull == ~(phase = "done" /\ high=3 /\ retired=2 /\ Len(shard)=3)
==============================================================================
