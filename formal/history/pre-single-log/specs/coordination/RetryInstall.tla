---------------------------- MODULE RetryInstall ----------------------------
EXTENDS Naturals
CONSTANT Mode
\* Two open revocations and two retries. The last permissible normal
\* control and Repository lengths leave exactly one final usable slot.
Limit == 16
ControlStart == 7
RepoStart == 10
Margin == 2
VARIABLES stage, c, r, pending, missing, paid, starts, barriers, finishes,
          original, generation, peak, ceiling, failed
v == <<stage,c,r,pending,missing,paid,starts,barriers,finishes,original,
       generation,peak,ceiling,failed>>
Init ==
  /\ stage = "scan" /\ c = ControlStart /\ r = RepoStart /\ pending = 2
  /\ original \in 0..2 /\ missing = original /\ paid = 0 /\ failed = 0
  /\ starts = 0 /\ barriers = 0 /\ finishes = 0
  /\ generation = 1 /\ peak \in {3,14,15} /\ ceiling \in {12,14,15}
NextGen == (IF Mode = "HeaderOnly" THEN generation ELSE peak)+1
BeginRestoreBarrier ==
  /\ stage = "scan" /\ c+2+pending < Limit /\ r+1+missing < Limit
  /\ (NextGen < Limit \/ Mode = "WideGeneration")
  /\ stage' = "sync" /\ starts' = starts+1 /\ c' = c+1
  /\ generation' = NextGen /\ peak' = NextGen
  /\ UNCHANGED <<r,pending,missing,paid,barriers,finishes,original,ceiling,failed>>
GenerationStop ==
  /\ stage = "scan" /\ NextGen >= Limit /\ Mode # "WideGeneration"
  /\ stage' = "blocked"
  /\ UNCHANGED <<c,r,pending,missing,paid,starts,barriers,finishes,original,
                 generation,peak,ceiling,failed>>
SyncControl ==
  /\ stage = "sync" /\ missing > 0
  /\ r' = r+1 /\ paid' = paid+1 /\ missing' = missing-1
  /\ UNCHANGED <<stage,c,pending,starts,barriers,finishes,original,generation,peak,ceiling,failed>>
RepoBarrier ==
  /\ stage = "sync" /\ (missing = 0 \/ Mode = "SkipPayment")
  /\ r' = r+1 /\ barriers' = barriers+1 /\ stage' = "settle"
  /\ UNCHANGED <<c,pending,missing,paid,starts,finishes,original,generation,peak,ceiling,failed>>
FinalizeRevoke ==
  /\ stage = "settle" /\ pending > 0 /\ pending' = pending-1 /\ c' = c+1
  /\ UNCHANGED <<stage,r,missing,paid,starts,barriers,finishes,original,generation,peak,ceiling,failed>>
FinalizeRestoreBarrier ==
  /\ stage = "settle" /\ (pending = 0 \/ Mode = "OpenAtSeal")
  /\ (ceiling+1 < Limit \/ Mode = "WideClock")
  /\ stage' = "sealed" /\ c' = c+1 /\ ceiling' = ceiling+1 /\ finishes' = finishes+1
  /\ UNCHANGED <<r,pending,missing,paid,starts,barriers,original,generation,peak,failed>>
ClockStop ==
  /\ stage = "settle" /\ pending = 0 /\ ceiling+1 >= Limit /\ Mode # "WideClock"
  /\ stage' = "blocked"
  /\ UNCHANGED <<c,r,pending,missing,paid,starts,barriers,finishes,original,
                 generation,peak,ceiling,failed>>
Crash ==
  /\ stage \in {"sync","settle","sealed"} /\ failed < Margin /\ failed' = failed+1
  /\ stage' = "scan" /\ missing' = IF Mode = "LosePrior" THEN original ELSE missing
  /\ c' = IF Mode = "ThirdControl" /\ stage = "sealed" THEN c+1 ELSE c
  /\ r' = IF Mode = "SecondFence" /\ stage = "sealed" THEN r+1 ELSE r
  /\ UNCHANGED <<pending,paid,starts,barriers,finishes,original,generation,peak,ceiling>>
Install ==
  /\ stage = "sealed" /\ stage' = "ready"
  /\ UNCHANGED <<c,r,pending,missing,paid,starts,barriers,finishes,original,
                 generation,peak,ceiling,failed>>
Done == stage \in {"ready","blocked"}
Work == BeginRestoreBarrier \/ GenerationStop \/ SyncControl \/ RepoBarrier \/
        FinalizeRevoke \/ FinalizeRestoreBarrier \/ ClockStop \/ Crash \/ Install
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ stage \in {"scan","sync","settle","sealed","ready","blocked"}
  /\ {c,r,generation,peak,ceiling} \subseteq 0..Limit /\ failed \in 0..Margin
  /\ {missing,original,pending,paid,starts,finishes,barriers} \subseteq 0..4
Charged == c+pending = ControlStart+2+starts+finishes
PerRepo == r = RepoStart+paid+barriers
NoRepeat == paid+missing = original
Paid == stage \in {"settle","sealed","ready"} => missing = 0
Closed == stage \in {"sealed","ready"} => pending = 0
GenFits == generation < Limit
ClockFits == ceiling < Limit
Fresh == starts > 0 => generation >= 3+starts
Room == c < Limit /\ r < Limit /\
        (stage = "scan" => c+2+pending < Limit /\ r+1+missing < Limit)
Terminates == <>Done
NoDouble == ~(stage = "ready" /\ failed = 2 /\ c = Limit-1 /\ r = Limit-1)
NoPartial == ~(stage = "scan" /\ pending = 1 /\ missing = 0)
NoInterrupted == ~(stage = "scan" /\ original = 2 /\ missing = 1)
NoGenerationStop == ~(stage = "blocked" /\ peak = Limit-1 /\ starts = 1)
NoClockStop == ~(stage = "blocked" /\ ceiling = Limit-1 /\ generation = 4)
NoInitialCredit == ~(stage = "ready" /\ r = RepoStart+1 /\ original = 0)
==============================================================================
