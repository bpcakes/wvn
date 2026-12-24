--------------------------- MODULE DecisionTime ---------------------------
EXTENDS Naturals
CONSTANT Mode
\* The required downstream Repository and Branch are fixed. Its ordinal
\* can advance with or without a BranchTip change. A local collision
\* requires a new sample. An uncontested PUT retains exactly that sample.
VARIABLES phase, clock, consumer, ordinal, cursor, chosen, seen, time,
          retried, expiry, settled, acceptable, committed, sample
v == <<phase,clock,consumer,ordinal,cursor,chosen,seen,time,retried,expiry,settled,acceptable,committed,sample>>
View == <<consumer,ordinal>>
Init ==
  /\ phase = "prepare" /\ clock = 100 /\ expiry \in {101,103} /\ settled \in {98,100}
  /\ consumer = 0 /\ ordinal = 0 /\ cursor = 0 /\ chosen = 0 /\ seen = <<0,0>> /\ time = 0
  /\ retried = FALSE /\ acceptable \in {0,1} /\ committed = <<0,0,0>> /\ sample = <<0,0,0>>
Reserve ==
  /\ phase = "prepare"
  /\ time' = IF Mode = "ReuseClock" /\ retried THEN time ELSE clock
  /\ seen' = IF Mode = "ReuseTip" /\ retried THEN seen ELSE View
  /\ chosen' = cursor /\ sample' = <<clock,consumer,ordinal>>
  /\ phase' = IF (time' - settled <= 2 \/ Mode = "OldReceipt")
                 /\ (time' < expiry \/ Mode = "ExpiredGrant")
                 /\ (seen'[1] <= acceptable \/ Mode = "StaleConsumer")
               THEN "pending" ELSE "stop"
  /\ UNCHANGED <<clock,consumer,ordinal,cursor,retried,expiry,settled,acceptable,committed>>
Tick ==
  /\ phase = "pending" /\ clock < 102 /\ clock' = clock+1
  /\ UNCHANGED <<phase,consumer,ordinal,cursor,chosen,seen,time,retried,expiry,settled,acceptable,committed,sample>>
Downstream ==
  /\ phase = "pending" /\ ordinal < 2 /\ ordinal' = ordinal+1
  /\ consumer' \in consumer..1
  /\ UNCHANGED <<phase,clock,cursor,chosen,seen,time,retried,expiry,settled,acceptable,committed,sample>>
Collision ==
  /\ phase = "pending" /\ cursor = 0 /\ cursor' = 1
  /\ UNCHANGED <<phase,clock,consumer,ordinal,chosen,seen,time,retried,expiry,settled,acceptable,committed,sample>>
Resolve ==
  /\ phase = "pending"
  /\ phase' = IF cursor = chosen \/ Mode = "BlindRetry" THEN "won" ELSE "prepare"
  /\ committed' = IF phase' = "won"
       THEN <<IF Mode = "Restamp" THEN clock ELSE time,seen[1],seen[2]>> ELSE committed
  /\ retried' = (retried \/ cursor # chosen)
  /\ UNCHANGED <<clock,consumer,ordinal,cursor,chosen,seen,time,expiry,settled,acceptable,sample>>
Work == Reserve \/ Tick \/ Downstream \/ Collision \/ Resolve
Done == phase \in {"won","stop"}
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"prepare","pending","won","stop"} /\ retried \in BOOLEAN
  /\ clock \in 100..102 /\ time \in {0,100,101,102} /\ settled \in {98,100} /\ expiry \in {101,103}
  /\ {consumer,cursor,chosen,acceptable} \subseteq 0..1 /\ ordinal \in 0..2
  /\ seen \in ((0..1) \X (0..2)) /\ {committed,sample} \subseteq ((0..102) \X (0..1) \X (0..2))
TimelyAtL1 == phase \in {"pending","won"} => time - settled <= 2
LiveAtL1 == phase \in {"pending","won"} => time < expiry
ConsumerAtL1 == phase \in {"pending","won"} => seen[1] <= acceptable
Captured == phase = "won" => cursor = chosen
Decision == phase = "won" => committed = <<time,seen[1],seen[2]>>
NewTime == time = sample[1]
NewTip == seen = <<sample[2],sample[3]>>
Resolved == <>Done
NoReceiptDelay == ~(phase = "won" /\ clock-settled > 2 /\ clock < expiry /\ ~retried)
NoGrantDelay == ~(phase = "won" /\ clock >= expiry /\ clock-settled <= 2 /\ ~retried)
NoConsumerDelay == ~(phase = "won" /\ consumer > acceptable /\ ~retried)
NoRefresh == ~(phase = "won" /\ retried /\ seen = <<1,2>> /\ time = 101)
NoRetryStop == ~(phase = "stop" /\ retried /\ seen[1] = 1)
NoStaleTime == ~(phase = "stop" /\ retried /\ clock >= expiry /\ time = clock)
==============================================================================
