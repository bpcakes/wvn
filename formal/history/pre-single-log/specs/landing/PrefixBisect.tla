--------------------------- MODULE PrefixBisect ---------------------------
EXTENDS Naturals
CONSTANT Mode
\* P(0) is provisional until the zero-boundary check. P(4) failed.
VARIABLES pass, lo, hi, phase, actual, fresh, budget, outcome, child, grandchild, probes, retried, landed
v == <<pass,lo,hi,phase,actual,fresh,budget,outcome,child,grandchild,probes,retried,landed>>
Init ==
  /\ pass \in [1..3 -> BOOLEAN] /\ lo = 0 /\ hi = 4 /\ phase = "search"
  /\ actual \in {"pass","fail","infra","uncertain"} /\ fresh \in {"pass","fail","uncertain"}
  /\ budget \in 0..1 /\ outcome = "waiting" /\ child = "queued" /\ grandchild = "queued" /\ probes = 0 /\ retried = FALSE /\ landed = FALSE
P(i) == IF i = 0 THEN TRUE ELSE IF i = 4 THEN FALSE ELSE pass[i]
Split ==
  /\ phase = "search" /\ lo+1 < hi /\ probes' = probes+1
  /\ LET mid == (lo+hi) \div 2 IN
       IF P(mid) \/ Mode = "WrongHalf"
       THEN /\ lo' = mid /\ hi' = hi
       ELSE /\ hi' = mid /\ lo' = lo
  /\ UNCHANGED <<pass,phase,actual,fresh,budget,outcome,child,grandchild,retried,landed>>
Zero ==
  /\ phase = "search" /\ lo+1 = hi
  /\ LET stop == lo = 0 /\ fresh # "pass" /\ Mode # "AssumeBase"
     IN /\ phase' = IF stop THEN "done" ELSE "actual"
        /\ outcome' = IF stop THEN (IF fresh = "fail" THEN "broken" ELSE "wait") ELSE outcome
  /\ UNCHANGED <<pass,lo,hi,actual,fresh,budget,child,grandchild,probes,retried,landed>>
\* An old result can arrive after this Change has landed. Its queued
\* descendants must not be blocked by that late observation.
ReceiveLanding ==
  /\ phase = "actual" /\ actual = "fail" /\ budget = 0 /\ ~landed
  /\ landed' = TRUE
  /\ UNCHANGED <<pass,lo,hi,phase,actual,fresh,budget,outcome,child,grandchild,probes,retried>>
Observe ==
  /\ phase = "actual"
  /\ LET fail == actual = "fail" \/ (Mode = "OldFailure" /\ lo > 0 /\ actual = "pass") \/
                (actual \in {"infra","uncertain"} /\ Mode = "InfraAsFail")
         retry == fail /\ budget > 0 /\ Mode # "NoRetry"
     IN /\ phase' = IF retry THEN "retry" ELSE "done"
        /\ outcome' = IF landed /\ Mode # "LateReport" THEN "stale"
                      ELSE IF retry THEN "waiting"
                      ELSE IF fail THEN "evict"
                      ELSE IF actual = "pass" THEN "pass" ELSE "wait"
        /\ child' = IF outcome' = "evict" THEN (IF Mode = "StackRepair" THEN "repair" ELSE "blocked") ELSE child
        /\ grandchild' = IF outcome' = "evict" /\ Mode # "DirectOnly" THEN "blocked" ELSE grandchild
  /\ UNCHANGED <<pass,lo,hi,actual,fresh,budget,probes,retried,landed>>
Retry ==
  /\ phase = "retry" /\ actual' \in {"pass","fail","uncertain"}
  /\ retried' = TRUE /\ budget' = 0 /\ phase' = "actual"
  /\ UNCHANGED <<pass,lo,hi,fresh,outcome,child,grandchild,probes,landed>>
Work == Split \/ Zero \/ ReceiveLanding \/ Observe \/ Retry
Next == Work \/ (phase = "done" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ pass \in [1..3 -> BOOLEAN] /\ {retried,landed} \subseteq BOOLEAN /\ lo \in 0..3 /\ hi \in 1..4 /\ probes \in 0..2
  /\ phase \in {"search","actual","retry","done"} /\ actual \in {"pass","fail","infra","uncertain"}
  /\ fresh \in {"pass","fail","uncertain"} /\ budget \in 0..1
  /\ outcome \in {"waiting","pass","evict","wait","broken","stale"} /\ child \in {"queued","blocked","repair"}
  /\ grandchild \in {"queued","blocked"}
Bracket == lo < hi /\ P(lo) /\ ~P(hi)
Adjacent == phase # "search" => hi = lo+1
FreshBase == lo = 0 /\ phase \in {"actual","retry"} => fresh = "pass"
CurrentEntry == landed => outcome # "evict"
CurrentBase == outcome = "evict" => actual # "pass"
Determinate == outcome = "evict" => actual \notin {"infra","uncertain"}
Retries == outcome = "evict" => budget = 0
Blocked == outcome = "evict" => child = "blocked"
Transitive == outcome = "evict" => grandchild = "blocked"
NoSpill == outcome # "evict" => child = "queued" /\ grandchild = "queued"
Terminates == <>(phase = "done")
NoLaterBoundary == ~(outcome = "evict" /\ lo = 2 /\ ~P(1))
NoFirst == ~(outcome = "evict" /\ lo = 0 /\ fresh = "pass")
NoBroken == ~(outcome = "broken" /\ lo = 0)
NoFlake == ~(retried /\ outcome = "pass" /\ budget = 0)
NoUncertain == ~(outcome = "wait" /\ actual = "uncertain")
NoStack == ~(child = "blocked" /\ lo = 1)
NoGrandchild == ~(outcome = "evict" /\ grandchild = "blocked" /\ retried)
NoLate == ~(landed /\ retried /\ outcome = "stale" /\ child = "queued" /\ grandchild = "queued")
NoRelative == ~(lo > 0 /\ outcome = "pass" /\ ~P(hi))
==============================================================================
