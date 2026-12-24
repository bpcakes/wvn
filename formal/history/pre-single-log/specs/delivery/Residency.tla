--------------------------- MODULE Residency ---------------------------
EXTENDS Naturals
CONSTANT Mode
\* Range 0 is Tail. Window Wi has index i+1. Canonical order reduces
\* equivalent permutations. At most one failure and one retry request.
VARIABLES phase, next, failed, cancelled, starts, readers, cool, joined
v == <<phase,next,failed,cancelled,starts,readers,cool,joined>>
Init ==
  /\ phase = "request" /\ next = 0 /\ failed = 9 /\ cancelled = FALSE
  /\ starts = 0 /\ readers = 2 /\ cool = FALSE /\ joined = FALSE
Start ==
  /\ phase = "request" /\ next < 9
  /\ phase' = "inFlight" /\ starts' = starts + 1
  /\ UNCHANGED <<next,failed,cancelled,readers,cool,joined>>
Join ==
  /\ phase = "inFlight" /\ readers = 2 /\ ~joined /\ joined' = TRUE
  /\ starts' = IF Mode = "DuplicateFlight" THEN starts+1 ELSE starts
  /\ UNCHANGED <<phase,next,failed,cancelled,readers,cool>>
Finish ==
  /\ phase = "inFlight"
  /\ failed' \in (IF failed = 9 THEN {next,9} ELSE {failed})
  /\ cancelled' \in (IF failed' = next THEN BOOLEAN ELSE {cancelled})
  /\ readers' = IF cancelled' /\ ~cancelled THEN readers-1 ELSE readers
  /\ next' = next + 1
  /\ phase' = IF next' = 9 \/ failed' = 0 THEN "repeat" ELSE "request"
  /\ UNCHANGED <<starts,cool,joined>>
Repeat ==
  /\ phase = "repeat" /\ phase' = "drain"
  /\ LET retry == (failed # 9 /\ Mode = "RetryFailed")
                  \/ (cancelled /\ Mode = "DropCancelled") \/ Mode = "ForgetTail"
     IN starts' = IF retry THEN starts+1 ELSE starts
  /\ UNCHANGED <<next,failed,cancelled,readers,cool,joined>>
Leave ==
  /\ phase = "drain" /\ readers > 0 /\ readers' = readers-1
  /\ UNCHANGED <<phase,next,failed,cancelled,starts,cool,joined>>
Cooldown ==
  /\ phase = "drain" /\ readers = 0 /\ ~cool /\ cool' = TRUE
  /\ UNCHANGED <<phase,next,failed,cancelled,starts,readers,joined>>
Clear ==
  /\ phase = "drain" /\ (cool \/ Mode = "EarlyEvict" \/ (Mode = "SkipBackoff" /\ readers = 0))
  /\ phase' = "closed"
  /\ UNCHANGED <<next,failed,cancelled,starts,readers,cool,joined>>
Work == Start \/ Join \/ Finish \/ Repeat \/ Leave \/ Cooldown \/ Clear
Next == Work \/ (phase = "closed" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"request","inFlight","repeat","drain","closed"}
  /\ {failed,next} \subseteq 0..9 /\ starts \in 0..10 /\ readers \in 0..2
  /\ {cool,joined,cancelled} \subseteq BOOLEAN
TypedRanges == (failed < 9 => failed < next) /\ (cancelled => failed < 9)
SingleFlight == phase = "inFlight" => starts = next+1
CallBound == starts <= 9
ClearedSafely == phase = "closed" => readers = 0 /\ cool
Completes == <>(phase = "closed")
NoCold == ~(phase = "closed" /\ starts = 9 /\ failed = 9 /\ joined)
NoTombstone == ~(phase = "closed" /\ starts = 9 /\ failed = 4 /\ ~cancelled)
NoCancel == ~(phase = "closed" /\ starts = 9 /\ cancelled /\ joined)
NoTailFailure == ~(phase = "closed" /\ starts = 1 /\ failed = 0)
==============================================================================
