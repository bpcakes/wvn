--------------------------- MODULE ReleaseBisect ---------------------------
EXTENDS Naturals
CONSTANT Mode
VARIABLES results, phase, lo, hi, automatic, emit, selected, batch, candidates, drift, probes
v == <<results,phase,lo,hi,automatic,emit,selected,batch,candidates,drift,probes>>
Init ==
  /\ results \in [1..3 -> {"pass","fail","skip"}] /\ phase = "batch"
  /\ drift \in BOOLEAN /\ probes = 0
  /\ lo = 0 /\ hi = 4 /\ automatic \in BOOLEAN /\ emit = FALSE /\ selected = 0 /\ batch = 0 /\ candidates = {}
Test(i) == IF i = 0 THEN "pass" ELSE IF i = 4 THEN "fail" ELSE results[i]
Split ==
  /\ phase \in {"batch","inside"}
  /\ LET mid == (lo+hi) \div 2
         tested == IF Mode = "LandingGreen" /\ phase = "batch" THEN "pass" ELSE Test(mid)
         proceed == tested # "skip" \/ (Mode = "SkipUnknown" /\ phase = "inside")
     IN /\ lo' = IF proceed /\ tested = "pass" THEN mid ELSE lo
        /\ hi' = IF proceed /\ tested # "pass" THEN mid ELSE hi
        /\ phase' = IF ~proceed THEN "unknown"
                    ELSE IF phase = "batch" /\ Mode # "BatchTipOnly" THEN "inside"
                    ELSE "located"
        /\ batch' = IF phase = "batch" /\ proceed THEN hi' ELSE batch
  /\ probes'=IF Mode = "ForgetProbe" THEN probes ELSE probes+1
  /\ UNCHANGED <<results,automatic,emit,selected,candidates,drift>>
Report ==
  /\ phase \in {"located","unknown"} /\ phase' = "done"
  /\ emit' = (phase = "located" \/ Mode # "SilentAmbiguity")
  /\ candidates' = IF Mode = "OmitCandidate" /\ phase = "unknown" THEN {hi}
                    ELSE (lo+1)..hi
  /\ selected' = IF automatic /\ (~drift \/ Mode = "IgnorePolicy") /\ (phase = "located" \/ Mode = "GuessCause") THEN hi ELSE 0
  /\ UNCHANGED <<results,lo,hi,automatic,batch,drift,probes>>
Work == Split \/ Report
Next == Work \/ (phase = "done" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ candidates \subseteq 1..4
  /\ phase \in {"batch","inside","located","unknown","done"}
  /\ {lo,hi,selected,batch} \subseteq 0..4 /\ probes \in 0..2 /\ {automatic,emit,drift} \subseteq BOOLEAN
ReleaseEvidence == phase = "inside" => Test(lo) = "pass" /\ Test(hi) = "fail"
Sound == phase = "located" => Test(lo) = "pass" /\ Test(hi) = "fail"
Adjacent == phase = "located" => lo+1 = hi /\ hi <= batch /\ lo+2 >= batch
Qualified == selected > 0 => emit /\ automatic /\ selected = hi /\ hi = lo+1
Stable == selected > 0 => ~drift
Counted == probes = (IF phase="batch" THEN 0 ELSE IF phase="inside" \/ batch=0 THEN 1 ELSE 2)
Emitted == (phase = "done") = emit
Range == phase = "done" => candidates = (lo+1)..hi
Endpoints == emit => Test(lo) = "pass" /\ Test(hi) = "fail"
Ends == <>(phase = "done")
NoPolicyChange == ~(emit /\ automatic /\ drift /\ hi=lo+1 /\ selected=0)
NoFirst == ~(emit /\ selected = 1)
NoSecond == ~(emit /\ selected = 2)
NoLater == ~(emit /\ selected = 3 /\ Test(1) = "fail")
NoAmbiguous == ~(phase = "done" /\ automatic /\ emit /\ hi > lo+1 /\ selected = 0)
NoInsideSkip == ~(phase = "done" /\ candidates = {3,4} /\ Test(3) = "skip" /\ selected = 0)
NoTipSkip == ~(emit /\ candidates = 1..4 /\ Test(2) = "skip" /\ selected = 0)
NoBadTip == ~(phase = "inside" /\ Test(2) = "fail" /\ hi = 2)
NoRevert == ~(phase = "done" /\ selected = 4)
==============================================================================
