--------------------------- MODULE ScopeCompression ---------------------------
EXTENDS Naturals
CONSTANT Mode
\* A single proposed elision in a release_check interval. The reusable
\* passing Receipt has root 1, generation 1 and version 1. Independent
\* changes can invalidate it after the first observation.
Changes == {"stable","retired","configuration","generation","expired","signer","environment"}
VARIABLES strict, narrow, sameScope, relative, sameBase, change, phase, elided, evidence
fixed == <<strict,narrow,sameScope,relative,sameBase,change>>
v == <<fixed,phase,elided,evidence>>
Init ==
  /\ strict \in BOOLEAN /\ narrow \in BOOLEAN /\ sameScope \in BOOLEAN
  /\ relative \in BOOLEAN /\ sameBase \in BOOLEAN /\ change \in Changes
  /\ phase = "sample" /\ elided = FALSE /\ evidence = 0
Sample ==
  /\ phase = "sample" /\ phase' = "recheck"
  /\ UNCHANGED <<fixed,elided,evidence>>
Choose ==
  /\ phase = "recheck" /\ phase' = "done"
  /\ elided' = ((strict \/ Mode = "Permissive") /\ (narrow \/ Mode = "Whole")
     /\ (sameScope \/ Mode = "Digest") /\ (~relative \/ sameBase \/ Mode = "IgnoreBase")
     /\ (change = "stable" \/ Mode = change))
  /\ evidence' = IF elided' THEN 1 ELSE 2
  /\ UNCHANGED fixed
Work == Sample \/ Choose
Next == Work \/ (phase = "done" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ {strict,narrow,sameScope,relative,sameBase,elided} \subseteq BOOLEAN
  /\ change \in Changes /\ phase \in {"sample","recheck","done"} /\ evidence \in 0..2
Qualified == elided => strict /\ narrow /\ change \notin {"retired","configuration"}
Scope == elided => sameScope /\ (relative => sameBase)
Current == evidence = 1 => change \notin {"generation","expired","signer","environment"}
Complete == (phase = "done") = (evidence # 0) /\ (evidence = 1) = elided
Ends == <>(phase = "done")
NoDiff == ~(elided /\ relative)
NoIndependent == ~(elided /\ ~relative /\ ~sameBase)
NoRecheck == ~(evidence = 2 /\ change = "generation" /\ strict /\ narrow /\ sameScope /\ sameBase)
==============================================================================
