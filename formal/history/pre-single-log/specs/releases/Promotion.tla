--------------------------- MODULE Promotion ---------------------------
EXTENDS Naturals
CONSTANT Mode
Keys == {1,2}
Cases == {"ok","wrong","tooSoon","role","branch","manual"}
VARIABLES topology, reason, phase, fixture, owner, active, versions, yanked, waited
v == <<topology,reason,phase,fixture,owner,active,versions,yanked,waited>>
Init ==
  /\ topology \in {"single","track","append"} /\ reason \in Cases /\ phase = "review"
  /\ fixture \in BOOLEAN /\ owner = {} /\ active = {1} /\ versions = <<1,0>>
  /\ yanked = FALSE /\ waited = FALSE
Pass ==
  CASE reason = "wrong" -> Mode = "OtherRelease"
    [] reason = "tooSoon" -> Mode = "ShortSoak"
    [] reason = "role" -> Mode = "IgnoreRole"
    [] reason = "branch" -> Mode = "IgnoreBranch"
    [] reason = "manual" -> Mode = "ManualAuto"
    [] OTHER -> TRUE
Review ==
  /\ phase = "review" /\ phase' = IF Pass THEN "drain" ELSE "refused"
  /\ UNCHANGED <<topology,reason,fixture,owner,active,versions,yanked,waited>>
Acquire(i) ==
  /\ phase = "drain" /\ owner = {} /\ owner' = {i}
  /\ UNCHANGED <<topology,reason,phase,fixture,active,versions,yanked,waited>>
Join ==
  /\ phase = "drain" /\ owner # {} /\ owner # Keys /\ Mode = "Overlap"
  /\ owner' = Keys
  /\ UNCHANGED <<topology,reason,phase,fixture,active,versions,yanked,waited>>
Expire ==
  /\ phase = "drain" /\ fixture /\ fixture' = FALSE /\ waited' = (owner # {})
  /\ UNCHANGED <<topology,reason,phase,owner,active,versions,yanked>>
Deploy ==
  /\ phase = "drain" /\ owner # {} /\ (~fixture \/ Mode = "Undrained")
  /\ phase' = "applying"
  /\ UNCHANGED <<topology,reason,fixture,owner,active,versions,yanked,waited>>
Activate ==
  /\ phase = "applying" /\ phase' = "active"
  /\ active' = CASE topology = "single" -> IF Mode = "NoSupersede" THEN Keys ELSE {2}
                  [] topology = "track" -> IF Mode = "DropTrack" THEN {2} ELSE Keys
                  [] OTHER -> active
  /\ versions' = IF topology = "append" THEN <<1,2>> ELSE versions
  /\ owner' = {}
  /\ UNCHANGED <<topology,reason,fixture,yanked,waited>>
Yank ==
  /\ phase = "active" /\ topology = "append" /\ ~yanked /\ yanked' = TRUE
  /\ versions' = IF Mode = "Overwrite" THEN <<2,2>> ELSE versions
  /\ UNCHANGED <<topology,reason,phase,fixture,owner,active,waited>>
Work == Review \/ (\E i \in Keys : Acquire(i)) \/ Join \/ Expire \/ Deploy \/ Activate \/ Yank
Done == phase = "refused" \/ (phase = "active" /\ (topology # "append" \/ yanked))
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ topology \in {"single","track","append"} /\ reason \in Cases
  /\ phase \in {"review","drain","applying","refused","active"}
  /\ {active,owner} \subseteq SUBSET Keys /\ {fixture,yanked,waited} \subseteq BOOLEAN
  /\ versions \in [1..2 -> 0..2]
Exclusive == owner # Keys
Drained == phase = "applying" => ~fixture /\ owner # {}
Prerequisites == phase = "drain" => reason # "wrong"
Soaked == phase = "drain" => reason # "tooSoon"
Reviewed == phase = "drain" => reason # "role"
Source == phase = "drain" => reason # "branch"
Requested == phase = "drain" => reason # "manual"
Permanent == topology = "append" /\ phase = "active" => versions = <<1,2>>
Single == topology = "single" /\ phase = "active" => active = {2}
Multi == topology = "track" /\ phase = "active" => active = Keys
Resolves == <>Done
NoPair == ~(phase = "active" /\ topology = "track" /\ active = Keys)
NoRoll == ~(phase = "applying" /\ owner = {2})
NoYank == ~(Done /\ yanked /\ versions = <<1,2>>)
NoSingle == ~(phase = "active" /\ active = {2})
NoDrain == ~(phase = "applying" /\ waited)
NoRefused == phase # "refused"
==============================================================================
