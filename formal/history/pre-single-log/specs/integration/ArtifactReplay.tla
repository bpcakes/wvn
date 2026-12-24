--------------------------- MODULE ArtifactReplay ---------------------------
EXTENDS Naturals
CONSTANT Mode
\* Three post-Landing records. One retained SettleJob, one QualifyScope
\* and one PublishRelease name different outputs and a shared raw dictionary.
Keys == {"blob","manifest","chunk","dict","parity","build"}
At(i) == CASE i = 1 -> {"blob","manifest","chunk","dict"}
          [] i = 2 -> {"parity","dict"}
          [] OTHER -> {"build","chunk","dict"}
Needed(n) == UNION {At(i) : i \in 1..n}
Pins(n) == {<<i,b>> \in (1..n) \X Keys : b \in At(i)}
Recorded(i) ==
  CASE (i = 1 /\ Mode = "DropSettlement") \/ (i = 2 /\ Mode = "OmitParity") \/
       (i = 3 /\ Mode = "IdsOnly") -> {}
    [] Mode = "Shallow" -> At(i) \ {"chunk","dict"}
    [] OTHER -> At(i)
VARIABLES cut, issue, phase, cursor, catalog, pins, crash, writable
v == <<cut,issue,phase,cursor,catalog,pins,crash,writable>>
Init ==
  /\ cut \in 0..3 /\ issue \in {"clean","missing","chained","otherRepo","fence","corrupt"}
  /\ phase = "scan" /\ cursor = cut /\ catalog = Needed(cut)
  /\ pins = Pins(cut) /\ crash = FALSE /\ writable = FALSE
NextRecord ==
  /\ phase = "scan" /\ cursor < 3 /\ cursor' = cursor+1
  /\ catalog' = catalog \cup Recorded(cursor')
  /\ pins' = IF (cursor' < 3 /\ Mode = "NoReceiptPin") \/ (cursor' = 3 /\ Mode = "NoReleasePin")
              THEN pins ELSE pins \cup {<<cursor',b>> : b \in At(cursor')}
  /\ UNCHANGED <<cut,issue,phase,crash,writable>>
Interrupt ==
  /\ phase = "scan" /\ ~crash /\ cursor > cut
  /\ crash' = TRUE /\ cursor' = IF Mode = "KeepCursor" THEN cursor ELSE cut
  /\ pins' = Pins(cut) /\ catalog' = Needed(cut)
  /\ UNCHANGED <<cut,issue,phase,writable>>
Check ==
  /\ phase = "scan" /\ cursor = 3
  /\ phase' = IF (catalog = Keys /\ pins = Pins(3)) /\
       (issue = "clean" \/ (issue = "missing" /\ Mode = "TrustList") \/
        (issue = "chained" /\ Mode = "DepthOne") \/ (issue = "otherRepo" /\ Mode = "ForeignKey") \/
        (issue = "fence" /\ Mode = "IgnoreDelete") \/ (issue = "corrupt" /\ Mode = "TrustIndex"))
     THEN "staged" ELSE "offline"
  /\ UNCHANGED <<cut,issue,cursor,catalog,pins,crash,writable>>
Install ==
  /\ phase = "staged" /\ phase' = "live" /\ writable' = TRUE
  /\ UNCHANGED <<cut,issue,cursor,catalog,pins,crash>>
Done == phase \in {"live","offline"}
Work == NextRecord \/ Interrupt \/ Check \/ Install
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ cut \in 0..3 /\ cursor \in cut..3 /\ catalog \subseteq Keys /\ pins \subseteq Pins(3)
  /\ phase \in {"scan","staged","offline","live"} /\ {crash,writable} \subseteq BOOLEAN
Mapped == catalog = Needed(cursor)
Pinned == pins = Pins(cursor)
FilePresent == writable => issue # "missing"
DepthZero == writable => issue # "chained"
SameRepo == writable => issue # "otherRepo"
Clear == writable => issue # "fence"
Authentic == writable => issue # "corrupt"
Complete == writable => phase = "live" /\ catalog = Keys /\ pins = Pins(3)
Terminates == <>Done
NoAllNew == ~(writable /\ cut = 0 /\ crash)
NoPartial == ~(writable /\ cut = 2)
NoCurrent == ~(writable /\ cut = 3)
NoMissing == ~(phase = "offline" /\ issue = "missing")
NoDictionary == ~(phase = "offline" /\ issue = "chained" /\ crash)
NoLate == ~(writable /\ cut = 1 /\ crash)
==============================================================================
