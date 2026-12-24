--------------------------- MODULE Supersession ---------------------------
EXTENDS Naturals
CONSTANT Mode
\* Offline maintenance with conservative extra pin arrivals. A retained cut on p needs L and X. X is optionally still a current
\* permanent root. Otherwise it represents a former retained output.
\* A late artifact pin on Y can arrive while ReplacePacks is in flight.
\* Fresh q holds the first build. Fresh r can cover a late rescue.
VARIABLES phase, currentX, replacement, journal, pending, local, bytes,
          rescued, result, restored
v == <<phase,currentX,replacement,journal,pending,local,bytes,rescued,result,restored>>
Members(k) == CASE k = "p" -> {"L","X","Y"} [] k = "q" -> replacement [] OTHER -> {"Y"}
Covered(packs) == UNION {Members(k) : k \in packs \cap bytes}
Init ==
  /\ phase = "mark" /\ currentX \in BOOLEAN /\ replacement = {}
  /\ journal = {"p"} /\ pending = {} /\ local = {"p"} /\ bytes = {"p"}
  /\ rescued = FALSE /\ result = "none" /\ restored = {}
Build ==
  /\ phase = "mark" /\ phase' = "sending"
  /\ replacement' = IF currentX \/ Mode # "CurrentOnly" THEN {"L","X"} ELSE {"L"}
  /\ pending' = {"q"} /\ bytes' = bytes \cup pending'
  /\ UNCHANGED <<currentX,journal,local,rescued,result,restored>>
Pin ==
  /\ phase \in {"sending","won"} /\ ~rescued /\ rescued' = TRUE
  /\ UNCHANGED <<phase,currentX,replacement,journal,pending,local,bytes,result,restored>>
Win ==
  /\ phase = "sending" /\ phase' = "won"
  /\ journal' = (journal \cup pending) \ {"p"}
  /\ UNCHANGED <<currentX,replacement,pending,local,bytes,rescued,result,restored>>
Companion ==
  /\ phase = "won" /\ rescued /\ phase' = "ready"
  /\ pending' = pending \cup {"r"} /\ bytes' = bytes \cup {"r"}
  /\ journal' = journal \cup {"r"}
  /\ UNCHANGED <<currentX,replacement,local,rescued,result,restored>>
Swap ==
  /\ (phase = "ready" \/ (phase = "won" /\ (~rescued \/ Mode = "NoRescue")))
  /\ phase' = "scrub" /\ result' = "swapped"
  /\ local' = pending /\ pending' = {}
  /\ UNCHANGED <<currentX,replacement,journal,bytes,rescued,restored>>
Interrupt ==
  /\ phase = "won" /\ phase' = "scrub"
  /\ result' \in (IF rescued THEN {"aborted","crashed"} ELSE {"crashed"})
  /\ pending' = {}
  /\ UNCHANGED <<currentX,replacement,journal,local,bytes,rescued,restored>>
Protected == {"p"} \cup local \cup pending \cup
  (IF Mode = "LocalPinsOnly" THEN {} ELSE journal)
Scrub ==
  /\ phase = "scrub" /\ phase' = "restore"
  /\ bytes' = IF Mode = "ClearOnAbort" /\ result = "aborted"
              THEN bytes \ {"q"} ELSE bytes \cap Protected
  /\ UNCHANGED <<currentX,replacement,journal,pending,local,rescued,result,restored>>
Install ==
  /\ phase = "restore" /\ phase' = "done"
  /\ restored' = IF Mode = "ReuseOriginal" THEN {"p"} ELSE journal
  /\ UNCHANGED <<currentX,replacement,journal,pending,local,bytes,rescued,result>>
Work == Build \/ Pin \/ Win \/ Companion \/ Swap \/ Interrupt \/ Scrub \/ Install
Next == Work \/ (phase = "done" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"mark","sending","won","ready","scrub","restore","done"}
  /\ {currentX,rescued} \subseteq BOOLEAN /\ replacement \subseteq {"L","X"}
  /\ {journal,pending,local,bytes,restored} \subseteq SUBSET {"p","q","r"}
  /\ result \in {"none","aborted","crashed","swapped"}
Custody == phase = "scrub" => journal \subseteq Protected
NoMissingJournal == journal \subseteq bytes
LiveAfterSwap == (result = "swapped" /\ rescued) => "Y" \in Covered(local)
CutClosure == phase = "done" => {"L","X"} \subseteq Covered(restored)
AfterRepack == phase = "done" => restored = journal
Restores == <>(phase = "done")
NoLateAbort == ~(phase = "done" /\ result = "aborted" /\ "q" \in bytes)
NoInterruption == ~(phase = "done" /\ result = "crashed" /\ ~currentX)
NoInstall == ~(phase = "done" /\ result = "swapped" /\ ~rescued)
NoSecondUpload == ~(phase = "done" /\ result = "swapped" /\ rescued /\ "r" \in restored)
==============================================================================
