---------------------------- MODULE HostInstall ----------------------------
EXTENDS Naturals, Sequences
CONSTANT Mode
\* Staging and installation in one parent directory with old SQLite
\* handles closed. A rename is atomic. Until the directory flush, a
\* restart may observe either name. No traffic during any repair.
Steps == <<"Commit","Truncate","Close","Verify","FlushDB","FlushStageDir",
           "UnlinkWAL","UnlinkSHM","RenameDB","FlushLiveDir","WriteTemp",
           "FlushTemp","RenameMarker","FlushMarkerDir">>
Skip(s) ==
  \/ Mode = "NoTruncate" /\ s = "Truncate"
  \/ Mode = "NoVerify" /\ s = "Verify"
  \/ Mode = "NoDataFlush" /\ s = "FlushDB"
  \/ Mode = "NoStageFlush" /\ s = "FlushStageDir"
  \/ Mode = "Sidecar" /\ s = "UnlinkWAL"
  \/ Mode = "NoLiveFlush" /\ s = "FlushLiveDir"
  \/ Mode = "NoTempFlush" /\ s = "FlushTemp"
  \/ Mode = "NoMarkerFlush" /\ s = "FlushMarkerDir"
VARIABLES phase, pc, done, crash, live, marker, repaired
v == <<phase,pc,done,crash,live,marker,repaired>>
Init ==
  /\ phase = "install" /\ pc = 0 /\ done = {} /\ crash = 0
  /\ live = FALSE /\ marker = FALSE /\ repaired = FALSE
Advance ==
  /\ phase = "install" /\ pc < Len(Steps) /\ pc' = pc+1
  /\ LET s == Steps[pc'] IN
       /\ done' = IF Skip(s) THEN done ELSE done \cup {s}
       /\ live' = (live \/ s = "RenameDB")
       /\ marker' = (marker \/ s = "RenameMarker")
  /\ UNCHANGED <<phase,crash,repaired>>
Names(rename,flush) ==
  IF flush \in done THEN {TRUE} ELSE IF rename \in done THEN BOOLEAN ELSE {FALSE}
Restart ==
  /\ phase = "install" /\ pc > 0 /\ crash = 0 /\ crash' = pc /\ phase' = "check"
  /\ live' \in Names("RenameDB","FlushLiveDir")
  /\ marker' \in Names("RenameMarker","FlushMarkerDir")
  /\ UNCHANGED <<pc,done,repaired>>
Finish ==
  /\ phase = "install" /\ pc = Len(Steps) /\ phase' = "check"
  /\ UNCHANGED <<pc,done,crash,live,marker,repaired>>
Reopen ==
  /\ phase = "check" /\ (IF Mode = "Pair" THEN live = marker ELSE live /\ marker)
  /\ phase' = "ready"
  /\ UNCHANGED <<pc,done,crash,live,marker,repaired>>
Restage ==
  /\ phase = "check" /\ (~live \/ ~marker) /\ phase' = "install"
  /\ pc' = 0 /\ done' = {} /\ repaired' = TRUE /\ live' = FALSE /\ marker' = FALSE
  /\ UNCHANGED crash
Work == Advance \/ Restart \/ Finish \/ Reopen \/ Restage
Next == Work \/ (phase = "ready" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"install","check","ready"} /\ {crash,pc} \subseteq 0..Len(Steps)
  /\ done \subseteq {Steps[i] : i \in 1..Len(Steps)} /\ {repaired,live,marker} \subseteq BOOLEAN
Standalone == "RenameDB" \in done =>
  {"Commit","Truncate","Close","Verify","FlushDB","FlushStageDir"} \subseteq done
Quiescent == "RenameDB" \in done => {"UnlinkWAL","UnlinkSHM"} \subseteq done
DurableDB == "WriteTemp" \in done => "FlushLiveDir" \in done
DurableTemp == "RenameMarker" \in done => "FlushTemp" \in done
DurableMarker == pc = Len(Steps) => "FlushMarkerDir" \in done
Latest == phase = "ready" => live /\ marker
Ordered == marker => live
Terminates == <>(phase = "ready")
NoMixed == ~(phase = "check" /\ live /\ ~marker /\ crash = 10)
NoRepair == ~(phase = "ready" /\ repaired /\ crash = 9)
NoOldPair == ~(phase = "check" /\ ~live /\ ~marker /\ crash = 9)
NoMarkerWin == ~(phase = "ready" /\ ~repaired /\ crash = 13)
NoMarkerLoss == ~(phase = "ready" /\ repaired /\ crash = 13)
==============================================================================
