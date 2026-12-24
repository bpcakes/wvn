----------------------------- MODULE OfflineWindow -----------------------------
EXTENDS Naturals
CONSTANT Mode
\* sharded MUT-GC-02. One additive SeedPack and a candidate singleton
\* replacement. A, C and H stand for a permanent root, an unexpired
\* cut and an expired-but-held cut. Evaluate COALESCE on the new epoch.
VARIABLES phase, block, built, active, allocated, won, old, bytes, outcome
v == <<phase,block,built,active,allocated,won,old,bytes,outcome>>
Blockers == {"none","traffic","actor","upload","landing","reader","quarantine","exhausted"}
Cuts == {"A","C","H"}
Init ==
  /\ phase="online" /\ block \in Blockers
  /\ built \in {Cuts,{"C","H"},{"A","H"},{"A","C"}}
  /\ active={"old"} /\ allocated=0 /\ won=FALSE /\ old=TRUE
  /\ bytes={"old"} /\ outcome="none"
Seed ==
  /\ phase="online" /\ phase'="check"
  /\ active'=IF Mode="RetireOnline" THEN {"seed"} ELSE active \cup {"seed"}
  /\ bytes'=bytes \cup {"seed"}
  /\ UNCHANGED <<block,built,allocated,won,old,outcome>>
Admit ==
  /\ phase="check"
  /\ phase'=IF block="none" \/ (Mode="IgnorePin" /\ block="reader")
                   \/ (Mode="IgnoreGuard" /\ block \notin {"reader","exhausted"})
                   \/ (Mode="Wrap" /\ block="exhausted") THEN "offline" ELSE "denied"
  /\ UNCHANGED <<block,built,active,allocated,won,old,bytes,outcome>>
Prepare ==
  /\ phase="offline" /\ phase'="checked" /\ bytes'=bytes \cup {"new"}
  /\ UNCHANGED <<block,built,active,allocated,won,old,outcome>>
Win ==
  /\ phase="checked"
  /\ phase'=IF (Cuts \subseteq built \/ Mode="CurrentOnly") /\ Mode # "OldFallback"
              THEN "won" ELSE "blocked"
  /\ won'=(phase'="won")
  /\ UNCHANGED <<block,built,active,allocated,old,bytes,outcome>>
Project ==
  /\ phase="won" /\ phase'="applied"
  /\ active'={"new"} /\ allocated'=1
  /\ UNCHANGED <<block,built,won,old,bytes,outcome>>
Crash ==
  /\ phase \in {"checked","won","applied"} /\ phase'="restart"
  /\ active'={"old","seed"} /\ allocated'=0
  /\ UNCHANGED <<block,built,won,old,bytes,outcome>>
Recover ==
  /\ phase="restart" /\ phase'="replayed"
  /\ active'=IF won /\ Mode # "WalOnly" THEN {"new"} ELSE active
  /\ allocated'=IF won THEN 1 ELSE 0
  /\ bytes'=IF won /\ Mode="ScrubPending" THEN bytes \ {"new"} ELSE bytes
  /\ UNCHANGED <<block,built,won,old,outcome>>
Collect ==
  /\ phase \in {"applied","replayed"} /\ phase'="done"
  /\ outcome'=IF phase="applied" THEN "normal" ELSE IF won THEN "replayed" ELSE "pre"
  /\ old'=(Mode # "DeleteHeld" \/ ~won)
  /\ bytes'=IF old' THEN bytes ELSE bytes \ {"old"}
  /\ UNCHANGED <<block,built,active,allocated,won>>
Final == phase \in {"done","blocked","denied"}
Work == Seed \/ Admit \/ Prepare \/ Win \/ Project \/ Crash \/ Recover \/ Collect
Next == Work \/ (Final /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"online","check","offline","checked","won","applied","restart","replayed",
                "done","blocked","denied"} /\ block \in Blockers
  /\ built \subseteq Cuts /\ allocated \in 0..1 /\ {won,old} \subseteq BOOLEAN
  /\ {active,bytes} \subseteq SUBSET {"old","new","seed"}
  /\ outcome \in {"normal","none","pre","replayed"}
Additive == phase="check" => {"old","seed"} \subseteq active
Quiescent == phase="offline" => block \notin {"traffic","actor","upload","landing","quarantine"}
Readers == phase="offline" => block # "reader"
Headroom == phase="offline" => block # "exhausted"
Closure == won => Cuts \subseteq built
ProgressGuard == phase="blocked" => built # Cuts
Replayed == phase="replayed" => (("new" \in active) = won)
Custody == active \subseteq bytes
Held == "old" \in bytes
Order == (allocated=1 => won) /\ (phase="done" => ((allocated=1) = won))
Completes == <>Final
NoOnline == ~(phase="denied" /\ block="traffic")
NoPin == ~(phase="denied" /\ block="reader")
NoCap == ~(phase="denied" /\ block="exhausted")
NoHold == ~(phase="blocked" /\ "H" \notin built)
NoEarlyCrash == ~(phase="done" /\ outcome="pre")
NoReplay == ~(phase="done" /\ outcome="replayed")
NoWin == ~(phase="done" /\ outcome="normal")
===============================================================================
