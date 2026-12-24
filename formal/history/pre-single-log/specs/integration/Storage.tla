--------------------------- MODULE Storage ---------------------------
EXTENDS Naturals
CONSTANT Mode
Keys == {"p","q","r","t","z"}
Cut == {"p"}
Artifact == {"r","t"}
Contents(k) == CASE k = "p" -> {"old","base"} [] k = "q" -> {"tip"}
                 [] k = "z" -> {"tip","base"} [] k = "r" -> {"ipa"}
                 [] OTHER -> {"dictionary"}
Covered(xs) == UNION {Contents(k) : k \in xs}
VARIABLES phase, kind, swap, journal, bytes, deletes, corrupt, catalog, pins
v == <<phase,kind,swap,journal,bytes,deletes,corrupt,catalog,pins>>
Init ==
  /\ phase = "backup" /\ kind \in {"internal","external","none"} /\ swap \in BOOLEAN
  /\ journal = {} /\ bytes = Cut /\ deletes \in {{},{"p"},{"q"},{"t"}}
  /\ corrupt \in {{},{"q"},{"r"}} /\ catalog = {} /\ pins = {}
Land ==
  /\ phase = "backup" /\ phase' = "landed" /\ bytes' = bytes \cup {"q"}
  /\ journal' = IF Mode = "DropLanding" THEN {} ELSE {"q"}
  /\ UNCHANGED <<kind,swap,deletes,corrupt,catalog,pins>>
Publish ==
  /\ phase = "landed" /\ phase' = "published"
  /\ bytes' = IF kind = "internal" THEN bytes \cup Artifact ELSE bytes
  /\ journal' = IF kind = "internal" /\ Mode # "IdsOnly" THEN journal \cup Artifact ELSE journal
  /\ pins' = IF kind = "internal" /\ Mode # "LosePin" THEN Artifact ELSE {}
  /\ UNCHANGED <<kind,swap,deletes,corrupt,catalog>>
Offline ==
  /\ phase = "published" /\ phase' = "restore"
  /\ bytes' = IF swap THEN (bytes \ {"q"}) \cup {"z"} ELSE bytes
  /\ journal' = IF swap THEN (journal \ {"q"}) \cup {"z"} ELSE journal
  /\ UNCHANGED <<kind,swap,deletes,corrupt,catalog,pins>>
Replay ==
  /\ phase = "restore" /\ phase' = "check"
  /\ catalog' = journal \cup (IF Mode = "ForgetCut" THEN {} ELSE Cut)
  /\ UNCHANGED <<kind,swap,journal,bytes,deletes,corrupt,pins>>
Check ==
  /\ phase = "check"
  /\ phase' = IF (Mode = "IgnoreFence" \/ deletes \cap catalog = {}) /\
                  (Mode = "SkipClosure" \/ (corrupt \cap catalog = {} /\ catalog \subseteq bytes))
              THEN "live" ELSE "offline"
  /\ UNCHANGED <<kind,swap,journal,bytes,deletes,corrupt,catalog,pins>>
Done == phase \in {"offline","live"}
Work == Land \/ Publish \/ Offline \/ Replay \/ Check
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"backup","landed","published","restore","check","offline","live"}
  /\ kind \in {"internal","external","none"} /\ swap \in BOOLEAN
  /\ {journal,bytes,deletes,corrupt,catalog,pins} \subseteq SUBSET Keys
\* Check completeness independently of refusing a corrupt installation.
CutCoverage == phase = "check" => {"old","base"} \subseteq Covered(catalog)
LandingCoverage == phase = "check" => "tip" \in Covered(catalog)
ReleaseCoverage == phase = "check" /\ kind = "internal" =>
    {"ipa","dictionary"} \subseteq Covered(catalog)
Protected == phase \in {"published","restore","check","live"} /\ kind = "internal" => pins = Artifact
NoDeletion == phase = "live" => deletes \cap catalog = {}
Verified == phase = "live" => catalog \subseteq bytes \ corrupt
Finishes == <>Done
NoInternal == ~(phase = "live" /\ kind = "internal" /\ ~swap)
NoReplacement == ~(phase = "live" /\ kind = "internal" /\ swap /\ "q" \notin catalog)
NoExternal == ~(phase = "live" /\ kind = "external" /\ pins = {})
NoBlocked == ~(phase = "offline" /\ deletes = {"t"} /\ corrupt = {})
NoCorruption == ~(phase = "offline" /\ corrupt = {"q"} /\ deletes = {})
NoFallback == ~(phase = "live" /\ swap /\ "old" \notin Covered(journal))
==============================================================================
