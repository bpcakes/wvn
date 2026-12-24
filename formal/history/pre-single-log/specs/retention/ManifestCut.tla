----------------------------- MODULE ManifestCut -----------------------------
EXTENDS Naturals
CONSTANT Mode
\* A newer snapshot B covers a long-lived Pack absent from the older
\* cut A. The Pack is old enough for an orphan scrub. Retention for both
\* cuts remains live throughout. Both B uploads can be outstanding when
\* the local SQLite journal is lost. No inconsistent LIST is needed.
VARIABLES phase, db, manifest, seal, pinned, bytes, acknowledged, scanned
v == <<phase,db,manifest,seal,pinned,bytes,acknowledged,scanned>>
Init ==
    /\ phase = "normal" /\ db = FALSE /\ manifest = FALSE
    /\ seal = "idle" /\ pinned = TRUE /\ bytes = TRUE
    /\ acknowledged = FALSE /\ scanned = FALSE
UploadDB ==
    /\ ~db /\ db' = TRUE
    /\ UNCHANGED <<phase,manifest,seal,pinned,bytes,acknowledged,scanned>>
UploadManifest ==
    /\ ~manifest /\ manifest' = TRUE
    /\ UNCHANGED <<phase,db,seal,pinned,bytes,acknowledged,scanned>>

\* Candidate: the independent commit record and restore barrier contend
\* for the same ordinal. If the record won, recovery must replay it.
Propose ==
    /\ phase = "normal" /\ db /\ manifest /\ seal = "idle" /\ seal' = "sent"
    /\ UNCHANGED <<phase,db,manifest,pinned,bytes,acknowledged,scanned>>
Complete ==
    /\ seal = "sent"
    /\ seal' = IF phase \in {"scanned","ready"} /\ Mode # "NoBarrier"
               THEN "fenced" ELSE "confirmed"
    /\ UNCHANGED <<phase,db,manifest,pinned,bytes,acknowledged,scanned>>
Commit ==
    /\ phase = "normal" /\ seal = "confirmed" /\ ~acknowledged /\ acknowledged' = TRUE
    /\ UNCHANGED <<phase,db,manifest,seal,pinned,bytes,scanned>>

Recognized == CASE Mode = "EveryManifest" -> manifest
                [] Mode = "BothFiles" -> db /\ manifest
                [] OTHER -> seal = "confirmed"
RestoreA ==
    /\ phase = "normal" /\ phase' = "offline" /\ pinned' = FALSE
    /\ UNCHANGED <<db,manifest,seal,bytes,acknowledged,scanned>>
ScanAndFence ==
    /\ phase = "offline" /\ phase' = "scanned"
    /\ scanned' = (Recognized /\ Mode # "IgnoreSeal")
    /\ UNCHANGED <<db,manifest,seal,pinned,bytes,acknowledged>>
Reconcile ==
    /\ phase = "scanned" /\ phase' = "ready" /\ pinned' = scanned
    /\ UNCHANGED <<db,manifest,seal,bytes,acknowledged,scanned>>
Scrub ==
    /\ phase = "ready" /\ ~pinned /\ bytes /\ bytes' = FALSE
    /\ UNCHANGED <<phase,db,manifest,seal,pinned,acknowledged,scanned>>

Work == RestoreA \/ ScanAndFence \/ Reconcile
Next == Work \/ UploadDB \/ UploadManifest \/ Propose \/ Complete \/ Commit \/ Scrub
        \/ (phase = "ready" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
    /\ phase \in {"normal","offline","scanned","ready"}
    /\ seal \in {"idle","sent","confirmed","fenced"}
    /\ {db,manifest,pinned,bytes,acknowledged,scanned} \subseteq BOOLEAN
CompleteFiles == (phase = "ready" /\ scanned) => (db /\ manifest)
NoMissingPack == (phase = "ready" /\ Recognized) => bytes
CommittedPinned == (phase = "ready" /\ (acknowledged \/ seal = "confirmed")) => pinned
Finishes == <>(phase = "ready")
NoRestoredB == ~(phase = "ready" /\ pinned /\ acknowledged)
NoLateSeal == ~(phase = "ready" /\ seal = "fenced" /\ ~bytes)
NoStagedOnly == ~(phase = "ready" /\ manifest /\ db /\ ~bytes /\ seal = "idle")
NoUnacknowledged == ~(phase = "ready" /\ seal = "confirmed" /\ pinned /\ ~acknowledged)
=============================================================================
