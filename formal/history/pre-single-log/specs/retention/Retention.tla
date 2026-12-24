----------------------------- MODULE Retention -----------------------------
EXTENDS Naturals
CONSTANT Mode
\* Snapshot A is already retained. Snapshot B can overlap publication,
\* metadata-only reuse of z, compaction, expiry and restart. Restore A may
\* predate B's pin rows. B can be selected before its retention deadline
\* and installed after it. An independent collector can run throughout.
Keys == {"p","q","r"}
Members == {"x","y","z"}
Contents(k) == CASE k = "p" -> {"x","z"} [] k = "q" -> {"y"} [] OTHER -> Members
Read(ks) == UNION {Contents(k) : k \in ks}
Term == {"committed","discarded"}
VARIABLES active, disk, live, published, swapped, phase, booked, image,
          cut, expired, pins, restored, up, crashed, reservedRoots, declared,
          dbUploaded, manifestUploaded, restoreB
v == <<active,disk,live,published,swapped,phase,booked,image,cut,expired,
       pins,restored,up,crashed,reservedRoots,declared,dbUploaded,manifestUploaded,restoreB>>
store == <<active,disk,live,published,swapped>>
backup == <<phase,booked,image,cut,expired,pins,reservedRoots,declared,dbUploaded,manifestUploaded>>
system == <<restored,up,crashed,restoreB>>
Init ==
    /\ active = {"p"} /\ disk = active /\ live = {"x"}
    /\ published = FALSE /\ swapped = FALSE /\ phase = "idle"
    /\ booked = {} /\ pins = {} /\ image = {} /\ cut = {}
    /\ expired = FALSE /\ restored = FALSE /\ up = TRUE /\ crashed = FALSE
    /\ reservedRoots = {} /\ declared = {} /\ restoreB = "none"
    /\ dbUploaded = FALSE /\ manifestUploaded = FALSE

Online == up /\ ~restored /\ restoreB = "none"

Publish ==
    /\ Online /\ ~published
    /\ disk' = disk \cup {"q"} /\ active' = active \cup {"q"}
    /\ live' = live \cup {"y"} /\ published' = TRUE
    /\ UNCHANGED <<swapped,backup,system>>

Reuse ==
    /\ Online /\ "z" \notin live
    /\ live' = live \cup {"z"}
    /\ UNCHANGED <<active,disk,published,swapped,backup,system>>

Swap ==
    /\ Online /\ published /\ ~swapped
    /\ disk' = disk \cup {"r"} /\ active' = {"r"} /\ swapped' = TRUE
    /\ UNCHANGED <<live,published,backup,system>>

Book ==
    /\ Online /\ phase = "idle" /\ phase' = "reserved"
    /\ booked' = active /\ pins' = active /\ reservedRoots' = live
    /\ UNCHANGED <<store,system,image,cut,expired,declared,dbUploaded,manifestUploaded>>

Vacuum ==
    /\ up /\ phase = "reserved" /\ phase' = "copied"
    /\ image' = active /\ cut' = live
    /\ UNCHANGED <<store,system,booked,expired,pins,reservedRoots,declared,dbUploaded,manifestUploaded>>

Verify ==
    /\ up /\ phase = "copied"
    /\ IF (image = booked \/ Mode = "SkipEquality") /\ image \subseteq disk /\ ~expired
       THEN /\ phase' = "uploading" /\ UNCHANGED pins
       ELSE /\ phase' = "discarded" /\ pins' = {}
    /\ UNCHANGED <<store,system,booked,image,cut,expired,reservedRoots,declared,dbUploaded,manifestUploaded>>

UploadDB ==
    /\ up /\ phase = "uploading" /\ ~dbUploaded
    /\ dbUploaded' = TRUE
    /\ UNCHANGED <<store,system,phase,booked,image,cut,expired,pins,reservedRoots,declared,manifestUploaded>>

UploadManifest ==
    /\ up /\ phase = "uploading" /\ ~manifestUploaded
    /\ manifestUploaded' = TRUE
    /\ declared' = IF Mode = "UseBookedRoots" THEN reservedRoots ELSE cut
    /\ UNCHANGED <<store,system,phase,booked,image,cut,expired,pins,reservedRoots,dbUploaded>>

Seal ==
    /\ up /\ phase = "uploading" /\ manifestUploaded /\ (dbUploaded \/ Mode = "SkipDB")
    /\ phase' = IF expired THEN (IF Mode = "NoFinalExpiry" THEN "lateSuccess" ELSE "discarded")
                ELSE "committed"
    /\ UNCHANGED <<store,system,booked,image,cut,expired,pins,reservedRoots,declared,dbUploaded,manifestUploaded>>

Expire ==
    /\ phase # "idle" /\ ~expired /\ expired' = TRUE
    /\ pins' = IF restoreB = "installing" /\ Mode # "LoseRestoreHold" THEN pins ELSE {}
    /\ UNCHANGED <<store,system,phase,booked,image,cut,reservedRoots,declared,dbUploaded,manifestUploaded>>

\* A's DB has no pin rows for B. Sweep and publication remain blocked
\* until the retention registry and cache have been rebuilt.
RestoreA ==
    /\ Online /\ phase \in Term
    /\ restored' = TRUE /\ active' = {"p"} /\ live' = {"x"}
    /\ pins' = IF Mode = "OldDatabaseOnly" THEN {} ELSE pins
    /\ UNCHANGED <<disk,published,swapped,phase,booked,image,cut,expired,up,crashed,
                   reservedRoots,declared,dbUploaded,manifestUploaded,restoreB>>

BeginB ==
    /\ up /\ phase = "committed" /\ ~expired /\ restoreB = "none"
    /\ restoreB' = "installing"
    /\ UNCHANGED <<store,backup,restored,up,crashed>>

FinishB ==
    /\ up /\ restoreB = "installing" /\ image \subseteq disk
    /\ restoreB' = "installed" /\ active' = image /\ live' = cut
    /\ pins' = IF expired THEN {} ELSE pins
    /\ UNCHANGED <<disk,published,swapped,phase,booked,image,cut,expired,restored,up,crashed,
                   reservedRoots,declared,dbUploaded,manifestUploaded>>

Reap ==
    /\ up
    /\ \E k \in (disk \ active) \ {"p"} :
          /\ (k \notin pins \/ Mode = "IgnoreBackup")
          /\ disk' = disk \ {k}
    /\ UNCHANGED <<active,live,published,swapped,backup,system>>

Crash ==
    /\ up /\ up' = FALSE /\ crashed' = (crashed \/ (phase = "committed" /\ ~expired /\ "q" \in image /\ ~restored))
    /\ UNCHANGED <<store,backup,restored,restoreB>>
Restart ==
    /\ ~up /\ up' = TRUE
    /\ UNCHANGED <<store,backup,restored,crashed,restoreB>>

Work == Vacuum \/ Verify \/ UploadDB \/ UploadManifest \/ Seal \/ FinishB
Next == Publish \/ Reuse \/ Swap \/ Book \/ Work \/ Expire \/ RestoreA \/ BeginB \/ Reap \/ Crash \/ Restart
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
    /\ {active,disk,booked,image,pins} \subseteq SUBSET Keys
    /\ {live,cut,reservedRoots,declared} \subseteq SUBSET Members
    /\ phase \in (Term \cup {"idle","reserved","copied","uploading","lateSuccess"})
    /\ {published,swapped,expired,restored,up,crashed,dbUploaded,manifestUploaded} \subseteq BOOLEAN
    /\ restoreB \in {"none","installing","installed"}
Restorable ==
    /\ "p" \in disk /\ active \subseteq disk /\ live \subseteq Read(active)
    /\ (phase = "committed" /\ ~expired => image \subseteq disk /\ cut \subseteq Read(image))
ExactManifest == phase = "committed" => image = booked
Metadata == phase = "committed" => declared = cut
CompleteUpload == phase = "committed" => dbUploaded /\ manifestUploaded
AdmissibleSeal == phase # "lateSuccess"
RestoreProtected ==
    /\ (restoreB = "installing" /\ expired => image \subseteq disk)
    /\ (restoreB = "installed" => live = cut /\ active = image)
Finishes == (<>[]up) => ((phase = "reserved" ~> phase \in Term)
                         /\ (restoreB = "installing" ~> restoreB = "installed"))
NoLaterBackup == ~(restored /\ crashed /\ phase = "committed" /\ ~expired /\ "q" \in image /\ live = {"x"})
NoDiscard == ~(phase = "discarded" /\ image # booked /\ ~expired)
NoAfterExpiry == ~(phase = "committed" /\ expired /\ "q" \in image /\ "q" \notin disk)
NoReuseCut == ~(phase = "committed" /\ image = booked /\ cut # reservedRoots)
NoProtectedInstall == ~(restored /\ restoreB = "installing" /\ expired /\ "q" \in image /\ "q" \notin active)
NoInstalledB == ~(restored /\ restoreB = "installed" /\ "q" \in image /\ "y" \in live)
============================================================================
