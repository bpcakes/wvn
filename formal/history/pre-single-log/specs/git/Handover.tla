----------------------------- MODULE Handover -----------------------------
EXTENDS Naturals
CONSTANT Mode
\* Heads, mirrored tags, task journal and an additional writer class.
\* A successful independent attestation certifies exactly the frozen
\* set throughout handover. Canary refusal by itself certifies nothing.
Planes == {"heads","tags","journal","bypass"}
End == {"refused","held","gitAgain"}
VARIABLES frozen, git, native, phase, tips, imported, dirty, complete,
          skip, blocker, materialized, acknowledged, evidence, probeDenied, authority, up, recovered
v == <<frozen,git,native,phase,tips,imported,dirty,complete,
       skip,blocker,materialized,acknowledged,evidence,probeDenied,authority,up,recovered>>

Init ==
    /\ frozen = {} /\ git = Planes /\ native = FALSE /\ phase = "shadow"
    /\ tips = {} /\ imported = {} /\ dirty = FALSE /\ complete = FALSE
    /\ skip \in BOOLEAN /\ blocker \in BOOLEAN /\ materialized \in BOOLEAN /\ acknowledged \in BOOLEAN
    /\ evidence \in BOOLEAN /\ probeDenied \in BOOLEAN /\ authority = "git"
    /\ up = TRUE /\ recovered = FALSE

RemoteChange ==
    /\ phase \in {"shadow","verify"}
    /\ \E p \in git \ tips : tips' = tips \cup {p}
    /\ UNCHANGED <<frozen,git,native,phase,imported,dirty,complete,
                   skip,blocker,materialized,acknowledged,evidence,probeDenied,authority,up,recovered>>

Freeze ==
    /\ up /\ phase = "shadow" /\ phase' = "verify"
    /\ frozen' \in SUBSET Planes /\ git' = Planes \ frozen'
    /\ UNCHANGED <<native,tips,imported,dirty,complete,skip,blocker,materialized,acknowledged,evidence,probeDenied,authority,up,recovered>>

Admit ==
    /\ up /\ phase = "verify"
    /\ native' = ((frozen = Planes \/ (Mode = "BranchesOnly" /\ "heads" \in frozen)
                     \/ (Mode = "ProbeOnly" /\ probeDenied)
                     \/ (Mode = "ForgetBypass" /\ git = {"bypass"})
                     \/ (Mode = "SkipTags" /\ git = {"tags"}))
                  /\ (evidence \/ Mode = "NoAttestation")
                  /\ (probeDenied \/ Mode = "IgnoreProbe")
                  /\ (tips = {} \/ Mode = "SkipExpected"))
    /\ authority' = IF native' /\ Mode # "LocalAuthority" THEN "native" ELSE "git"
    /\ phase' = IF native' THEN "authority" ELSE "refused"
    /\ imported' = IF native' THEN tips ELSE {}
    /\ UNCHANGED <<frozen,git,tips,dirty,complete,skip,blocker,materialized,acknowledged,evidence,probeDenied,up,recovered>>

NativeEdit ==
    /\ up /\ native /\ ~dirty /\ phase = "authority" /\ dirty' = TRUE
    /\ UNCHANGED <<frozen,git,native,phase,tips,imported,complete,
                   skip,blocker,materialized,acknowledged,evidence,probeDenied,authority,up,recovered>>

Drain ==
    /\ up /\ phase = "authority" /\ phase' = "export" /\ native' = FALSE
    /\ git' = IF Mode = "LiftEarly" THEN Planes ELSE git
    /\ UNCHANGED <<frozen,tips,imported,dirty,complete,skip,blocker,materialized,acknowledged,evidence,probeDenied,authority,up,recovered>>

Representable == (~skip \/ materialized) /\ (~blocker \/ acknowledged)
Export ==
    /\ up /\ phase = "export"
    /\ phase' = IF Representable \/ Mode = "IgnoreLoss" THEN "release" ELSE "held"
    /\ complete' = (Representable /\ (Mode # "SkipFlush" \/ ~dirty))
    /\ authority' = IF phase' = "release" /\ Mode # "LocalRollback" THEN "git" ELSE authority
    /\ UNCHANGED <<frozen,git,native,tips,imported,dirty,skip,blocker,materialized,acknowledged,evidence,probeDenied,up,recovered>>

Release ==
    /\ up /\ phase = "release" /\ phase' = "gitAgain"
    /\ frozen' = {} /\ git' = Planes
    /\ UNCHANGED <<native,tips,imported,dirty,complete,
                   skip,blocker,materialized,acknowledged,evidence,probeDenied,authority,up,recovered>>

Crash ==
    /\ up /\ up' = FALSE
    /\ UNCHANGED <<frozen,git,native,phase,tips,imported,dirty,complete,
                   skip,blocker,materialized,acknowledged,evidence,probeDenied,authority,recovered>>
Restart ==
    /\ ~up /\ up' = TRUE
    /\ recovered' = (recovered \/ phase = "export")
    /\ native' = IF Mode = "VolatileBarrier" /\ phase = "export" THEN TRUE ELSE native
    /\ UNCHANGED <<frozen,git,phase,tips,imported,dirty,complete,
                   skip,blocker,materialized,acknowledged,evidence,probeDenied,authority>>

Work == Freeze \/ Admit \/ Drain \/ Export \/ Release
Next == Work \/ NativeEdit \/ RemoteChange \/ Crash \/ Restart
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
    /\ {frozen,git,tips,imported} \subseteq SUBSET Planes
    /\ phase \in (End \cup {"shadow","verify","authority","export","release"})
    /\ authority \in {"git","native"}
    /\ {native,dirty,complete,skip,blocker,materialized,acknowledged,evidence,probeDenied,up,recovered} \subseteq BOOLEAN
Exclusive == native => git = {}
Attested == native => evidence /\ probeDenied
Journaled == (native => authority = "native") /\ (phase \in {"release","gitAgain"} => authority = "git")
ExpectedTips == native => imported = {} /\ tips = imported
FrozenUntilExport == phase \in {"export","held","release"} => git = {} /\ ~native
ReadyForGit == phase = "gitAgain" => complete /\ Representable /\ ~native
Settles == (<>[]up) => <>(phase \in End)
NoRollback == ~(phase = "gitAgain" /\ dirty /\ recovered /\ skip /\ blocker)
NoPartial == ~(phase = "refused" /\ frozen = {"heads"} /\ tips = {})
NoDiagnostic == ~(phase = "refused" /\ probeDenied /\ ~evidence /\ frozen = Planes /\ tips = {})
NoBypass == ~(phase = "refused" /\ probeDenied /\ evidence /\ git = {"bypass"} /\ tips = {})
NoHeld == ~(phase = "held" /\ dirty /\ skip /\ ~materialized)
=============================================================================
