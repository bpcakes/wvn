--------------------------- MODULE JobOrigin ---------------------------
EXTENDS Naturals
CONSTANT Mode
Kinds == {"check","regenerate","buildRelease","deployStep"}
\* Only the eight compared fields are modeled here. The dispatch's
\* deterministic external operation is checked by EffectRecovery.
Fields == {"repo","kind","job","attempt","runner","signer","hash","generation"}
VARIABLES kind, strict, pure, preference, phase, journal, closed, uncertain, bypass, field, atOrd
v == <<kind,strict,pure,preference,phase,journal,closed,uncertain,bypass,field,atOrd>>
Init ==
  /\ kind \in Kinds /\ strict \in BOOLEAN /\ pure \in BOOLEAN
  /\ preference \in {"default","yes","no"} /\ phase = "new" /\ journal = {}
  /\ field = "none" /\ atOrd = 0
  /\ closed = FALSE /\ uncertain = FALSE /\ bypass = FALSE
Safe == kind = "check" /\ strict /\ pure /\ preference # "no"
Plan ==
  /\ phase = "new" /\ phase' = "pending"
  /\ bypass' = CASE Mode = "StrictOnly" -> kind = "check" /\ strict
                 [] Mode = "FlagOnly" -> preference = "yes"
                 [] Mode = "AnyKind" -> strict /\ pure /\ preference # "no"
                 [] Mode = "AlwaysWrite" -> FALSE
                 [] Mode = "OptOutIgnored" -> kind = "check" /\ strict /\ pure
                 [] OTHER -> Safe
  /\ UNCHANGED <<kind,strict,pure,preference,journal,closed,uncertain,field,atOrd>>
Lease ==
  /\ phase = "pending" /\ phase' = "leased"
  /\ journal' = IF bypass \/ ((Mode = "SkipDeploy" /\ kind = "deployStep") \/ (Mode = "SkipRegenerate" /\ kind = "regenerate")) THEN {}
                ELSE IF Mode = "ForeignKind" THEN Kinds \ {kind} ELSE {kind}
  /\ UNCHANGED <<kind,strict,pure,preference,closed,uncertain,bypass,field,atOrd>>
Ignore(m,f) == m = CASE f = "repo" -> "SkipRepo" [] f = "kind" -> "SkipKind"
  [] f = "job" -> "SkipJob" [] f = "attempt" -> "SkipAttempt" [] f = "runner" -> "SkipRunner"
  [] f = "signer" -> "SkipSigner" [] f = "hash" -> "SkipHash" [] f = "generation" -> "SkipGeneration"
  [] OTHER -> "NoMismatch"
Settle ==
  /\ phase = "leased" /\ atOrd = 0 /\ journal # {}
  /\ field' \in (Fields \cup {"same"}) /\ atOrd' \in 1..3
  /\ closed' = ((field' = "same" \/ Ignore(Mode,field')) /\
      (atOrd' > 2 \/ (Mode = "SameFrame" /\ atOrd' = 2) \/ (Mode = "Earlier" /\ atOrd' = 1)))
  /\ UNCHANGED <<kind,strict,pure,preference,phase,journal,uncertain,bypass>>
Restore ==
  /\ phase = "leased" /\ phase' = "done"
  /\ uncertain' = (journal # {} /\ ~closed /\ Mode # "ForgetDispatch")
  /\ UNCHANGED <<kind,strict,pure,preference,journal,closed,bypass,field,atOrd>>
Work == Plan \/ Lease \/ Settle \/ Restore
Next == Work \/ (phase = "done" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ kind \in Kinds /\ journal \subseteq Kinds /\ preference \in {"default","yes","no"}
  /\ atOrd \in 0..3 /\ field \in (Fields \cup {"none","same"})
  /\ phase \in {"new","pending","leased","done"} /\ {strict,pure,closed,uncertain,bypass} \subseteq BOOLEAN
Recorded == phase = "leased" /\ ~bypass => journal # {}
Exact == closed => field = "same"
Later == closed => atOrd > 2
Deterministic == journal # {} /\ atOrd = 3 /\ field = "same" => closed
SafeException == bypass => Safe
DefaultPure == phase = "pending" /\ Safe /\ preference = "default" => bypass
Bound == journal # {} => journal = {kind}
Uncertain == phase = "done" => uncertain = (~Safe /\ ~closed)
Terminates == <>(phase = "done")
NoFast == ~(phase = "done" /\ preference = "default" /\ Safe /\ journal = {})
NoDeploy == ~(phase = "done" /\ kind = "deployStep" /\ uncertain)
NoRegenerate == ~(phase = "done" /\ kind = "regenerate" /\ uncertain)
NoOverride == ~(phase = "done" /\ kind = "check" /\ strict /\ pure /\ preference = "no" /\ uncertain)
NoRestored == ~(phase = "done" /\ kind = "buildRelease" /\ uncertain)
NoEarlier == ~(phase = "done" /\ kind = "regenerate" /\ atOrd = 1 /\ field = "same" /\ uncertain)
NoSame == ~(phase = "done" /\ kind = "deployStep" /\ atOrd = 2 /\ field = "same" /\ uncertain)
NoSignerChange == ~(phase = "done" /\ kind = "buildRelease" /\ atOrd = 3 /\ field = "signer" /\ uncertain)
NoClosed == ~(phase = "done" /\ journal # {} /\ closed /\ ~uncertain)
==============================================================================
