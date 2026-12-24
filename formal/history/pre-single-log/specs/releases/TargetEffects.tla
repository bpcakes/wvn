---------------------------- MODULE TargetEffects ----------------------------
EXTENDS Naturals
CONSTANT Mode
\* Exact origin, operation and environment form the routing key. The
\* independent JobOrigin model varies the eight origin fields.
VARIABLES phase, local, effect, ordinal, stopped, source, prior, mutation,
          resolved, retry, result, witness, offer, operation, sameKey
v == <<phase,local,effect,ordinal,stopped,source,prior,mutation,resolved,
       retry,result,witness,offer,operation,sameKey>>
Init ==
  /\ phase = "issued" /\ local = "uncertain" /\ effect = "pending"
  /\ ordinal = 5 /\ stopped \in BOOLEAN /\ source = "none" /\ prior = 5
  /\ mutation = FALSE /\ resolved = FALSE /\ retry = FALSE
  /\ result = "none" /\ witness = "none" /\ offer = 0 /\ operation = 0 /\ sameKey = TRUE
SettleJob ==
  /\ phase = "issued" /\ phase' = "staged"
  /\ local' \in {"passed","failed","cancelled","uncertain"}
  /\ effect' = IF Mode = "Cleanup" /\ local' # "uncertain" THEN "authorized" ELSE effect
  /\ UNCHANGED <<ordinal,stopped,source,prior,mutation,resolved,retry,result,witness,offer,operation,sameKey>>
Restore ==
  /\ phase = "staged" /\ phase' = "recover"
  /\ effect' = IF Mode = "OnlyUncertain" /\ local # "uncertain" THEN "applied" ELSE effect
  /\ UNCHANGED <<local,ordinal,stopped,source,prior,mutation,resolved,retry,result,witness,offer,operation,sameKey>>
Observe ==
  /\ phase = "recover" /\ phase' = "observed"
  /\ source' \in {"receipt","present","never","absent","delayed","native","unknown"}
  /\ (source' = "receipt" => local = "passed")
  /\ (source' = "never" => local = "uncertain")
  /\ sameKey' \in BOOLEAN /\ ordinal' \in {5,8}
  /\ UNCHANGED <<local,effect,stopped,prior,mutation,resolved,retry,result,witness,offer,operation>>
DecideTargetEffect ==
  /\ phase = "observed"
  /\ LET valid == (stopped \/ Mode = "Running") /\ (sameKey \/ Mode = "Unbound")
                   /\ (ordinal > 5 \/ Mode = "NotLater")
         next == CASE source \in {"present","receipt"} -> "applied"
                   [] source \in {"never","absent","native"} -> "authorized"
                   [] Mode = "PointRead" /\ source = "delayed" -> "authorized"
                   [] OTHER -> "halted"
     IN /\ resolved' = valid
        /\ phase' = IF valid THEN "decided" ELSE "blocked"
        /\ effect' = IF valid THEN next ELSE effect
        /\ prior' = IF valid THEN ordinal ELSE prior
        /\ mutation' = (valid /\ next = "applied")
  /\ UNCHANGED <<local,ordinal,stopped,source,retry,result,witness,offer,operation,sameKey>>
LaterUnknown ==
  /\ phase = "decided" /\ source = "absent" /\ phase' = "later"
  /\ effect' = IF Mode = "StaleAbsence" THEN effect ELSE "halted"
  /\ prior' = 9
  /\ UNCHANGED <<local,ordinal,stopped,source,mutation,resolved,retry,result,witness,offer,operation,sameKey>>
OperatorResolution ==
  /\ phase \in {"decided","later"} /\ effect = "halted"
  /\ witness' \in {"owner","approver","revoked","foreign","noReason"}
  /\ ordinal' \in {prior,prior+1} /\ result' \in {"applied","authorized"}
  /\ LET ok == (witness' \in {"owner","approver"} \/ (Mode = "Revoked" /\ witness' = "revoked")
                 \/ (Mode = "NoRole" /\ witness' = "foreign") \/ (Mode = "NoReason" /\ witness' = "noReason"))
                 /\ (ordinal' > prior \/ Mode = "AtHalt")
     IN /\ effect' = IF ok THEN result' ELSE effect
        /\ phase' = IF ok THEN "operator" ELSE "blocked"
        /\ mutation' = (ok /\ result' = "applied")
  /\ UNCHANGED <<local,stopped,source,prior,resolved,retry,offer,operation,sameKey>>
Schedule ==
  /\ phase \in {"decided","later","operator"} /\ phase' = "finished"
  /\ retry' = (effect = "authorized" \/ (Mode = "RetryHalted" /\ effect = "halted"))
  /\ offer' = IF retry' THEN (IF Mode = "Reuse" THEN 1 ELSE 2) ELSE 0
  /\ operation' = IF retry' THEN (IF Mode = "NewOp" THEN 2 ELSE 1) ELSE 0
  /\ UNCHANGED <<local,effect,ordinal,stopped,source,prior,mutation,resolved,result,witness,sameKey>>
Work == SettleJob \/ Restore \/ Observe \/ DecideTargetEffect \/ LaterUnknown \/ OperatorResolution \/ Schedule
Done == phase \in {"finished","blocked"}
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"issued","staged","recover","observed","decided","later","operator","blocked","finished"}
  /\ local \in {"uncertain","passed","failed","cancelled"} /\ {ordinal,prior} \subseteq 5..10
  /\ effect \in {"pending","applied","halted","authorized"}
  /\ {stopped,mutation,resolved,retry,sameKey} \subseteq BOOLEAN /\ {offer,operation} \subseteq 0..2
  /\ source \in {"none","receipt","present","never","absent","delayed","native","unknown"}
  /\ result \in {"none","applied","authorized"}
  /\ witness \in {"none","owner","approver","revoked","foreign","noReason"}
Independent == ~resolved => effect = "pending"
Bound == resolved => stopped /\ sameKey /\ prior > 5
Late == phase = "decided" /\ source = "delayed" => effect = "halted"
Supersedes == phase = "later" => effect = "halted"
Authorized == phase = "operator" => witness \in {"owner","approver"} /\ ordinal > prior
NoBlind == retry => effect = "authorized" /\ ~mutation
Stable == retry => offer = 2 /\ operation = 1
Advanced == mutation => effect = "applied"
Terminates == <>Done
NoPending == ~(phase = "recover" /\ local = "failed" /\ effect = "pending")
NoClean == ~(phase = "recover" /\ local = "passed" /\ effect = "pending")
NoLater == ~(phase = "later" /\ effect = "halted" /\ local = "cancelled")
NoOperator == ~(retry /\ witness = "owner" /\ prior = 9)
NoApplied == ~(phase = "finished" /\ mutation /\ witness = "approver")
NoDedup == ~(retry /\ source = "native")
NoNever == ~(retry /\ source = "never")
==============================================================================
