--------------------------- MODULE Dispatch ---------------------------
EXTENDS Naturals
CONSTANT Mode
\* The operator confirmation represents external proof of termination.
VARIABLES phase, remote, dispatched, settled, known, revoked, fenced, response, replacement, sync, confirmed
v == <<phase,remote,dispatched,settled,known,revoked,fenced,response,replacement,sync,confirmed>>
Init ==
  /\ phase = "new" /\ remote = "none" /\ dispatched = FALSE /\ settled = FALSE
  /\ known = FALSE /\ revoked = FALSE /\ fenced = FALSE
  /\ response = "unknown" /\ replacement = FALSE /\ sync = {} /\ confirmed = FALSE
Dispatch ==
  /\ phase = "new" /\ dispatched' = (Mode # "LeaseFirst")
  /\ phase' = "offer" /\ known' = TRUE
  /\ UNCHANGED <<remote,settled,revoked,fenced,response,replacement,sync,confirmed>>
Lease ==
  /\ phase = "offer" /\ remote' = "sent" /\ phase' = "leased"
  /\ UNCHANGED <<dispatched,settled,known,revoked,fenced,response,replacement,sync,confirmed>>
Start ==
  /\ remote = "sent" /\ remote' = "running"
  /\ UNCHANGED <<phase,dispatched,settled,known,revoked,fenced,response,replacement,sync,confirmed>>
Exit ==
  /\ remote = "running" /\ remote' = "exited"
  /\ UNCHANGED <<phase,dispatched,settled,known,revoked,fenced,response,replacement,sync,confirmed>>
Clean ==
  /\ remote = "exited" /\ remote' = "clean"
  /\ UNCHANGED <<phase,dispatched,settled,known,revoked,fenced,response,replacement,sync,confirmed>>
Settle ==
  /\ phase = "leased" /\ remote = "clean" /\ ~settled /\ settled' = TRUE
  /\ UNCHANGED <<phase,remote,dispatched,known,revoked,fenced,response,replacement,sync,confirmed>>
Restore ==
  /\ phase = "leased" /\ phase' = "recover"
  /\ known' = (dispatched /\ Mode # "ForgotDispatch")
  /\ response' = IF settled THEN "clean" ELSE "unknown"
  /\ UNCHANGED <<remote,dispatched,settled,revoked,fenced,replacement,sync,confirmed>>
Revoke ==
  /\ phase = "recover" /\ ~revoked /\ response = "unknown" /\ revoked' = TRUE
  /\ UNCHANGED <<phase,remote,dispatched,settled,known,fenced,response,replacement,sync,confirmed>>
SyncControl(r) ==
  /\ phase = "recover" /\ revoked /\ ~fenced /\ r \notin sync /\ sync' = sync \cup {r}
  /\ UNCHANGED <<phase,remote,dispatched,settled,known,revoked,fenced,response,replacement,confirmed>>
Confirm ==
  /\ phase = "recover" /\ revoked /\ ~confirmed
  /\ remote' = "stopped" /\ confirmed' = TRUE
  /\ UNCHANGED <<phase,dispatched,settled,known,revoked,fenced,response,replacement,sync>>
Fence ==
  /\ phase = "recover" /\ revoked /\ ~fenced
  /\ (sync = {1,2} \/ (Mode = "OneRepo" /\ 1 \in sync))
  /\ (confirmed \/ Mode = "MissingConfirm") /\ fenced' = TRUE
  /\ UNCHANGED <<phase,remote,dispatched,settled,known,revoked,response,replacement,sync,confirmed>>
RecoverJob ==
  /\ phase = "recover" /\ response = "unknown" /\ ~revoked
  /\ response' = IF Mode = "WrongAttempt" THEN "foreign"
                 ELSE CASE remote = "sent" -> "never"
                        [] remote = "clean" -> "clean"
                        [] remote = "exited" /\ Mode = "ExitOnly" -> "exit"
                        [] OTHER -> "running"
  /\ remote' = IF response' = "never" /\ Mode # "NonterminalNever" THEN "never" ELSE remote
  /\ UNCHANGED <<phase,dispatched,settled,known,revoked,fenced,replacement,sync,confirmed>>
Decide ==
  /\ phase = "recover" /\ phase' = "done"
  /\ replacement' = (~settled /\ (response \in {"clean","never","exit","foreign"} \/ fenced
                      \/ (Mode = "RevocationOnly" /\ revoked /\ remote = "running") \/ (Mode = "AssumeLost" /\ ~revoked)
                      \/ (Mode = "SkipFinal" /\ confirmed /\ sync = {1,2})))
  /\ UNCHANGED <<remote,dispatched,settled,known,revoked,fenced,response,sync,confirmed>>
Work == Dispatch \/ Lease \/ Start \/ Exit \/ Clean \/ Settle \/ Restore \/ Revoke
        \/ (\E r \in 1..2 : SyncControl(r)) \/ Confirm \/ Fence \/ RecoverJob \/ Decide
Next == Work \/ (phase = "done" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"new","offer","leased","recover","done"}
  /\ remote \in {"none","sent","running","exited","clean","never","stopped"}
  /\ response \in {"unknown","running","clean","never","exit","foreign"}
  /\ {dispatched,settled,known,revoked,fenced,replacement} \subseteq BOOLEAN
  /\ sync \subseteq {1,2} /\ confirmed \in BOOLEAN
Broadcast == (fenced => sync = {1,2}) /\ (replacement /\ revoked /\ confirmed => fenced)
Termination == fenced => confirmed /\ remote = "stopped"
NoWaiting == ~(phase = "done" /\ confirmed /\ sync = {1,2} /\ ~fenced /\ ~replacement)
Recorded == phase = "leased" => dispatched
Uncertain == phase = "recover" /\ ~settled => known
OriginKnown == replacement => known
RetryAuthorized == replacement => response \in {"clean","never"} \/ revoked
CleanEnough == response # "exit"
ExactAnswer == response # "foreign"
NoOverlap == replacement => remote # "running"
Decided == <>(phase = "done")
NoDelayed == ~(phase = "recover" /\ remote = "sent" /\ known)
NoSignedNever == ~(replacement /\ response = "never" /\ remote = "never")
NoCleanRetry == ~(replacement /\ response = "clean" /\ ~revoked)
NoFenceRetry == ~(replacement /\ revoked /\ fenced)
NoBlocked == ~(phase = "done" /\ revoked /\ ~fenced /\ remote = "running" /\ ~replacement)
NoReplaySettled == ~(phase = "done" /\ settled /\ ~replacement)
==============================================================================
