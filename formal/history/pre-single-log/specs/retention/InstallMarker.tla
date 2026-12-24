--------------------------- MODULE InstallMarker ---------------------------
EXTENDS Naturals
CONSTANT Mode
\* Identities encode install_id, backup_id, new_authority_gen, C_f.
Old == <<1,5,1,7>>
Fresh == <<2,6,2,11>>
Wrong == <<3,6,2,12>>
RepoMap == [a |-> 8,b |-> 3]
VARIABLES phase, authority, staged, live, marker, held, crashAt, resumed,
          pending, refs, reopened, main, deleting
v == <<phase,authority,staged,live,marker,held,crashAt,resumed,pending,refs,reopened,main,deleting>>
Phases == {"begin","barriers","stage","checkpoint","install","mark","cleanup","ready"}
Init ==
  /\ phase = "begin" /\ authority = Old /\ staged = Old /\ live = Old /\ marker = Old
  /\ held = TRUE /\ crashAt = "none" /\ resumed = FALSE /\ pending = FALSE
  /\ refs = [a |-> 0,b |-> 0] /\ reopened = FALSE /\ main = Old /\ deleting \in BOOLEAN
Begin ==
  /\ phase = "begin" /\ phase' = "barriers" /\ pending' = TRUE
  /\ refs' = [a |-> 8,b |-> 0]
  /\ UNCHANGED <<authority,staged,live,marker,held,crashAt,resumed,reopened,main,deleting>>
Finalize ==
  /\ phase = "barriers" /\ phase' = "stage" /\ authority' = Fresh /\ pending' = FALSE
  /\ refs' = IF Mode = "SkipRefs" THEN refs ELSE RepoMap
  /\ held' = (Mode # "ReleaseAtBarrier")
  /\ UNCHANGED <<staged,live,marker,crashAt,resumed,reopened,main,deleting>>
Stage ==
  /\ phase = "stage" /\ staged' = authority /\ phase' = "checkpoint"
  /\ UNCHANGED <<authority,live,marker,held,crashAt,resumed,pending,refs,reopened,main,deleting>>
Checkpoint ==
  /\ phase = "checkpoint" /\ main' = IF Mode = "NoCheckpoint" THEN main ELSE staged
  /\ phase' = "install"
  /\ UNCHANGED <<authority,staged,live,marker,held,crashAt,resumed,pending,refs,reopened,deleting>>
Install ==
  /\ phase = "install" /\ live' = main /\ phase' = "mark" /\ marker' \in {Old,Wrong}
  /\ UNCHANGED <<authority,staged,held,crashAt,resumed,pending,refs,reopened,main,deleting>>
Mark ==
  /\ phase = "mark" /\ phase' = "cleanup" /\ marker' = IF Mode = "DropMarker" THEN marker ELSE live
  /\ UNCHANGED <<authority,staged,live,held,crashAt,resumed,pending,refs,reopened,main,deleting>>
Repair ==
  /\ deleting /\ deleting' = FALSE
  /\ UNCHANGED <<phase,authority,staged,live,marker,held,crashAt,resumed,pending,refs,reopened,main>>
Release ==
  /\ phase = "cleanup" /\ (~deleting \/ Mode = "IgnoreDelete")
  /\ phase' = "ready" /\ held' = FALSE /\ reopened' = TRUE
  /\ UNCHANGED <<authority,staged,live,marker,crashAt,resumed,pending,refs,main,deleting>>
Restart ==
  /\ phase \notin {"begin","ready"} /\ crashAt = "none" /\ crashAt' = phase
  /\ LET done == CASE Mode = "PairOnly" /\ ~pending /\ staged # authority -> marker = live
                   [] Mode = "StagedAsLive" /\ ~pending -> staged = authority
                   [] Mode = "GenerationOnly" /\ ~pending -> marker[3] = authority[3]
                   [] OTHER -> live = authority /\ marker = live /\ (~pending \/ Mode = "FinalizeOnly")
     IN /\ resumed' = done
        /\ phase' = IF done THEN "cleanup"
                    ELSE IF pending THEN "barriers"
                    ELSE IF live = authority THEN "mark"
                    ELSE IF main = authority THEN "install"
                    ELSE IF staged = authority THEN "checkpoint" ELSE "stage"
  /\ UNCHANGED <<authority,staged,live,marker,held,pending,refs,reopened,main,deleting>>
Work == Begin \/ Finalize \/ Stage \/ Checkpoint \/ Install \/ Mark \/ Repair \/ Release
Next == Work \/ Restart \/ (phase = "ready" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in Phases /\ crashAt \in Phases \cup {"none"}
  /\ {authority,live,staged,main} \subseteq {Old,Fresh} /\ marker \in {Old,Fresh,Wrong}
  /\ {held,resumed,pending,reopened,deleting} \subseteq BOOLEAN /\ refs \in [{"a","b"} -> 0..8]
HoldUntilLive == phase # "ready" => held
Newest == reopened => authority = live
LiveDatabase == phase = "cleanup" /\ staged = authority => live = staged
MarkerMatches == reopened => marker = live
NoOpenRestore == reopened => ~pending
Referenced == authority = Fresh => refs = RepoMap
MainOnly == phase = "install" => main = staged
NoDeletion == reopened => ~deleting
Opens == <>reopened
NoOldPair == ~(authority = Fresh /\ live = Old /\ marker = Old /\ crashAt = "stage" /\ phase = "stage")
NoPendingMarker == ~(phase = "mark" /\ crashAt = "mark" /\ live = Fresh /\ marker = Old)
NoFinalCleanup == ~(reopened /\ crashAt = "install" /\ live = Fresh /\ ~held)
NoResume == ~(reopened /\ crashAt = "cleanup" /\ resumed)
NoOpenRestart == ~(pending /\ crashAt = "barriers" /\ ~resumed /\ live = marker /\ authority = live)
NoRepair == ~(marker = Wrong /\ crashAt = "mark" /\ phase = "mark")
==============================================================================
