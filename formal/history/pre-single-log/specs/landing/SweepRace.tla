---------------------------- MODULE SweepRace ----------------------------
EXTENDS Naturals
CONSTANT Mode
\* Two successive checked ordinals. The first can lose to an unrelated
\* frame, a SyncControl that invalidates a relied-on grant, or a barrier.
\* sharded MUT-LAND-02 requires a current active owner before expiry.
\* StaleInspect is a delayed timer using the original due = 10.
\* CommitLanding includes a delayed PUT sent before a crash or deadline.
\* Held initial states also cover the last two retry counts.
VARIABLES phase, boot, now, log, checked, held, seen, outcome, retried, captured, late,
          cursor, decided, due, sampled, owner, retries, orphan
v == <<phase,boot,now,log,checked,held,seen,outcome,retried,captured,late,cursor,decided,due,sampled,owner,retries,orphan>>
HeldInit ==
  /\ phase = "held" /\ boot \in BOOLEAN /\ now \in {9,10,11} /\ log = <<"empty","empty">>
  /\ checked = 1 /\ held = TRUE /\ seen = "none" /\ outcome = "none" /\ retried = FALSE
  /\ captured = 1 /\ late = FALSE /\ cursor = 1 /\ decided = 8 /\ due = 10 /\ sampled = 8
  /\ orphan=FALSE /\ owner \in BOOLEAN /\ (boot => ~owner) /\ retries \in {0,7,8}
Init == HeldInit \/ (
  /\ phase="ready" /\ boot=FALSE /\ now=8 /\ log = <<"empty","empty">>
  /\ checked=1 /\ held=FALSE /\ seen="none" /\ outcome="none" /\ retried=FALSE
  /\ captured=1 /\ late=FALSE /\ cursor=1 /\ decided=0 /\ due=0 /\ sampled=0
  /\ owner=TRUE /\ retries=0 /\ orphan=FALSE)
ReserveL1 ==
  /\ phase="ready" /\ phase'="held" /\ held'=TRUE
  /\ decided'=now /\ sampled'=now /\ due'=now+2
  /\ UNCHANGED <<boot,now,log,checked,seen,outcome,retried,captured,late,cursor,owner,retries,orphan>>
Crash ==
  /\ ~boot /\ phase \in {"held","read","offer","rescan"} /\ boot'=TRUE /\ owner'=FALSE
  /\ phase'="held" /\ seen'="none"
  /\ UNCHANGED <<now,log,checked,held,outcome,retried,captured,late,cursor,decided,due,sampled,retries,orphan>>
LoseOwner ==
  /\ owner /\ ~retried /\ phase="held" /\ owner'=FALSE
  /\ UNCHANGED <<phase,boot,now,log,checked,held,seen,outcome,retried,captured,late,cursor,decided,due,sampled,retries,orphan>>
Tick ==
  /\ phase = "held" /\ now < due /\ now' = now+1
  /\ UNCHANGED <<phase,boot,log,checked,held,seen,outcome,retried,captured,late,cursor,decided,due,sampled,owner,retries,orphan>>
Compete ==
  /\ phase \in {"held","read","offer"} /\ checked = 1 /\ log[1] = "empty"
  /\ log' \in {<<"other","empty">>, <<"revoke","empty">>, <<"barrier","empty">>}
  /\ UNCHANGED <<phase,boot,now,checked,held,seen,outcome,retried,captured,late,cursor,decided,due,sampled,owner,retries,orphan>>
CommitLanding ==
  /\ phase \in {"held","read","offer"} /\ log[checked] = "empty"
  /\ log' = [log EXCEPT ![checked] = "commit"]
  /\ UNCHANGED <<phase,boot,now,checked,held,seen,outcome,retried,captured,late,cursor,decided,due,sampled,owner,retries,orphan>>
Collision == checked = 1 /\ log[1] \in {"other","revoke"}
Replay ==
  /\ phase \in {"held","read","offer","rescan"} /\ Collision /\ cursor = 1
  /\ cursor' = 2
  /\ UNCHANGED <<phase,boot,now,log,checked,held,seen,outcome,retried,captured,late,decided,due,sampled,owner,retries,orphan>>
Active == ~boot /\ owner
Eligible == Active \/ boot \/ now>=due
Retry ==
  /\ orphan' = ~Active
  /\ Eligible /\ (~boot \/ Mode="ResumeBoot")
  /\ (owner \/ Mode="ResumeOrphan" \/ Mode="ResumeBoot")
  /\ (now<due \/ Mode \in {"LateResume","ResumeOrphan","ResumeBoot"})
  /\ (retries<8 \/ Mode="Exhausted") /\ retries'=retries+1
  /\ phase \in {"held","read","offer","rescan"} /\ Collision
  /\ (cursor = 2 \/ Mode = "SkipReplay") /\ (log[1] = "other" \/ Mode = "SkipCheck")
  /\ checked' = 2 /\ retried' = TRUE /\ sampled' = now
  /\ due' = IF Mode = "OldDeadline" THEN due ELSE now+2
  /\ decided' = IF Mode = "OldSample" THEN decided ELSE now
  /\ phase' = IF phase = "rescan" THEN "held" ELSE phase
  /\ UNCHANGED <<boot,now,log,held,seen,outcome,captured,late,cursor,owner>>
Reject ==
  /\ phase \in {"held","read","offer","rescan"} /\ Collision /\ cursor = 2
  /\ Eligible /\ (log[1]="revoke" \/ ~Active \/ retries=8 \/ now>=due)
  /\ phase' = "released" /\ held' = FALSE /\ outcome' = "rejected" /\ captured' = checked
  /\ UNCHANGED <<boot,now,log,checked,seen,retried,late,cursor,decided,due,sampled,owner,retries,orphan>>
PutBeforeBind ==
  /\ Mode = "PutFirst" /\ phase = "held" /\ Collision /\ cursor = 2
  /\ log[1] = "other" /\ log[2] = "empty"
  /\ log' = [log EXCEPT ![2] = "commit"]
  /\ UNCHANGED <<phase,boot,now,checked,held,seen,outcome,retried,captured,late,cursor,decided,due,sampled,owner,retries,orphan>>
Inspect ==
  /\ phase = "held" /\ (boot \/ now>=due \/ Mode = "Early")
  /\ captured' = checked /\ seen' = log[checked] /\ phase' = "read"
  /\ UNCHANGED <<boot,now,log,checked,held,outcome,retried,late,cursor,decided,due,sampled,owner,retries,orphan>>
StaleInspect ==
  /\ phase="held" /\ retried /\ ~boot /\ captured=1 /\ now>=10
  /\ seen'=log[1] /\ phase'="read"
  /\ UNCHANGED <<boot,now,log,checked,held,outcome,retried,captured,late,cursor,decided,due,sampled,owner,retries,orphan>>
Decide ==
  /\ phase = "read"
  /\ phase' = CASE Mode = "Blind" -> "clear"
                 [] captured # checked /\ Mode = "Stale" -> "clear"
                 [] captured # checked -> "held"
                 [] seen = "empty" -> "offer"
                 [] seen \in {"other","revoke"} -> "rescan"
                 [] seen = "barrier" -> "offline"
                 [] OTHER -> "project"
  /\ captured'=checked
  /\ UNCHANGED <<boot,now,log,checked,held,seen,outcome,retried,late,cursor,decided,due,sampled,owner,retries,orphan>>
AbortLanding ==
  /\ phase = "offer"
  /\ LET won == log[captured] = "empty"
     IN /\ log' = IF won THEN [log EXCEPT ![captured] = "abort"] ELSE log
        /\ phase' = IF Mode = "LostCAS" /\ ~won THEN "clear" ELSE "held"
  /\ UNCHANGED <<boot,now,checked,held,seen,outcome,retried,captured,late,cursor,decided,due,sampled,owner,retries,orphan>>
Project ==
  /\ phase = "project" /\ phase' = "clear" /\ cursor' = checked+1
  /\ outcome' = IF Mode = "WrongWin" THEN "abort" ELSE seen
  /\ UNCHANGED <<boot,now,log,checked,held,seen,retried,captured,late,decided,due,sampled,owner,retries,orphan>>
Clear ==
  /\ phase = "clear" /\ held' = FALSE /\ phase' = "released"
  /\ UNCHANGED <<boot,now,log,checked,seen,outcome,retried,captured,late,cursor,decided,due,sampled,owner,retries,orphan>>
DelayedCommit ==
  /\ phase = "released" /\ phase' = "finished"
  /\ late' = (log[checked] = "empty" \/ (Mode = "Overwrite" /\ log[checked] = "abort"))
  /\ UNCHANGED <<boot,now,log,checked,held,seen,outcome,retried,captured,cursor,decided,due,sampled,owner,retries,orphan>>
Work == ReserveL1 \/ Crash \/ LoseOwner \/ Tick \/ Compete \/ CommitLanding \/ Replay \/ Retry \/ Reject \/ PutBeforeBind \/
        Inspect \/ StaleInspect \/ Decide \/ AbortLanding \/ Project \/ Clear \/ DelayedCommit
Done == phase \in {"finished","offline"}
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"ready","held","read","offer","project","rescan","clear","released","finished","offline"}
  /\ {checked,captured} \subseteq 1..2 /\ {held,retried,boot,late,owner} \subseteq BOOLEAN /\ now \in 8..13 /\ orphan \in BOOLEAN
  /\ retries \in 0..9
  /\ log \in [1..2 -> {"empty","commit","abort","other","revoke","barrier"}]
  /\ seen \in {"none","empty","commit","abort","other","revoke","barrier"}
  /\ outcome \in {"none","commit","abort","rejected"}
  /\ cursor \in 1..3 /\ {decided,sampled} \subseteq 0..11 /\ due \in 0..13
Timely == phase = "read" /\ captured = checked => boot \/ now>=due
Projected == ~held /\ phase#"ready" =>
  /\ captured = checked /\ checked < cursor
  /\ (outcome \in {"commit","abort"} /\ outcome = log[checked]) \/
        (outcome = "rejected" /\ log[checked] \in {"revoke","other"} /\ log[2] = "empty")
\* A later crash may clear owner. At Retry itself the captured
\* owner is stored as a separate observation below.
Fresh == retried => sampled < 10
Owned == ~orphan
Bounded == retries <= 8
Rebound == retried => cursor >= 2 /\ log[1]="other" /\ decided=sampled /\ due=sampled+2
BeforePut == log[2] # "empty" => retried /\ checked = 2
Frozen == phase = "offline" => held
Permanent == ~late
Terminates == <>Done
NoOrphan == ~(phase="finished" /\ outcome="rejected" /\ ~boot /\ ~owner /\ log[1]="other" /\ retries=0)
NoBootOther == ~(phase="finished" /\ boot /\ outcome="rejected" /\ log[1]="other")
NoCap == ~(phase="finished" /\ ~boot /\ owner /\ retries=8 /\ outcome="rejected" /\ log[1]="other")
NoLast == ~(phase="finished" /\ outcome="commit" /\ retried /\ retries=8)
NoAbort == ~(phase = "finished" /\ outcome = "abort" /\ now = 10 /\ ~boot)
NoWin == ~(phase = "finished" /\ outcome = "commit" /\ now = 9 /\ boot)
NoStale == ~(phase = "read" /\ captured # checked /\ seen = "other")
NoCollision == ~(phase = "offer" /\ log[captured] = "commit")
NoRetry == ~(phase = "finished" /\ retried /\ outcome = "commit")
NoBarrier == ~(phase = "offline")
NoReject == ~(phase = "finished" /\ outcome = "rejected" /\ ~boot)
NoRenewal == ~(phase = "finished" /\ retried /\ outcome = "abort" /\ now = 11 /\ ~boot)
NoExpired == ~(phase = "finished" /\ owner /\ ~boot /\ retries = 0 /\ now = 10 /\ log[1]="other" /\ outcome="rejected")
NoStaleAbort == ~(phase = "offer" /\ retried /\ captured # checked)
==============================================================================
