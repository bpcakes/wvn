---------------------------- MODULE ExportRecovery ----------------------------
EXTENDS Naturals
CONSTANT Mode
\* sharded MUT-S07-01. The last private interval and a distinct sealing renewal.
\* temp and complete are in different parent directories. After a successful
\* rename but before the last directory flush, crash may recover either
\* namespace. Only the durable Finish acknowledges success. Startup has
\* no authority to remove any complete directory.
VARIABLES kind, phase, auth, live, cancel, temp, exposed, certified, complete,
          terminal, removed, stopped, crashed, sealed, parent, flushed, ack
v == <<kind, phase, auth, live, cancel, temp, exposed, certified, complete,
       terminal, removed, stopped, crashed, sealed, parent, flushed, ack>>
Init ==
  /\ kind \in {"file","stream"} /\ phase="private"
  /\ auth=TRUE /\ live=TRUE /\ cancel=FALSE /\ exposed=FALSE /\ certified=FALSE /\ complete=FALSE
  /\ temp = (kind="file") /\ terminal="none" /\ removed=FALSE /\ stopped=FALSE /\ crashed=FALSE
  /\ sealed=FALSE /\ parent=0 /\ flushed=FALSE /\ ack=FALSE
Active == phase \in {"private","pending","ready","flushed","sealing","sealed"}
Good == auth /\ live /\ ~cancel
Cancel ==
  /\ Active /\ ~cancel /\ cancel'=TRUE
  /\ UNCHANGED <<kind,phase,auth,live,temp,exposed,certified,complete,terminal,removed,stopped,
                 crashed,sealed,parent,flushed,ack>>
Revoke ==
  /\ Active /\ auth /\ auth'=FALSE
  /\ UNCHANGED <<kind,phase,live,cancel,temp,exposed,certified,complete,terminal,removed,stopped,
                 crashed,sealed,parent,flushed,ack>>
Expire ==
  /\ Active /\ live /\ live'=FALSE
  /\ UNCHANGED <<kind,phase,auth,cancel,temp,exposed,certified,complete,terminal,removed,stopped,
                 crashed,sealed,parent,flushed,ack>>
Savepoint ==
  /\ phase="private" /\ Good /\ phase'="pending"
  /\ exposed'=(Mode="SavepointRelease")
  /\ UNCHANGED <<kind,auth,live,cancel,temp,certified,complete,terminal,removed,stopped,crashed,
                 sealed,parent,flushed,ack>>
GroupWalCommit ==
  /\ phase="pending" /\ (Good \/ Mode="StaleAuthorization")
  /\ phase'="ready" /\ certified'=Good
  /\ UNCHANGED <<kind,auth,live,cancel,temp,exposed,complete,terminal,removed,stopped,crashed,
                 sealed,parent,flushed,ack>>
Flush ==
  /\ kind="file" /\ phase="ready" /\ Good /\ phase'="flushed" /\ flushed'=TRUE
  /\ UNCHANGED <<kind,auth,live,cancel,temp,exposed,certified,complete,terminal,removed,stopped,
                 crashed,sealed,parent,ack>>
SealSavepoint ==
  /\ kind="file" /\ (phase="flushed" \/ (Mode="SkipFlush" /\ phase="ready"))
  /\ Good /\ phase'="sealing"
  /\ UNCHANGED <<kind,auth,live,cancel,temp,exposed,certified,complete,terminal,removed,stopped,
                 crashed,sealed,parent,flushed,ack>>
SealCommit ==
  /\ phase="sealing" /\ Good /\ phase'="sealed" /\ sealed'=TRUE
  /\ UNCHANGED <<kind,auth,live,cancel,temp,exposed,certified,complete,terminal,removed,stopped,
                 crashed,parent,flushed,ack>>
Release ==
  /\ IF kind="file" THEN phase="sealed" \/ (Mode="SkipFinal" /\ phase="flushed")
                      ELSE phase="ready"
  /\ (Good \/ Mode="LateRelease") /\ phase'=(IF kind="file" THEN "published" ELSE "done")
  /\ exposed'=TRUE /\ temp'=FALSE /\ complete'=(kind="file")
  /\ live'=(kind="file" /\ live) /\ stopped'=~Good
  /\ UNCHANGED <<kind,auth,cancel,certified,terminal,removed,crashed,sealed,parent,flushed,ack>>
ParentFlush ==
  /\ phase="published" /\ parent<2 /\ parent'=parent+1
  /\ UNCHANGED <<kind,phase,auth,live,cancel,temp,exposed,certified,complete,terminal,
                 removed,stopped,crashed,sealed,flushed,ack>>
Finish ==
  /\ phase="published" /\ (parent=2 \/ Mode="EarlyAck")
  /\ phase'="acknowledged" /\ live'=FALSE /\ ack'=TRUE
  /\ UNCHANGED <<kind,auth,cancel,temp,exposed,certified,complete,terminal,removed,stopped,crashed,
                 sealed,parent,flushed>>
Close ==
  /\ phase="acknowledged" /\ phase'="done"
  /\ UNCHANGED <<kind,auth,live,cancel,temp,exposed,certified,complete,terminal,removed,stopped,
                 crashed,sealed,parent,flushed,ack>>
Stop == \E socketOK \in BOOLEAN:
    /\ Active /\ live'=FALSE /\ stopped'=TRUE /\ phase'=IF kind="file" THEN "sweep" ELSE "error"
    /\ terminal'=IF kind="file" THEN "none" ELSE IF socketOK THEN "error"
                   ELSE IF Mode="Silent" THEN "none" ELSE "reset"
    /\ UNCHANGED <<kind,auth,cancel,temp,exposed,certified,complete,removed,crashed,sealed,parent,
                   flushed,ack>>
ParentFailure ==
  /\ phase="published" /\ parent<2 /\ phase'="quarantine" /\ live'=FALSE
  /\ UNCHANGED <<kind,auth,cancel,temp,exposed,certified,complete,removed,stopped,crashed,sealed,
                 parent,flushed,ack,terminal>>
Crash == \E rollback \in BOOLEAN:
  /\ ~crashed /\ (Active \/ phase \in {"sweep","published","acknowledged"})
  /\ rollback => (phase="published" /\ parent<2)
  /\ crashed'=TRUE /\ phase'="sweep" /\ live'=FALSE
  /\ temp'=(temp \/ rollback) /\ complete'=(complete /\ ~rollback)
  /\ UNCHANGED <<kind,auth,cancel,exposed,certified,terminal,removed,stopped,sealed,parent,flushed,ack>>
Sweep == \E ok \in BOOLEAN:
    /\ phase="sweep" /\ (temp \/ ok)
    /\ temp'=(temp /\ ~ok) /\ removed'=(complete /\ Mode="AliasSweep")
    /\ phase'=IF ok THEN "swept" ELSE IF Mode="ServeResidue" THEN "reopened" ELSE "quarantine"
    /\ UNCHANGED <<kind,auth,live,cancel,exposed,certified,complete,terminal,stopped,crashed,
                   sealed,parent,flushed,ack>>
SweepFlush == \E ok \in BOOLEAN:
    /\ phase="swept" /\ phase'=IF ok \/ Mode="IgnoreFlush" THEN "reopened" ELSE "quarantine"
    /\ parent'=IF ok THEN parent ELSE 3
    /\ UNCHANGED <<kind,auth,live,cancel,temp,exposed,certified,complete,terminal,removed,stopped,
                   crashed,sealed,flushed,ack>>
Final == phase \in {"error","done","quarantine","reopened"}
Work == Cancel \/ Revoke \/ Expire \/ Savepoint \/ GroupWalCommit \/ Flush \/ SealSavepoint
        \/ SealCommit \/ Release \/ ParentFlush \/ Finish \/ Close \/ Stop \/ ParentFailure \/ Crash
        \/ Sweep \/ SweepFlush
Next == Work \/ (Final /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ kind \in {"file","stream"} /\ (Active \/ Final \/ phase \in {"sweep","swept","published","acknowledged"})
  /\ terminal \in {"none","error","reset"} /\ parent \in 0..3
  /\ {auth,live,cancel,temp,exposed,certified,complete,removed,stopped,crashed,sealed,flushed,ack}
       \subseteq BOOLEAN
Checked == phase="ready" => certified
Certified == exposed => certified
Flushed == exposed /\ kind="file" => flushed
FinalRenewal == complete => sealed
AckDurable == ack => complete /\ parent>=2
NoLate == stopped => ~exposed
Terminal == phase="error" => terminal \in {"error","reset"}
Quarantine == phase="reopened" => ~temp
Clean == parent=3 => phase="quarantine"
Kept == ~removed
ClosedPin == Final => ~live
Terminates == <>Final
NoReset == ~(phase="error" /\ terminal="reset" /\ certified)
NoSibling == ~(phase="error" /\ ~auth /\ terminal="error" /\ ~certified)
NoQuarantine == ~(crashed /\ temp /\ phase="quarantine")
NoRollback == ~(phase="reopened" /\ stopped /\ ~crashed /\ ~certified)
NoComplete == ~(phase="reopened" /\ crashed /\ complete /\ exposed /\ ack)
NoStream == ~(kind="stream" /\ phase="done" /\ exposed)
NoCancelled == ~(phase="error" /\ cancel /\ certified)
NoUndoRename == ~(crashed /\ ~complete /\ exposed /\ temp /\ phase="sweep")
NoParentFailure == ~(phase="quarantine" /\ complete /\ ~crashed)
NoSweepFailure == ~(parent=3 /\ ~temp /\ phase="quarantine")
NoLateSibling == ~(phase="sweep" /\ stopped /\ ~auth /\ flushed /\ ~sealed)
==============================================================================
