--------------------------- MODULE LandingJournal ---------------------------
EXTENDS Naturals, Sequences
CONSTANT Mode
\* L1 binds the window to its checked Repository frame prefix.
\* A signer revocation before L2 must force collision and revalidation.
\* One signer, one fixed landing_id, one pending transport, one Barrier.
VARIABLES phase, headOK, log, slot, wire, ack, refused, tip, replayed, crashed
v == <<phase,headOK,log,slot,wire,ack,refused,tip,replayed,crashed>>
Seen(x) == \E i \in DOMAIN log : log[i] = x
Won == Seen("commit")
Done == phase = "done" /\ wire = 0

Init ==
  /\ phase = "check" /\ headOK = TRUE /\ log = <<>> /\ slot = 0 /\ wire = 0
  /\ ack = FALSE /\ refused = FALSE /\ tip = FALSE /\ replayed = FALSE /\ crashed = FALSE
Edit ==
  /\ headOK /\ (phase = "check" \/ (Mode = "Unlock" /\ phase \in {"hold","sent"}))
  /\ headOK' = FALSE
  /\ UNCHANGED <<phase,log,slot,wire,ack,refused,tip,replayed,crashed>>
Reserve ==
  /\ phase = "check"
  /\ phase' = IF headOK THEN "hold" ELSE "refused"
  /\ slot' = IF headOK THEN Len(log)+1 ELSE 0
  /\ log' = IF ~headOK /\ Mode = "AppendFirst" THEN Append(log,"commit") ELSE log
  /\ refused' = ~headOK
  /\ UNCHANGED <<headOK,wire,ack,tip,replayed,crashed>>
Compete ==
  /\ phase \in {"hold","sent"} /\ log = <<>>
  /\ \E op \in {"other","revoke"} : log' = Append(log,op)
  /\ UNCHANGED <<phase,headOK,slot,wire,ack,refused,tip,replayed,crashed>>
Send ==
  /\ phase = "hold" /\ phase' = "sent"
  /\ wire' = IF Mode = "ChooseLateSlot" THEN Len(log)+1 ELSE slot
  /\ UNCHANGED <<headOK,log,slot,ack,refused,tip,replayed,crashed>>
\* A delayed PUT can arrive while offline or after a local timeout.
Deliver ==
  /\ wire # 0 /\ wire' = 0
  /\ log' = IF wire = Len(log)+1 \/ (Seen("barrier") /\ Mode = "OldWriter")
            THEN Append(log,"commit") ELSE log
  /\ UNCHANGED <<phase,headOK,slot,ack,refused,tip,replayed,crashed>>
Retry ==
  /\ phase = "sent" /\ wire = 0 /\ ~Won /\ slot <= Len(log)
  /\ ~Seen("revoke") \/ Mode = "SkipRevalidation"
  /\ slot' = Len(log)+1 /\ phase' = "hold"
  /\ UNCHANGED <<headOK,log,wire,ack,refused,tip,replayed,crashed>>
Abort ==
  /\ phase \in {"hold","sent"} /\ ~Won /\ phase' = "aborted"
  /\ log' = IF Mode = "UnfencedAbort" THEN log ELSE Append(log,"abort")
  /\ refused' = TRUE
  /\ UNCHANGED <<headOK,slot,wire,ack,tip,replayed,crashed>>
Project ==
  /\ phase = "sent" /\ Won /\ phase' = "local"
  /\ tip' = (Mode # "AckBeforeWAL") /\ ack' = (Mode = "AckBeforeWAL")
  /\ UNCHANGED <<headOK,log,slot,wire,refused,replayed,crashed>>
Reply ==
  /\ phase = "local" /\ phase' = "answered" /\ ack' = TRUE
  /\ UNCHANGED <<headOK,log,slot,wire,refused,tip,replayed,crashed>>
\* Restore after any durable L1, including a failed L3 or a lost response.
Offline ==
  /\ phase \notin {"check","offline","install","done"} /\ phase' = "offline"
  /\ crashed' = (phase = "sent" /\ Won)
  /\ UNCHANGED <<headOK,log,slot,wire,ack,refused,tip,replayed>>
Barrier ==
  /\ phase = "offline" /\ phase' = "install" /\ log' = Append(log,"barrier")
  /\ UNCHANGED <<headOK,slot,wire,ack,refused,tip,replayed,crashed>>
Restore ==
  /\ phase = "install" /\ phase' = "done" /\ replayed' = (Won /\ Mode # "IgnoreCommit")
  /\ UNCHANGED <<headOK,log,slot,wire,ack,refused,tip,crashed>>
Work == Edit \/ Reserve \/ Compete \/ Send \/ Retry \/ Abort \/ Project \/ Reply
        \/ Offline \/ Barrier \/ Restore
Next == Work \/ Deliver \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work) /\ WF_v(Deliver)
TypeOK ==
  /\ phase \in {"check","hold","sent","local","answered","refused","aborted","offline","install","done"}
  /\ {headOK,ack,refused,tip,replayed,crashed} \subseteq BOOLEAN
  /\ slot \in 0..2 /\ wire \in 0..2 /\ Len(log) <= 4
  /\ \A i \in DOMAIN log : log[i] \in {"commit","abort","other","revoke","barrier"}
Frozen == phase \in {"hold","sent"} => headOK
NoRejectedRecord == phase = "refused" => log = <<>>
NoLateCommit == refused => ~Won
NoSplit == ~(Won /\ Seen("abort"))
CurrentSigner == Won => ~Seen("revoke")
BeforeBarrier == \A i,j \in DOMAIN log : (log[i] = "commit" /\ log[j] = "barrier") => i < j
DurableReply == ack => Won /\ tip
Restored == phase = "done" => replayed = Won
Settles == <>Done
NoReject == ~(Done /\ ~headOK /\ refused /\ ~replayed)
NoAbortRace == ~(phase = "aborted" /\ wire # 0 /\ Seen("abort"))
NoRetrySuccess == ~(Done /\ ack /\ replayed /\ Seen("other") /\ slot = 2)
NoCrashSuccess == ~(Done /\ crashed /\ ~ack /\ replayed)
NoRevokedRefusal == ~(Done /\ Seen("revoke") /\ Seen("abort") /\ ~replayed)
NoLostRace == ~(Done /\ ~ack /\ ~refused /\ ~replayed /\ slot = 1)
==============================================================================
