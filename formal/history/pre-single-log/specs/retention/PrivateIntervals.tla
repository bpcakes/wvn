---------------------------- MODULE PrivateIntervals ----------------------------
EXTENDS Naturals
CONSTANT Mode
\* Two intervals. Renew and transfer use one live authority view.
\* A local copy is invisible until COMPLETE. sharded MUT-S07-01 requires
\* startup cleanup or quarantine. ExportRecovery also exercises reset.
VARIABLES kind, phase, pin, authorized, stop, private, temp, exposed, certified, error, crash
v == <<kind,phase,pin,authorized,stop,private,temp,exposed,certified,error,crash>>
Init ==
  /\ kind \in {"file","stream"} /\ phase = "pre"
  /\ pin = TRUE /\ authorized = TRUE /\ stop = FALSE /\ private = FALSE
  /\ temp = 0 /\ exposed = 0 /\ certified = 0 /\ error = FALSE /\ crash = FALSE
Busy == phase \in {"pre","read","post","seal"}
Expire ==
  /\ Busy /\ pin /\ pin' = FALSE
  /\ UNCHANGED <<kind,phase,authorized,stop,private,temp,exposed,certified,error,crash>>
Revoke ==
  /\ Busy /\ kind = "stream" /\ authorized /\ authorized' = FALSE
  /\ UNCHANGED <<kind,phase,pin,stop,private,temp,exposed,certified,error,crash>>
Cancel ==
  /\ Busy /\ ~stop /\ stop' = TRUE
  /\ UNCHANGED <<kind,phase,pin,authorized,private,temp,exposed,certified,error,crash>>
Start ==
  /\ phase = "pre" /\ pin /\ authorized /\ ~stop /\ phase' = "read"
  /\ UNCHANGED <<kind,pin,authorized,stop,private,temp,exposed,certified,error,crash>>
Read ==
  /\ phase = "read" /\ phase' = "post" /\ private' = TRUE
  /\ exposed' = IF Mode = "Early" /\ kind = "stream" THEN exposed+1 ELSE exposed
  /\ UNCHANGED <<kind,pin,authorized,stop,temp,certified,error,crash>>
Renew ==
  /\ phase = "post" /\ (pin \/ Mode = "Expired")
  /\ (authorized \/ Mode = "Revoked") /\ (~stop \/ Mode = "Cancelled")
  /\ certified' = IF pin /\ authorized /\ ~stop THEN certified+1 ELSE certified
  /\ exposed' = IF kind = "stream" \/ Mode = "Partial" THEN certified+1 ELSE exposed
  /\ temp' = IF kind = "file" THEN temp+1 ELSE temp
  /\ phase' = IF certified=0 THEN "pre" ELSE IF kind="file" THEN "seal" ELSE "done"
  /\ private' = FALSE
  /\ UNCHANGED <<kind,pin,authorized,stop,error,crash>>
Seal ==
  /\ phase = "seal" /\ ~stop /\ phase' = "done" /\ exposed' = temp /\ temp' = 0
  /\ UNCHANGED <<kind,pin,authorized,stop,private,certified,error,crash>>
Fail ==
  /\ Busy /\ phase' = "cleanup" /\ private' = FALSE
  /\ error' = (kind = "stream" /\ Mode # "Silent")
  /\ UNCHANGED <<kind,pin,authorized,stop,temp,exposed,certified,crash>>
Crash ==
  /\ Busy /\ phase' = "restart" /\ private' = FALSE /\ crash' = TRUE
  /\ UNCHANGED <<kind,pin,authorized,stop,temp,exposed,certified,error>>
Restart ==
  /\ phase = "restart" /\ phase' = IF Mode = "Abandon" THEN "failed" ELSE "cleanup"
  /\ UNCHANGED <<kind,pin,authorized,stop,private,temp,exposed,certified,error,crash>>
Discard ==
  /\ phase = "cleanup" /\ phase' = "failed"
  /\ temp' = IF Mode = "Leak" THEN temp ELSE 0
  /\ UNCHANGED <<kind,pin,authorized,stop,private,exposed,certified,error,crash>>
Blocked ==
  /\ phase = "cleanup" /\ temp>0 /\ phase' = "offline"
  /\ UNCHANGED <<kind,pin,authorized,stop,private,temp,exposed,certified,error,crash>>
Work == Expire \/ Revoke \/ Cancel \/ Start \/ Read \/ Renew \/ Seal \/ Fail \/ Crash \/ Restart \/ Discard \/ Blocked
Done == phase \in {"done","failed","offline"}
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ kind \in {"file","stream"} /\ {pin,authorized,stop,private,error,crash} \subseteq BOOLEAN
  /\ {temp,exposed,certified} \subseteq 0..2
  /\ Busy \/ Done \/ phase \in {"restart","cleanup"}
Protected == exposed <= certified /\ temp <= certified
Whole == kind="file" /\ exposed>0 => phase="done" /\ exposed=2
Clean == (phase \in {"done","failed"} => temp=0) /\ (Done => ~private)
Explicit == (kind="stream" /\ phase="failed" /\ ~crash) => error
Terminates == <>Done
NoSeal == ~(phase="done" /\ kind="file" /\ exposed=2)
NoExpiry == ~(phase="failed" /\ kind="stream" /\ error /\ ~pin /\ exposed=1)
NoInterrupted == ~(phase="failed" /\ kind="file" /\ crash /\ certified=1)
NoRevoked == ~(phase="failed" /\ kind="stream" /\ ~authorized /\ exposed=1 /\ error)
NoOffline == ~(phase="offline" /\ temp=2 /\ exposed=0)
NoFull == ~(phase="done" /\ kind="stream" /\ exposed=2)
==============================================================================
