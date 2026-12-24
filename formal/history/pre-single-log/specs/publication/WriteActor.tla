---------------------------- MODULE WriteActor ----------------------------
EXTENDS Naturals, Sequences
CONSTANT Mode

\* Two clients preflight the same absent (Repository, Actor, key). The
\* second hash may agree or differ. Model both one and two WAL commits.
VARIABLES same, wal, tx, locked, sent, lost, restarted, up
vars == <<same,wal,tx,locked,sent,lost,restarted,up>>
Empty == [record |-> FALSE, count |-> 0, outbox |-> 0, session |-> TRUE, ans |-> <<>>]
Init ==
    /\ same \in BOOLEAN /\ wal = Empty /\ tx = Empty /\ locked = FALSE
    /\ sent = {} /\ lost = FALSE /\ restarted = FALSE /\ up = TRUE

Begin ==
    /\ up /\ ~locked /\ Len(wal.ans) < 2
    /\ tx' = wal /\ locked' = TRUE
    /\ UNCHANGED <<same,wal,sent,lost,restarted,up>>

\* Each decision sees earlier writes even within its own batch.
Apply ==
    /\ up /\ locked /\ Len(tx.ans) < 2
    /\ LET seen == IF Mode = "PreflightOnly" THEN FALSE ELSE tx.record
           replay == IF same \/ Mode = "IgnoreDigest" THEN "bytes" ELSE "conflict"
           answer == IF ~tx.session /\ Mode = "SessionFirst" THEN "expired"
                     ELSE IF seen THEN replay ELSE "bytes"
       IN tx' = [record |-> TRUE, session |-> FALSE,
                 count |-> tx.count + (IF seen THEN 0 ELSE 1),
                 outbox |-> tx.outbox + (IF seen \/ Mode = "DropEvent" THEN 0 ELSE 1),
                 ans |-> Append(tx.ans,answer)]
    /\ sent' = IF Mode = "ReplyEarly" THEN sent \cup {Len(tx.ans)+1} ELSE sent
    /\ UNCHANGED <<same,wal,locked,lost,restarted,up>>

Commit ==
    /\ up /\ locked /\ Len(tx.ans) > Len(wal.ans)
    /\ wal' = tx /\ locked' = FALSE
    /\ UNCHANGED <<same,tx,sent,lost,restarted,up>>

Reply ==
    /\ up /\ ~locked /\ DOMAIN wal.ans # sent
    /\ sent' = DOMAIN wal.ans
    /\ UNCHANGED <<same,wal,tx,locked,lost,restarted,up>>

Crash ==
    /\ up /\ up' = FALSE /\ locked' = FALSE /\ tx' = Empty
    /\ lost' = (lost \/ (Len(wal.ans) = 1 /\ 1 \notin sent))
    /\ UNCHANGED <<same,wal,sent,restarted>>
Restart ==
    /\ ~up /\ up' = TRUE /\ restarted' = TRUE
    /\ UNCHANGED <<same,wal,tx,locked,sent,lost>>

Work == Begin \/ Apply \/ Commit \/ Reply
Next == Work \/ Crash \/ Restart
Spec == Init /\ [][Next]_vars /\ WF_vars(Work)
States == [record : BOOLEAN, count : 0..2, outbox : 0..2, session : BOOLEAN,
           ans : UNION {[1..n -> {"bytes","conflict","expired"}] : n \in 0..2}]
TypeOK == /\ {same,locked,lost,restarted,up} \subseteq BOOLEAN
          /\ {tx,wal} \subseteq States /\ sent \subseteq 1..2
DurableReply == sent \subseteq DOMAIN wal.ans
OneEvent == Len(wal.ans) > 0 =>
    wal.record /\ ~wal.session /\ wal.count = 1 /\ wal.outbox = 1
SecondCorrect == Len(wal.ans) = 2 =>
    wal.ans = <<"bytes", IF same THEN "bytes" ELSE "conflict">>
Responds == (<>[]up) => <>(sent = {1,2})
NoGroup == ~(locked /\ wal = Empty /\ Len(tx.ans) = 2)
NoReplay == ~(lost /\ restarted /\ same /\ sent = {1,2})
NoConflict == ~(lost /\ restarted /\ ~same /\ sent = {1,2})
===========================================================================
