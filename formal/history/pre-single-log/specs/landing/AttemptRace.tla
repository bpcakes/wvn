---------------------------- MODULE AttemptRace ----------------------------
EXTENDS Naturals, FiniteSets
CONSTANT Mode
\* Fixed healthy actual predecessor and one live parent with two descendants.
\* One retry. 1/2 fail, 3 passes, 4 duplicates 1. 5 binds another base,
\* 6 a retired admission. 7 supplies an independently verified Receipt.
\* This finite inbox guarantees drainage, not general MergeTrain progress.
VARIABLES inbox, ledger, reusable, evicted, emitted, repeated, stale, afterPass, afterReuse
v == <<inbox,ledger,reusable,evicted,emitted,repeated,stale,afterPass,afterReuse>>
Init ==
  /\ inbox=1..7 /\ ledger={} /\ reusable=FALSE /\ evicted=FALSE /\ emitted=0
  /\ repeated=FALSE /\ stale=FALSE /\ afterPass=FALSE /\ afterReuse=FALSE
Move(msg) ==
  LET id == IF msg=4 THEN 1 ELSE msg
      old == id \in ledger
      other == id \in {5,6}
      valid == (~other \/ (id=5 /\ Mode="WrongBase") \/ (id=6 /\ Mode="OldQueue"))
      count == /\ ~evicted /\ valid /\ (~old \/ Mode="CountDuplicate")
               /\ (id=3 \/ ((3 \notin ledger \/ Mode="MissPass") /\ (~reusable \/ Mode="OmitReuse")))
      updated == IF count THEN ledger \cup {id} ELSE ledger
      threshold == Cardinality(updated \ {3}) >= (IF Mode="Short" THEN 1 ELSE 2)
      remove == count /\ id#3 /\ threshold
  IN
  /\ msg \in inbox /\ inbox'=inbox \ {msg}
  /\ ledger'=updated /\ evicted'=(evicted \/ remove)
  /\ emitted'=emitted + (IF remove THEN (IF Mode="DropDescendant" THEN 2 ELSE 3)
                          ELSE IF ~count /\ Mode="Notify" THEN 1 ELSE 0)
  /\ repeated'=(repeated \/ (count /\ old))
  /\ stale'=(stale \/ (count /\ other))
  /\ afterPass'=(afterPass \/ (count /\ 3 \in ledger))
  /\ afterReuse'=(afterReuse \/ (count /\ id#3 /\ reusable))
  /\ UNCHANGED reusable
FailOne == 1 \in inbox /\ Move(1)
FailTwo == 2 \in inbox /\ Move(2)
Pass == 3 \in inbox /\ Move(3)
Duplicate == 4 \in inbox /\ Move(4)
Wrong == 5 \in inbox /\ Move(5)
Retired == 6 \in inbox /\ Move(6)
Receipt ==
  /\ 7 \in inbox /\ inbox'=inbox \ {7} /\ reusable'=TRUE
  /\ UNCHANGED <<ledger,evicted,emitted,repeated,stale,afterPass,afterReuse>>
Done == inbox={}
Work == FailOne \/ FailTwo \/ Pass \/ Duplicate \/ Wrong \/ Retired \/ Receipt
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ inbox \subseteq 1..7 /\ ledger \subseteq 1..6 /\ emitted \in 0..10
  /\ {reusable,evicted,repeated,stale,afterPass,afterReuse} \subseteq BOOLEAN
Once == ~repeated
Base == 5 \notin ledger
Admission == 6 \notin ledger
PassVeto == ~afterPass
ReceiptVeto == ~afterReuse
Retries == evicted => {1,2} \subseteq ledger
Atomic == evicted => emitted=3
Quiet == ~evicted => emitted=0
Correct == Mode="Safe" => /\ ~stale /\ (evicted = (ledger = {1,2}))
                          /\ (3 \in ledger => ~evicted)
Terminates == <>Done
NoEvict == ~(Done /\ evicted)
NoNoRows == ~(ledger={} /\ ~evicted /\ inbox={3})
NoFlake == ~(Done /\ ledger={1,3})
NoPass == ~(Done /\ ledger={3})
NoReverse == ~(inbox={1,3,5,6,7} /\ evicted)
NoReplay == ~(inbox={2,3,5,6,7} /\ ledger={1})
NoVeto == ~(inbox={3} /\ ledger={1} /\ reusable /\ ~evicted)
NoPassedFirst == ~(inbox={5,6,7} /\ ledger={2,3} /\ ~evicted)
==============================================================================
