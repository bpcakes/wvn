---------------- MODULE IdentityTokenMachine ----------------
EXTENDS Naturals
CONSTANT Mode
\* PS-PROJ-03. Alice starts as the only administrator. Bob may rotate
\* his own key before or after elevation. The delayed command was signed
\* by Bob's initial key. A child token requires a protected live parent.
\* IssuerLoss races the child's request against an issuer-entity
\* revocation. A shared KeyOwner read forces the two requests apart.
VARIABLES alice, bob, activeKey, parentKnown, revoked, runner, delayed, child, receipt, attenuated, issuerLive
v == <<alice,bob,activeKey,parentKnown,revoked,runner,delayed,child,receipt,attenuated,issuerLive>>
Init == issuerLive=TRUE /\ alice=TRUE /\ bob=FALSE /\ activeKey=1 /\ parentKnown \in BOOLEAN
        /\ revoked=FALSE /\ runner=TRUE /\ delayed=0 /\ child=0 /\ receipt=0 /\ attenuated \in BOOLEAN
Done == ~issuerLive /\ ~alice /\ bob /\ activeKey=2 /\ revoked /\ ~runner /\ delayed#0 /\ child#0 /\ receipt#0
Promote ==
  /\ alice /\ ~bob
  /\ bob' = TRUE
  /\ UNCHANGED <<alice,activeKey,parentKnown,revoked,runner,delayed,child,receipt,attenuated,issuerLive>>
Remove ==
  /\ alice /\ (bob \/ Mode="CountKeys")
  /\ alice' = FALSE
  /\ UNCHANGED <<bob,activeKey,parentKnown,revoked,runner,delayed,child,receipt,attenuated,issuerLive>>
Rotate ==
  /\ activeKey=1
  /\ activeKey' = (IF Mode="DropLast" THEN 0 ELSE 2)
  /\ UNCHANGED <<alice,bob,parentKnown,revoked,runner,delayed,child,receipt,attenuated,issuerLive>>
Retire ==
  /\ runner
  /\ runner' = FALSE
  /\ UNCHANGED <<alice,bob,activeKey,parentKnown,revoked,delayed,child,receipt,attenuated,issuerLive>>
Revoke ==
  /\ ~revoked
  /\ revoked' = TRUE
  /\ UNCHANGED <<alice,bob,activeKey,parentKnown,runner,delayed,child,receipt,attenuated,issuerLive>>
ApplyRole ==
  /\ delayed=0 /\ bob /\ (activeKey=1 \/ Mode="ReplayRetired")
  /\ delayed' = (IF bob /\ activeKey=1 THEN 1 ELSE 3)
  /\ UNCHANGED <<alice,bob,activeKey,parentKnown,revoked,runner,child,receipt,attenuated,issuerLive>>
Discard ==
  /\ delayed=0 /\ ~(bob /\ activeKey=1)
  /\ delayed' = 2
  /\ UNCHANGED <<alice,bob,activeKey,parentKnown,revoked,runner,child,receipt,attenuated,issuerLive>>
Authorize ==
  /\ child=0 /\ (parentKnown \/ Mode="AssumeRoot") /\ (~revoked \/ Mode="LeafOnly")
  /\ (attenuated \/ Mode="Widen") /\ issuerLive
  /\ child' = (IF revoked \/ ~parentKnown \/ ~attenuated THEN 3 ELSE 1)
  /\ UNCHANGED <<alice,bob,activeKey,parentKnown,revoked,runner,delayed,receipt,attenuated,issuerLive>>
Deny ==
  /\ child=0 /\ (~issuerLive \/ revoked \/ ~parentKnown \/ ~attenuated)
  /\ child' = 2
  /\ UNCHANGED <<alice,bob,activeKey,parentKnown,revoked,runner,delayed,receipt,attenuated,issuerLive>>
Report ==
  /\ receipt=0
  /\ receipt' = (IF runner THEN 1 ELSE IF Mode="IgnoreRunner" THEN 3 ELSE 2)
  /\ UNCHANGED <<alice,bob,activeKey,parentKnown,revoked,runner,delayed,child,attenuated,issuerLive>>
IssuerLoss ==
  /\ issuerLive
  /\ issuerLive' = FALSE
  /\ child' = (IF Mode="SkipOwner" /\ child=0 /\ ~revoked /\ parentKnown /\ attenuated THEN 3 ELSE child)
  /\ UNCHANGED <<alice,bob,activeKey,parentKnown,revoked,runner,delayed,receipt,attenuated>>
Work == Promote \/ Remove \/ Rotate \/ Retire \/ Revoke \/ ApplyRole \/ Discard \/ Authorize \/ Deny \/ Report \/ IssuerLoss
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK == activeKey \in 0..2 /\ delayed \in 0..3 /\ child \in 0..3 /\ receipt \in 0..3
          /\ {alice,bob,parentKnown,revoked,runner,attenuated,issuerLive} \subseteq BOOLEAN
LiveAdmin == alice \/ bob
Rotation == activeKey#0
SignedCommand == delayed#3
Cascade == child#3
RetiredRunner == receipt#3
Finish == <>Done
NoIssuerFence == ~(~issuerLive /\ child=2 /\ ~revoked /\ parentKnown /\ attenuated)
NoIssuerRace == ~(~issuerLive /\ child=1 /\ ~revoked)
NoHandover == ~(Done /\ delayed=1 /\ child=1)
NoFenced == ~(revoked /\ parentKnown /\ child=2)
NoOldKey == ~(bob /\ activeKey=2 /\ delayed=2)
NoIncomplete == ~(~parentKnown /\ child=2 /\ ~revoked)
NoLate == receipt#2
NoWider == ~(issuerLive /\ child=2 /\ ~revoked /\ parentKnown /\ ~attenuated)
===========================================================================
