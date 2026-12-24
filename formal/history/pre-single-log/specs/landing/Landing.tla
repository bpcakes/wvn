--------------------------- MODULE Landing ---------------------------
EXTENDS Integers, FiniteSets, Sequences
CONSTANT Mode

\* One Landing decision for one Branch. The expected tip and policy are 0.
\* Both Checks share check_spec_digest. The candidate tightens max_age_ms from 24h to 1h.
\* Age is in hours relative to settlement. -1 is a future-dated Receipt.
Revisions == {"reviewed", "prose", "verified", "manual", "mixed", "conflict", "unsigned", "outdated", "chained", "wrongTip"}
Tree(r) == IF r = "manual" THEN "verified" ELSE r
\* The "outdated" Revision was approved on a predecessor before the decision was queued.
Base(r) == IF r = "outdated" THEN -1 ELSE 0
Residual(r) ==
    CASE r = "verified" -> <<"tier2">>
      [] r = "prose" -> <<"prose">>
      [] r = "wrongTip" -> <<"tier2">>
      [] r = "manual" -> <<"untagged">>
      [] r = "mixed" -> <<"assertion", "tier1">>
      [] OTHER -> <<>>
Permitted == {"prose","tier1","tier2"}
Evidence == {"shared", "oldOnly", "newOnly", "separate", "otherPlatform", "none"}
Ages == {-1, 0, 1, 2, 24, 25}
VARIABLES expected, heads, tip, policy, age, evidence, tainted, outcome
vars == <<expected, heads, tip, policy, age, evidence, tainted, outcome>>

Issue ==
    /\ expected \in Revisions /\ heads = {expected}
    /\ tip = 0 /\ policy = 0 /\ age \in {-1, 0} /\ evidence \in Evidence
    /\ tainted = FALSE /\ outcome = "waiting"

Replace ==
    /\ outcome = "waiting"
    /\ \E r \in Revisions : heads' = {r} /\ heads' # heads
    /\ UNCHANGED <<expected, tip, policy, age, evidence, tainted, outcome>>
Diverge ==
    /\ outcome = "waiting"
    /\ Cardinality(heads) = 1
    /\ \E r \in Revisions \ heads : heads' = heads \cup {r}
    /\ UNCHANGED <<expected, tip, policy, age, evidence, tainted, outcome>>
Advance ==
    /\ outcome = "waiting"
    /\ tip = 0 /\ tip' = 1
    /\ UNCHANGED <<expected, heads, policy, age, evidence, tainted, outcome>>
ChangePolicy ==
    /\ outcome = "waiting"
    /\ policy = 0 /\ policy' = 1
    /\ UNCHANGED <<expected, heads, tip, age, evidence, tainted, outcome>>
Tick ==
    /\ outcome = "waiting"
    /\ age < 25 /\ age' = IF age = 2 THEN 24 ELSE age + 1
    /\ UNCHANGED <<expected, heads, tip, policy, evidence, tainted, outcome>>
Revoke ==
    /\ outcome = "waiting"
    /\ ~tainted /\ tainted' = TRUE
    /\ UNCHANGED <<expected, heads, tip, policy, age, evidence, outcome>>

\* The enumerated direct projection fails on the discarded-base case.
\* A second clean incremental merge cannot discharge this test.
TransferOK ==
    LET edits == Residual(expected) IN
    /\ expected # "unsigned" \/ Mode = "EmptyChain"
    /\ expected # "chained" \/ Mode = "ChainRestacks"
    /\ expected # "wrongTip" \/ Mode = "IgnoreRegenTip"
    /\ IF Mode = "LastStep" /\ Len(edits) > 0
       THEN edits[Len(edits)] \in Permitted
       ELSE \A i \in DOMAIN edits : edits[i] \in Permitted

HeadOK ==
    IF Mode = "SameTree"
    THEN Cardinality(heads) = 1 /\ {Tree(r) : r \in heads} = {Tree(expected)}
    ELSE heads = {expected}

\* Available successful Receipts all ran on platform A. Two Receipts can
\* independently satisfy the policies even when neither passes both.
Environments ==
    CASE evidence = "separate" -> {"oldOnly", "newOnly"}
      [] evidence = "otherPlatform" -> {"shared"}
      [] evidence = "none" -> {}
      [] OTHER -> {evidence}

Receipts == {[env |-> e, platform |-> "A"] : e \in Environments}
CandidatePlatform == IF evidence = "otherPlatform" THEN "B" ELSE "A"

BaseOK == Base(expected) = 0 \/ Mode = "TicketOnly"
OldOK(r) == r.platform = "A" /\ r.env \in {"shared", "oldOnly"} /\ 0 <= age /\ age <= 24
NewOK(r) ==
    /\ r.env \in {"shared", "newOnly"}
    /\ r.platform = CandidatePlatform \/ Mode = "DigestOnly"
    /\ 0 <= age /\ (age <= 1 \/ Mode = "OldTTL")

CanLand ==
    /\ HeadOK /\ (tip = 0 \/ Mode = "StaleTip") /\ policy = 0
    /\ BaseOK
    /\ expected # "conflict" \/ Mode = "AllowConflict"
    /\ TransferOK
    /\ \E r \in Receipts : OldOK(r)
    /\ \E r \in Receipts : NewOK(r)
    /\ Mode # "SingleReceipt" \/ (\E r \in Receipts : OldOK(r) /\ NewOK(r))
    /\ Mode # "RefuseFresh" \/ age > 0
    /\ ~tainted

\* The terminal state retains the exact inputs to Landing for the oracle.
Decide ==
    /\ outcome = "waiting"
    /\ outcome' = IF CanLand THEN "landed" ELSE "refused"
    /\ UNCHANGED <<expected, heads, tip, policy, age, evidence, tainted>>

Next ==
    \/ Decide \/ Replace \/ Diverge \/ Advance \/ ChangePolicy \/ Tick \/ Revoke
    \/ outcome # "waiting" /\ UNCHANGED vars
Spec == Issue /\ [][Next]_vars /\ WF_vars(Decide)

TypeOK ==
    /\ expected \in Revisions /\ heads \subseteq Revisions
    /\ {tip, policy} \subseteq 0..1 /\ age \in Ages /\ evidence \in Evidence
    /\ tainted \in BOOLEAN /\ outcome \in {"waiting", "landed", "refused"}

\* Independent oracles use the enumerated outcomes.
ExactRevision == outcome = "landed" => heads = {expected}
CurrentBase == outcome = "landed" => (tip = 0 /\ policy = 0 /\ expected # "outdated")
ConflictFree == outcome = "landed" => expected # "conflict"
ApprovedLineage == outcome = "landed" => expected \in {"reviewed", "prose", "verified", "outdated", "conflict"}
ValidEvidence == age \in {0, 1} /\ evidence \in {"shared", "separate"} /\ ~tainted
FreshForBoth == outcome = "landed" => ValidEvidence
AcceptEligible ==
    (heads = {expected} /\ tip = 0 /\ policy = 0 /\ ValidEvidence /\
     expected \in {"reviewed", "prose", "verified"}) => outcome # "refused"
EventuallyDecided == <>(outcome # "waiting")
NoProse == ~(outcome = "landed" /\ expected = "prose")
NoLandingWitness == ~(outcome = "landed" /\ expected = "verified" /\ age = 1)
=====================================================================
