----------------------------- MODULE Heads -----------------------------
EXTENDS Naturals, FiniteSets
\* PS-MUT-PUB-01. The expectation is the current comparison set. Parents
\* are causal Evolog predecessors. A retry may refresh only the former.
\* The calling fold also checks freshness, authorization and head limits.
AfterPublish(live, parents, fresh) == (live \ parents) \cup {fresh}
CanReconcile(live, expected, parents) ==
    /\ Cardinality(live) > 1
    /\ live = expected
    /\ live \subseteq parents
ApprovedHead(live, revision) == live = {revision}

\* A delayed edit based on 0 arrives after revision 1. Its parents do
\* not consume revision 1. A new review can follow reconciliation at 3.
Diverged == AfterPublish({1}, {0}, 2)
Resolved == AfterPublish(Diverged, Diverged, 3)
HeadLaw ==
    /\ Diverged = {1, 2}
    /\ ~ApprovedHead(Diverged, 1)
    /\ ~CanReconcile(Diverged, {1}, Diverged)
    /\ ~CanReconcile(Diverged, Diverged, {1})
    /\ CanReconcile(Diverged, Diverged, Diverged)
    /\ CanReconcile(Diverged, Diverged, {0, 1, 2})
    /\ AfterPublish(Diverged, {0, 1, 2}, 3) = {3}
    /\ ApprovedHead(Resolved, 3)
    /\ \A live, expected, parents \in SUBSET {0, 1, 2} :
          CanReconcile(live, expected, parents) =>
              /\ live = expected
              /\ AfterPublish(live, parents, 3) = {3}
===========================================================================
