import AttemptProof
/- Negative control for sharded MUT-QUE-03. Route with a permanent Passed
   veto to expose the stall. LiveAttempt.route is the active rule. -/
namespace Wvn.PassLifetime
open AttemptLedger AttemptProof CheckDecision

def aligned (t : FailureSet.Target) (p : Policy) (s : Snapshot) :=
  decide (t.entry.repo = p.key.repo ∧ t.check = p.key.checkId ∧ t.digest = p.key.spec ∧
          t.baseTree = s.base ∧ t.candidate = s.candidate)

inductive Incoming where
  | report (r : Record)
  | infraError | uncertain

inductive Decision where
  | recovery | unchanged | stored | evicted
  deriving DecidableEq

def route (key : Option QueueAdmission.Key) (t : FailureSet.Target) (tip : Nat) (healthy : Bool)
    (p : Policy) (s : Snapshot) (receipts : List Row) (xs : Ledger) :
    Incoming → Ledger × Decision
  | .report r =>
    if aligned t p s then
      let (next,fire) := deliver key t tip healthy (satisfied p s receipts) xs r
      (next,if fire then .evicted else if next = xs then .unchanged else .stored)
    else (xs,.unchanged)
  | _ => (xs,.recovery)

theorem neverCount :
    route k t tip b p s rows xs .infraError = (xs,.recovery) ∧
    route k t tip b p s rows xs .uncertain = (xs,.recovery) := ⟨rfl,rfl⟩

theorem veto (failed : r.passed = false)
    (blocked : pass t xs = true ∨ ∃ e ∈ rows, Eligible p s e) :
    route k t tip b p s rows xs (.report r) = (xs,.unchanged) := by
  have yes : pass t xs = true ∨ satisfied p s rows = true := blocked.imp_right anyRow.mpr
  have no := lateFailure (key := k) (tip := tip) (b := b) failed yes
  simp [route,no]

theorem fresh (fire : (route k t tip b p s rows xs (.report r)).2 = .evicted) :
    aligned t p s = true ∧ k = some t.entry ∧ tip = t.baseRev ∧ b = true ∧
    (∀ e ∈ rows, ¬Eligible p s e) ∧ pass t (r :: xs) = false ∧
    t.retries + 1 ≤ (matching t false (r :: xs)).length := by
  simp only [route] at fire
  split at fire
  · rename_i same
    have d : (deliver k t tip b (satisfied p s rows) xs r).2 = true := by
      cases h : deliver k t tip b (satisfied p s rows) xs r with
      | mk next flag =>
        cases flag
        · simp [h] at fire
          split at fire <;> contradiction
        · rfl
    obtain ⟨_,entry,_,base,health,no,n,receiptVeto⟩ := evicts.mp d
    refine ⟨same,entry,base,health,?_,no,n⟩
    exact fun e hit ok => Bool.false_ne_true (receiptVeto.symm.trans (anyRow.mpr ⟨e,hit,ok⟩))
  · contradiction

def passed := {prior 1 with passed := true}
def staleNow := {AttemptProof.context with now := 105}

theorem firstPass :
    route current target 80 true policy AttemptProof.context [] [] (.report passed) = ([passed],.stored) ∧
    satisfied policy AttemptProof.context [AttemptProof.receipt] = true ∧
    aligned target policy staleNow = true ∧ pass target [passed] = true := by decide

theorem expired : satisfied policy staleNow [AttemptProof.receipt] = false ∧
    satisfied policy {staleNow with now := 104} [AttemptProof.receipt] = true := by decide

theorem later {n : Nat} (late : 105 ≤ n) :
    satisfied policy {AttemptProof.context with now := n} [AttemptProof.receipt] = false := by
  have elapsed : ¬ n - 99 ≤ 5 := by omega
  have bound : under (n - AttemptProof.receipt.settled) policy.maxAge = false :=
    Bool.eq_false_iff.mpr fun ok => elapsed (of_decide_eq_true ok)
  simp [satisfied,accepts,firstTen,bound]

-- Every later failure, including a distinct current-base attempt, is
-- ignored. Finite retries and a healthy predecessor alone cannot imply
-- either an L1 pass on this sole Receipt or automatic eviction.
theorem stuck {n : Nat} (late : 105 ≤ n) (i : Nat) :
    satisfied policy {AttemptProof.context with now := n} [AttemptProof.receipt] = false ∧
    route current target 80 true policy {AttemptProof.context with now := n} [AttemptProof.receipt] [passed]
      (.report (prior i)) = ([passed],.unchanged) :=
  ⟨later late,veto rfl (.inl firstPass.2.2.2)⟩

def foldFailures (xs : Ledger) (attempts : List Nat) :=
  attempts.foldl (fun ledger i =>
    (route current target 80 true policy staleNow [AttemptProof.receipt] ledger (.report (prior i))).1) xs

theorem finiteRetries (attempts : List Nat) : foldFailures [passed] attempts = [passed] := by
  induction attempts with
  | nil => rfl
  | cons i tail ih =>
    have step : route current target 80 true policy staleNow [AttemptProof.receipt] [passed]
      (.report (prior i)) = ([passed],.unchanged) := (stuck (n := 105) (by decide) i).2
    simpa [foldFailures,step] using ih

#print axioms neverCount
#print axioms veto
#print axioms fresh
#print axioms firstPass
#print axioms expired
#print axioms later
#print axioms stuck
#print axioms finiteRetries
end Wvn.PassLifetime
