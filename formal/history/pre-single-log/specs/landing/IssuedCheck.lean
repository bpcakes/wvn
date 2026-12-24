import LiveAttempt
import ReceiptWire
/- sharded WIRE-CHK-04 and sharded MUT-QUE-03. Check execution context is needed
   for a Passed outcome. Store the exact target at issuance, or give a
   canonical request preimage that recovers and proves that association.
   The observed fields below do not interpret an opaque request_hash. -/
namespace Wvn.IssuedCheck
open WireCbor WireSettlement AttemptLedger

structure Context where
  origin : Origin
  target : Binding
  candidateTree : ByteArray
  baseTree : ByteArray
  retries : Nat

def valid (i : Context) :=
  i.origin.valid && i.target.valid && decide (Bound i.origin i.target ∧
    i.candidateTree.size = 32 ∧ i.baseTree.size = 32 ∧ i.retries ≤ 8)

def matched (o : Origin) (q : Binding) (tree : ByteArray) (r : ReceiptWire.Receipt) :=
  decide (Bound o q ∧ r.spec = q.digest ∧ r.tree = tree) && ReceiptWire.matchesOrigin o r

theorem sameHead (o : Origin) (q : Binding) (tree : ByteArray) (r : ReceiptWire.Receipt)
    (other : Nat) :
    matched o {q with admission := other} tree r = matched o q tree r := rfl

theorem ambiguity (ok : matched o q tree r = true)
    (changed : q.admission ≠ other) :
    ∃ q' : Binding, q'.expected = q.expected ∧ q' ≠ q ∧ matched o q' tree r = true :=
  ⟨{q with admission := other},rfl,fun equal => changed (congrArg Binding.admission equal.symm),ok⟩

def row (i : Context) := AttemptProof.project AttemptProof.symbols i.target

def target (i : Context) : FailureSet.Target :=
  let f := row i
  ⟨f.entry,f.baseRev,f.check,f.digest,WireAtoms.octets i.candidateTree,
    WireAtoms.octets i.baseTree,i.retries⟩

def admit (v : Verify) (i : Context) (wire : ByteArray) : Option ReceiptWire.Receipt := do
  guard (valid i)
  let (o,.passed r) ← ReceiptWire.settle v wire | none
  guard (o = i.origin ∧ matched o i.target i.candidateTree r = true)
  return r

theorem signatures (pass : admit v i w = some r) :
    valid i = true ∧ Bound i.origin i.target ∧ r.spec = i.target.digest ∧
    r.tree = i.candidateTree ∧ r.signer = i.origin.signer ∧ r.repo = i.origin.repo ∧
    r.check = i.origin.key ∧
    ∃ body sig raw inner, ProtocolCbor.Canonical w (envelope body sig) ∧
      v i.origin.signer (preimage .settlement body) sig = true ∧
      ReceiptWire.read raw = some r ∧ v r.signer (preimage .receipt raw) inner = true := by
  simp [admit,guard,Option.bind_eq_some_iff] at pass
  obtain ⟨good,o,out,settled,more⟩ := pass
  cases out with
  | failed | cancelled => contradiction
  | passed q =>
    simp only [matched,Bool.and_eq_true,decide_eq_true_eq] at more
    split at more <;> try contradiction
    rename_i ok
    obtain ⟨eq,⟨bound,spec,tree⟩,_⟩ := ok
    have same : q = r := Option.some.inj more
    subst o; subst q
    obtain ⟨body,sig,answer,outer,_,_,proof,yes⟩ := ReceiptWire.verified settled
    obtain ⟨x,_,inner,signer,repo,key⟩ := ReceiptWire.boundPass yes
    obtain ⟨raw,signed,_,read,_,ok⟩ := ReceiptWire.signedExact.mp inner
    exact ⟨good,bound,spec,tree,signer,repo,key,body,sig,raw,signed,outer,proof.2,read,ok⟩

def applyPass (v : Verify) (i : Context) (wire : ByteArray) (live : Option QueueAdmission.Key)
    (tip : Nat) (xs : Ledger) :=
  if (admit v i wire).isSome then
    LiveAttempt.update live (target i) tip true true xs ⟨row i,true⟩
  else (xs,false)

theorem retired (stale : k ≠ some (target i).entry ∨ tip ≠ (target i).baseRev) :
    applyPass v i w k tip xs = (xs,false) := by
  simp [applyPass,LiveAttempt.stale (k:=k) (tip:=tip) (t:=target i) (r:=⟨row i,true⟩)
    (stale.imp_right Or.inl)]

theorem distinct (prior : primary ⟨row i,true⟩ ∈ xs.map primary) :
    applyPass v i w k tip xs = (xs,false) := by
  simp [applyPass,LiveAttempt.duplicate prior]

theorem resets (changed : applyPass v i w k tip xs ≠ (xs,false)) :
    ∃ r, admit v i w = some r ∧ k = some (target i).entry ∧ tip = (target i).baseRev ∧
      applyPass v i w k tip xs = (⟨row i,true⟩::xs,false) ∧
      LiveAttempt.failures (target i) (⟨row i,true⟩::xs) = 0 := by
  cases h : admit v i w with
  | none => simp [applyPass,h] at changed
  | some r =>
    have active : ¬(k ≠ some (target i).entry ∨ tip ≠ (target i).baseRev) :=
      fun bad => changed (retired bad)
    simp [not_or] at active
    refine ⟨r,rfl,active.1,active.2,?_⟩
    simp only [applyPass,h,Option.isSome_some,if_true,LiveAttempt.update] at changed ⊢
    split at changed
    · contradiction
    · rename_i freshKey
      split at changed
      · rename_i proceed
        have typed := (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp proceed).1).1
        exact ⟨by simp [freshKey,proceed,guarded],
          LiveAttempt.restart (Bool.and_eq_true_iff.mp typed).2 rfl⟩
      · contradiction

#print axioms sameHead
#print axioms ambiguity
#print axioms signatures
#print axioms retired
#print axioms distinct
#print axioms resets
end Wvn.IssuedCheck
