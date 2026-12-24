import PolicyConfiguration
import QualificationEvidence

/- PS-MUT-CHK-01, PS-MUT-REL-01. Policy digest, revocations and the
   monotonic now and generation counters come from one decision prefix.
   Replace the synthetic qualification list used by isolated row tests
   with the result of reading all three signed records at this cut. -/
namespace Wvn.ConfiguredCheck
open ReceiptRule
open SequenceWire (Digest)
open SignatureBinding (Verify)
open EvidenceClosure (Reader opened)
open ReceiptBytes (Claim Slot)
open ReceiptCut (Entry)

structure Evidence where
  row : QualificationEvidence.Row
  narrow : Nat
  parity : Nat
  a : Entry
  b : Entry
  c : Entry

structure Decision where
  repo : String
  checkId : String
  policy : Digest
  snapshot : Snapshot
  trees : List Digest
  qualification : Option Evidence

def qualify (r : Reader) (v : Verify) (d : Decision) (e : Evidence) :=
  let s := d.snapshot
  QualificationEvidence.qualified r v e.row ⟨s.now,s.live,d.trees,s.repoGen,e.narrow,e.parity⟩
    e.a e.b e.c

def atCut (r : Reader) (v : Verify) (d : Decision) :=
  {d.snapshot with qualified := (d.qualification.toList.filterMap (fun e =>
    if (qualify r v d e) then some e.row.key else none))}

def inputs (r : Reader) (d : Decision) (p : Policy) (s : Spec) (c : Claim) :=
  let cut := d.snapshot
  let material := fun root scope =>
    (ScopeMaterial.valid r ⟨root,p.key.spec,scope,!s.strict,d.trees⟩).isSome
  material cut.candidate cut.scope &&
    (if s.relative then c.base.any (material cut.base) else c.base.isNone)

def claims (r : Reader) (v : Verify) (d : Decision) (e : Entry) :
    Option (Slot × Claim) := do
  let p ← PolicyConfiguration.policyAt r d.repo d.policy d.checkId
  let spec ← configured r.hash p
  let (x,c) ← ReceiptCut.checked r v e
  let env ← opened r c.env 12
  guard (e.recorded ≤ d.snapshot.now ∧ d.snapshot.now < LogBounds.M)
  guard (inputs r d p spec c)
  guard ((factors r p (atCut r v d) spec env x c).all id)
  return (x,c)

variable {v : Verify}

theorem evidence (ok : k ∈ (atCut r v d).qualified) :
    ∃ e, d.qualification = some e ∧ qualify r v d e = true ∧ k = e.row.key := by
  simp only [atCut,List.mem_filterMap,Option.mem_toList] at ok
  obtain ⟨e,hit,good⟩ := ok
  split at good
  · exact ⟨e,hit,by assumption,(Option.some.inj good).symm⟩
  · contradiction

theorem singleRow (h : claims r v d e = some (x,c)) :
    ∃ p spec env, PolicyConfiguration.policyAt r d.repo d.policy d.checkId = some p ∧
      configured r.hash p = some spec ∧ ReceiptCut.checked r v e = some (x,c) ∧
      opened r c.env 12 = some env ∧ e.recorded ≤ d.snapshot.now ∧ d.snapshot.now < LogBounds.M ∧
      inputs r d p spec c = true ∧ Eligible r p (atCut r v d) spec env x c := by
  simp only [← eleven]
  simp [claims,guard,Option.bind_eq_some_iff] at h
  obtain ⟨_,selected,_,configured,_,_,body,_,env,⟨time,bound⟩,inputs,ok,rfl,rfl⟩ := h
  exact ⟨_,_,_,selected,configured,body,env,time,bound,inputs,by simpa using ok⟩

theorem beforeReuse (h : claims r v d e = some (x,c)) :
    ∃ p env, PolicyConfiguration.policyAt r d.repo d.policy d.checkId = some p ∧
      reuse r v p (atCut r v d) env e = true ∧
      ∃ ys, ScopeMaterial.valid r ⟨d.snapshot.candidate,p.key.spec,d.snapshot.scope,
        !c.strict,d.trees⟩ = some ys := by
  obtain ⟨p,s,env,cfg,read,verified,_,t,n,material,valid⟩ := singleRow h
  have eq := valid.2.2.2.2.1
  refine ⟨_,_,cfg,sameRow.mpr ⟨⟨t,n⟩,_,_,_,verified,read,valid⟩,?_⟩
  rw [eq]
  exact Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp material).1

theorem cross (h : claims r v d e = some (x,c)) (other : c.root ≠ d.snapshot.candidate) :
    c.strict = true ∧ ∃ q, d.qualification = some q ∧ qualify r v d q = true ∧
      q.row.key.repo = c.repo ∧ q.row.key.checkId = c.checkId ∧ q.row.key.spec = c.spec := by
  obtain ⟨p,s,env,_,_,_,_,_,_,_,valid⟩ := singleRow h
  obtain ⟨strict,key,_,_⟩ := crossTree valid other
  obtain ⟨q,hit,ok,eq⟩ := evidence key
  obtain ⟨r,n,s,_⟩ := valid.2.2.1
  exact ⟨strict,_,hit,ok,eq ▸ r.symm,eq ▸ n.symm,eq ▸ s.symm⟩

#print axioms evidence
#print axioms singleRow
#print axioms beforeReuse
#print axioms cross

end Wvn.ConfiguredCheck
