import PolicyCut
import PolicyConfiguration
/- PS-WIRE-POL-02 and PS-MUT-LAND-01. Use the complete decoded
   configurations. Check assignments are compared at the same named
   branch, separately for readiness and landing. A new definition can
   accompany its first assignment. It cannot change another setting. -/
namespace Wvn.PolicyDecision
open PolicyConfiguration
abbrev Config := PolicyConfiguration.Config

abbrev allowed := PolicyConfiguration.exception

def BranchChange (a b : Config) : Prop :=
  (updates a b = some [] ∧ a.checks.length = b.checks.length) ∨
    ∃ k, updates a b = some [k] ∧ (∀ c ∈ a.checks, c ∈ b.checks) ∧
      (∃ d, choose b k = some d) ∧ (∀ c ∈ b.checks, c ∉ a.checks → c.id = k)

theorem exactBranch (a b : Config) : branchRule a b = true ↔ BranchChange a b := by
  unfold branchRule
  split
  · rename_i h
    simp [BranchChange,h]
  · rename_i k h
    simp [BranchChange,h,keep,changed,Option.isSome_iff_exists,and_assoc]
    intro _ _ _
    exact ⟨fun f c m ne => (f c m).resolve_left ne,
      fun f c m => Classical.or_iff_not_imp_left.mpr (f c m)⟩
  · rename_i unused many
    exact ⟨by intro h; contradiction,
      fun h => False.elim (h.elim (fun t => unused t.1) (fun ⟨n,t,_⟩ => many n t))⟩

theorem exactPolicy (a b : Config) :
    allowed a b = true ↔ RecordEquality.same 32 a.others b.others = true ∧
      edit a.checks b.checks = true ∧ BranchChange a b := by
  simp only [allowed,exception,Bool.and_eq_true,exactBranch]

theorem monotone (h : grown before after = true) :
    before.length ≤ after.length ∧ after.length ≤ before.length+1 ∧
      ∀ name ∈ before, name ∈ after := by simpa [grown,and_assoc] using h

theorem insertedOnly (ok : inserted a b = some name) :
    a.fixedFields = b.fixedFields ∧ grown a.ready b.ready = true ∧
      grown a.landing b.landing = true ∧ name ∈ newNames a b ∧
      ∀ other ∈ newNames a b, name = other := by
  simp [inserted,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨eq,⟨ready,landing⟩,first,all⟩ := ok
  exact ⟨RecordEquality.equal eq,ready,landing,List.mem_of_mem_head? first,all⟩

theorem oneBranch (h : allowed a b = true) (different : updates a b ≠ some []) :
    ∃ k, updates a b = some [k] ∧ (∀ c ∈ a.checks, c ∈ b.checks) ∧
      (∃ d, choose b k = some d) ∧ (∀ c ∈ b.checks, c ∉ a.checks → c.id = k) :=
  ((exactPolicy a b).mp h).2.2.resolve_left (fun both => different both.1)

theorem bindsDefinition (h : allowed a b = true)
    (extra : a.checks.length < b.checks.length) :
    a.checks.length+1 = b.checks.length ∧
    ∃ k, updates a b = some [k] ∧ ∀ c ∈ b.checks, c ∉ a.checks → c.id = k := by
  obtain ⟨_,edit',branchOk⟩ := (exactPolicy a b).mp h
  obtain ⟨k,changed,_,_,named⟩ := branchOk.resolve_left (fun both => (Nat.ne_of_lt extra) both.2)
  exact ⟨(PolicyConfiguration.add edit' extra).1,k,changed,named⟩

theorem reduces (h : allowed a b = true) (old : c ∈ a.checks) (diff : c ∉ b.checks) :
    updates a b = some [] ∧
      ∃ d ∈ b.checks, {c with age := d.age} = d ∧ ∃ n, d.age = some n ∧
        ∀ prior, c.age = some prior → n < prior := by
  obtain ⟨_,edit',branchOk⟩ := (exactPolicy a b).mp h
  obtain ⟨_,d,new,less⟩ := PolicyConfiguration.stable edit' old diff
  have membership : d ∈ changed b.checks a.checks := by simp [new]
  have noEdit : updates a b = some [] := by
    rcases branchOk with ⟨h,_⟩ | ⟨_,_,all,_⟩
    · exact h
    · exact False.elim (diff (all c old))
  exact ⟨noEdit,d,(List.mem_filter.mp membership).1,oneField less⟩

theorem undeclared (h : updates a b = some [])
    (added : a.checks.length < b.checks.length) : allowed a b = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  obtain ⟨_,_,other,_⟩ := bindsDefinition valid added
  simp [h] at other

#print axioms exactBranch
#print axioms exactPolicy
#print axioms monotone
#print axioms insertedOnly
#print axioms oneBranch
#print axioms bindsDefinition
#print axioms reduces
#print axioms undeclared

end Wvn.PolicyDecision
