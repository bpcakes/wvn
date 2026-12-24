import ErasureReplay
import DistinctKeys

/- PS-WIRE-LOG-06, PS-MUT-GC-01. The voter IDs refer to verified,
   command-bound live principals at this cut. The catalog belongs to
   the target Repository and the resolver already validated pack keys.
   The logical test also labels copies that need provider confirmation. -/
namespace Wvn.RedactionAuthority
open RedactionClosure

def erasable (kind : Nat) := decide (kind = 3 ∨ kind = 4 ∨ kind = 5)

def targets (rows : Catalog) (ids : List Nat) :=
  ids.all (fun i => rows.any fun x => x.member.id == i) &&
    rows.all (fun x => !ids.contains x.member.id || erasable x.member.kind)

def packs (cs : Catalog) := (cs.map Row.key).eraseDups

def room (p : Plan) (voters : List Nat) :=
  decide (1 ≤ p.targets.length ∧ p.targets.length ≤ 256 ∧
    1 ≤ p.remove.length ∧ p.remove.length ≤ 256 ∧
    1 ≤ (packs p.added).length ∧ (packs p.added).length ≤ 64 ∧
    1 ≤ voters.length ∧ voters.length ≤ 64)

def change (live votes : List Nat) (s : State) (p : Plan) : Option State := do
  guard (PrincipalKeys.quorum live votes && room p votes && targets s.catalog p.targets &&
    p.remove.all (packs s.catalog).contains && (packs p.added).all (fun k => !(packs s.catalog).contains k))
  update s p

variable {s t : State} {p : Plan}

theorem guards (ok : change live votes s p = some t) :
    PrincipalKeys.quorum live votes = true ∧ room p votes = true ∧
    targets s.catalog p.targets = true ∧ (∀ k ∈ p.remove, k ∈ packs s.catalog) ∧
    (∀ k ∈ packs p.added, k ∉ packs s.catalog) ∧ update s p = some t := by
  simpa [change,guard,Option.bind_eq_some_iff,and_assoc] using ok

theorem preflight (ok : change live votes s p = some t) :
    1 ≤ p.remove.length ∧ p.remove.length ≤ 256 ∧
    1 ≤ (packs p.added).length ∧ (packs p.added).length ≤ 64 := by
  obtain ⟨_,_,lo,hi,x,y,_⟩ := of_decide_eq_true (guards ok).2.1
  exact ⟨lo,hi,x,y⟩

theorem dataOnly {id : Nat} (ok : change live votes s p = some t) (inList : id ∈ p.targets) :
    (∃ x ∈ s.catalog, x.member.id = id) ∧
    ∀ x ∈ s.catalog, x.member.id = id →
      x.member.kind = 3 ∨ x.member.kind = 4 ∨ x.member.kind = 5 := by
  have good := (guards ok).2.2.1
  simp only [targets,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at good
  refine ⟨good.1 id inList,?_⟩
  intro x mem eq
  simpa [eq,inList,erasable] using good.2 x mem

theorem twoDistinct (ok : change live votes s p = some t) (many : 2 ≤ live.length) :
    2 ≤ votes.eraseDups.length := PrincipalKeys.threshold (guards ok).1 many

theorem afterCommit (ok : change live votes s p = some t) :
    acceptable s.catalog s.erased p = true ∧ t.catalog = after s.catalog p ∧
    t.erased = p.targets ++ s.erased ∧ t.epoch = s.epoch+1 ∧ t.epoch < LogBounds.M :=
  post (guards ok).2.2.2.2.2

theorem noLiveCopy (ok : change live votes s p = some t)
    (x : Row) (mem : x ∈ t.catalog) : x.member.id ∉ t.erased := by
  obtain ⟨test,eq,er,_⟩ := afterCommit ok
  rw [eq] at mem
  rw [er,List.mem_append]
  exact not_or.mpr (noResidue test x mem)

theorem survives (ok : change live votes s p = some t)
    (mem : x ∈ s.catalog) (old : x.member.id ∉ s.erased)
    (outside : x.member.kind ≠ 3 ∧ x.member.kind ≠ 4 ∧ x.member.kind ≠ 5) :
    x.member.id ∉ t.erased ∧ covered t.catalog t.erased 2 x.member = true := by
  have deny : x.member.id ∉ p.targets := by
    intro hit
    have := (dataOnly ok hit).2 x mem rfl
    omega
  obtain ⟨test,eq,er,_⟩ := afterCommit ok
  rw [eq,er,List.mem_append]
  exact ⟨not_or.mpr ⟨deny,old⟩,survivor test x mem deny old⟩

theorem gone (ok : change live votes s p = some t)
    (x : Row) (mem : x ∈ s.catalog) (hit : x.member.id ∈ p.targets) :
    x.key ∈ p.remove ∧ ∀ y ∈ t.catalog, y.key ≠ x.key := by
  obtain ⟨test,eq,_⟩ := afterCommit ok
  have remove := mustRetire test x mem hit
  refine ⟨remove,?_⟩
  intro y hy same
  rw [eq,after,List.mem_append] at hy
  rcases hy with prior|fresh
  · have := (List.mem_filter.mp prior).2
    simp [same,remove] at this
  · have inKeys : y.key ∈ packs p.added := by
      simp only [packs,DistinctKeys.idem,List.mem_map]
      exact ⟨y,fresh,rfl⟩
    exact (guards ok).2.2.2.2.1 _ inKeys (same.symm ▸ (guards ok).2.2.2.1 _ remove)

theorem rejectedEvidence :
    let rows := [Row.mk 1 ⟨11,9⟩ []]
    let plan : Plan := ⟨[11],[1],[]⟩
    acceptable rows [] plan = true ∧ targets rows plan.targets = false := by decide

theorem roleSeparation :
    let both := [Row.mk 4 ⟨11,9⟩ [],Row.mk 5 ⟨11,3⟩ []]
    targets both [11] = false ∧ targets pre [2] = true ∧ targets pre [3] = false ∧
    targets pre [99] = false := by decide

#print axioms guards
#print axioms preflight
#print axioms dataOnly
#print axioms twoDistinct
#print axioms afterCommit
#print axioms noLiveCopy
#print axioms survives
#print axioms gone
#print axioms rejectedEvidence
#print axioms roleSeparation

end Wvn.RedactionAuthority
