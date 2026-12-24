import CheckDecision
import RedactionClosure
/- PS-MUT-CHK-01. Catalog and tombstones are scoped to one Repository.
   Member symbols denote already authenticated Digest values. The physical
   walk and the 11 conditions must belong to the same stored evidence. -/
namespace Wvn.IndexedCheck
open RedactionClosure LogBounds

structure Evidence where
  settlement : Nat
  receipt : Nat
  row : CheckDecision.Row
  artifacts : List Member

def roots (x : Evidence) : List Member :=
  [⟨x.settlement,8⟩,⟨x.receipt,9⟩,⟨x.row.scope,10⟩] ++ x.artifacts

def authenticated (active own : Catalog) (erased : Tombstones) (x : Evidence) :=
  decide (x.artifacts.length ≤ 4096) && (roots x).all (covered (active ++ own) erased 2)

theorem indexRequired (hit : authenticated active own erased x = true)
    (need : member ∈ roots x) :
    member.id ∉ erased ∧ ∃ r, (r ∈ active ∨ r ∈ own) ∧ r.member = member := by
  obtain ⟨_,hits⟩ := Bool.and_eq_true_iff.mp hit
  have v := RedactionClosure.authenticated (List.all_eq_true.mp hits member need)
  simpa only [List.mem_append] using v

theorem siblingMissing (need : member ∈ roots x)
    (missing : ∀ r ∈ active ++ own, r.member ≠ member) :
    authenticated active own erased x = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨_,r,m,e⟩ := indexRequired hit need
  exact missing r (List.mem_append.mpr m) e

def check (p : CheckDecision.Policy) (s : CheckDecision.Snapshot)
    (active : Catalog) (erased : Tombstones) (repoGen scopeGen : Nat) (x : Evidence) : Bool :=
  counterSum repoGen scopeGen == some s.generation &&
  authenticated active [] erased x && CheckDecision.accepts p s x.row

def decideRows (p s c tomb a b) (rows : List Evidence) :=
  rows.any (check p s c tomb a b)

theorem sameRow :
    decideRows p s c tomb a b xs = true ↔
      ∃ x ∈ xs, (a+b < M ∧ s.generation = a+b) ∧
        authenticated c [] tomb x = true ∧ CheckDecision.Eligible p s x.row := by
  simp only [decideRows,List.any_eq_true,check,Bool.and_eq_true,beq_iff_eq,
    taintExact,CheckDecision.correct,and_assoc]

theorem revoke (ok : check p s c tomb a b x = true)
    (up : a < d ∨ b < e) (l : a ≤ d) (r : b ≤ e) :
    check q t c' tomb' d e x = false := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  have miss := taintRevocation ok.1.1 up l r
  apply Bool.eq_false_iff.mpr
  intro valid
  simp only [check,Bool.and_eq_true,beq_iff_eq] at valid
  have eq : x.row.generation = s.generation := by
    have old := ok.2
    simp only [CheckDecision.accepts,CheckDecision.firstTen,Bool.and_eq_true,decide_eq_true_eq] at old
    exact old.1.1.1.1.2
  have eq' : x.row.generation = t.generation := by
    have new := valid.2
    simp only [CheckDecision.accepts,CheckDecision.firstTen,Bool.and_eq_true,decide_eq_true_eq] at new
    exact new.1.1.1.1.2
  exact miss ((eq.symm.trans eq').symm ▸ valid.1.1)

theorem noRedaction (ok : check p s c t a b x = true) :
    ∀ m ∈ roots x, m.id ∉ t := by
  intro m h
  exact (indexRequired (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 h).1

#print axioms indexRequired
#print axioms siblingMissing
#print axioms sameRow
#print axioms revoke
#print axioms noRedaction

end Wvn.IndexedCheck
