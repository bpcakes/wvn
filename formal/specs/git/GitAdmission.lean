import CoreTree
/- §7. Both Git object formats must survive the admitted submodule
   field exactly. Mode digits below are the printed numerals. -/
namespace Wvn.GitAdmission
open WireCbor (Data)

def mode (n : Nat) := [100644,100755,120000,40000,160000].contains n

def gitlink (format : Nat) (oid : ByteArray) :=
  CoreTree.entry (.array [.nat 3,.array [.array [.nat format,.bytes oid]]])

theorem width (oid : ByteArray) :
    (gitlink 0 oid = true ↔ oid.size = 20) ∧ (gitlink 1 oid = true ↔ oid.size = 32) := by
  change ((decide (20 ≤ oid.size ∧ oid.size ≤ 20) && true) = true ↔ _) ∧
    ((decide (32 ≤ oid.size ∧ oid.size ≤ 32) && true) = true ↔ _)
  simp only [Bool.and_true,decide_eq_true_eq]
  omega

theorem distinct (oid : ByteArray) (sha1 : gitlink 0 oid = true) : gitlink 1 oid = false := by
  have count := (width oid).1.mp sha1
  apply Bool.eq_false_iff.mpr
  intro long
  have other := (width oid).2.mp long
  omega

def admit (parents modes : List Nat) := decide (parents.length ≤ 64) && modes.all mode

theorem canonical (ok : admit parents modes = true) :
    parents.length ≤ 64 ∧ ∀ m ∈ modes, m ∈ [100644,100755,120000,40000,160000] := by
  simpa only [admit,Bool.and_eq_true,decide_eq_true_eq,mode,List.all_eq_true,List.contains_iff_mem] using ok

#print axioms width
#print axioms distinct
#print axioms canonical

end Wvn.GitAdmission
