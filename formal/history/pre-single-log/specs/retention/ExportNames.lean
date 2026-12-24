import WireFields
/- sharded MUT-S07-01 and sharded WIRE-HOLD-01. The path component is a
   FixedUlid. Sweep selects exactly the staging parent. The retired
   single-parent scheme supplies an independent negative control. -/
namespace Wvn.ExportNames
open WireFields

def temp (k : String) := "staging/" ++ k
def complete (k : String) := "complete/" ++ k
def sweep (name : String) := "staging/".toList.isPrefixOf name.toList
def startup (removed : String → Bool) (name : String) := !(sweep name && removed name)
def isolated (k : String) := ulid k && !sweep (complete k)

theorem reserved (h : ulid k = true) :
    k.toList.length = 26 ∧ ∀ c ∈ k.toList, c ≠ '/' ∧ c ≠ '.' ∧ c ≠ '-' ∧ c ≠ '\x00' := by
  obtain ⟨len,chars⟩ := fixedShape h
  refine ⟨len,?_⟩
  intro c hc
  have yes := chars c hc
  constructor
  · intro eq; subst c; exact Bool.false_ne_true yes
  constructor
  · intro eq; subst c; exact Bool.false_ne_true yes
  constructor <;> intro eq <;> subst c <;> exact Bool.false_ne_true yes

theorem staging (b : String) : sweep (temp b) = true := by
  apply List.isPrefixOf_iff_prefix.mpr
  exact ⟨b.toList,rfl⟩

theorem excluded (b : String) : sweep (complete b) = false := by rfl

theorem disjoint (a b : String) : complete a ≠ temp b := by
  intro eq
  have h := excluded a
  rw [eq,staging] at h
  contradiction

theorem injective : complete a = complete b ↔ a = b := by
  constructor
  · intro h
    have parts : "complete/".toList ++ a.toList = "complete/".toList ++ b.toList :=
      congrArg String.toList h
    cases a; cases b
    exact congrArg String.mk (List.append_cancel_left parts)
  · exact congrArg complete

theorem exact : isolated k = true ↔ ulid k = true := by simp [isolated,excluded]

theorem preserve (k : String) : startup removed (complete k) = true := by simp [startup,excluded]

theorem cleanup : startup (fun _ => true) (temp b) = false := by simp [startup,staging]

theorem aliasNames : "export." ++ "tmp.a" ++ ".COMPLETE" = "export.tmp." ++ "a.COMPLETE" ∧
    ulid "tmp.a" = false ∧ ulid "a.COMPLETE" = false := by decide

theorem fixedWidth {i j b c : String} (n : Nat)
    (wi : i.toList.length = n) (wj : j.toList.length = n)
    (same : holdKey i b = holdKey j c) : i = j ∧ b = c := by
  have eq := congrArg String.toList same
  change ((("authority/restore-holds/".toList ++ i.toList ++ "-".toList) ++ b.toList) ++
      ".cbor".toList) = ((("authority/restore-holds/".toList ++ j.toList ++ "-".toList) ++
      c.toList) ++ ".cbor".toList) at eq
  have prefixEq := List.append_cancel_right eq
  have part : i.toList ++ ("-".toList ++ b.toList) = j.toList ++ ("-".toList ++ c.toList) := by
    simpa [List.append_assoc] using prefixEq
  have k := congrArg (List.take n) part
  have left : ∀ l, (i.toList ++ l).take n = i.toList := fun _ => wi ▸ List.take_left
  have right : ∀ l, (j.toList ++ l).take n = j.toList := fun _ => wj ▸ List.take_left
  rw [left,right] at k
  have inj (a b : String) (h : a.toList = b.toList) : a = b := by
    cases a; cases b; exact congrArg String.mk h
  have head := inj _ _ k
  rw [head] at part
  exact ⟨head,inj _ _ (List.append_cancel_left (List.append_cancel_left part))⟩

theorem holdInjective (wi : ulid i = true) (wj : ulid j = true)
    (same : holdKey i b = holdKey j c) : i = j ∧ b = c :=
  fixedWidth 26 (fixedShape wi).1 (fixedShape wj).1 same

#print axioms reserved
#print axioms staging
#print axioms excluded
#print axioms disjoint
#print axioms injective
#print axioms exact
#print axioms preserve
#print axioms cleanup
#print axioms aliasNames
#print axioms fixedWidth
#print axioms holdInjective
end Wvn.ExportNames
