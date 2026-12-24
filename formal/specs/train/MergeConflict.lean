import RevertPoint

/- PS-WIRE-LOG-05, PS-MUT-QUE-01. The path comparison tests immutable
   Tree entries first. Payload loss can prevent proving a clean merge.
   It cannot create a second edit or hide an existing conflict. -/
namespace Wvn.MergeConflict
open WireCbor (Data)
open TextLines (Raw)
open ResidualFiles (same)
open RevertPoint (mode)

def divergent (b a t : Option Data) :=
  !same t b && !same a b && !same a t

def regular (b a t : Option Data) :=
  (mode b).any fun m => decide (mode a = some m ∧ mode t = some m)

def clean (x y z : Option Raw) :=
  x.any fun l => y.any fun r => z.any fun h => (MyersBudget.decision l r h).isSome

def path (b a t : Option Data) (x y z : Option Raw) :=
  divergent b a t && !(regular b a t && clean x y z)

theorem edits (ok : path b a t x y z = true) :
    same t b = false ∧ same a b = false ∧ same a t = false := by
  simpa [divergent,and_assoc] using (Bool.and_eq_true_iff.mp ok).1

-- Tree entries reaching the comparison have passed the deterministic
-- record decoder. Under that premise the three Boolean inequalities
-- are exactly three inequalities of the optional decoded entries.
theorem equalEntry {a b : Option Data} (wf : a.all (RecordCbor.wellText 32) = true) :
    same a b = true ↔ a = b := by
  refine ⟨ResidualFiles.compared,?_⟩
  rintro rfl
  cases a with
  | none => rfl
  | some _ => exact RecordEquality.reflexive wf

theorem threeEntries {b a t : Option Data} (wa : a.all (RecordCbor.wellText 32) = true)
    (wt : t.all (RecordCbor.wellText 32) = true) :
    divergent b a t = true ↔ t ≠ b ∧ a ≠ b ∧ a ≠ t := by
  have neg {u v : Option Data} (h : u.all (RecordCbor.wellText 32) = true) :
      same u v = false ↔ u ≠ v := Bool.eq_false_iff.trans (not_congr (equalEntry h))
  simp [divergent,neg wa,neg wt,and_assoc]

theorem single (eq : same t b = true ∨ same a b = true ∨ same a t = true) :
    path b a t x y z = false := by
  rcases eq with h|h|h <;> simp [path,divergent,h]

theorem structural : regular b a t = true ↔
    ∃ m, mode b = some m ∧ mode a = some m ∧ mode t = some m := by
  simp [regular,Option.any_eq_true]

theorem unavailable (d : divergent b a t = true)
    (missing : x = none ∨ y = none ∨ z = none) : path b a t x y z = true := by
  rcases missing with h|h|h <;> simp [path,d,clean,h]

theorem irregular (d : divergent b a t = true)
    (bad : mode b = none ∨ mode a = none ∨ mode t = none ∨
      mode a ≠ mode b ∨ mode t ≠ mode b) : path b a t x y z = true := by
  have neg : regular b a t = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    obtain ⟨_,i,j,k⟩ := structural.mp ok
    simp [i,j,k] at bad
  simp [path,d,neg]

theorem chunked : mode (some (.array [.nat 0,.array [b,t,.flag true,.flag m,.nat n]])) =
    none := by rfl

theorem available : clean x y z = true ↔ ∃ l r h out,
    x = some l ∧ y = some r ∧ z = some h ∧ MyersBudget.decision l r h = some out := by
  simp [clean,Option.any_eq_true,Option.isSome_iff_exists]

theorem verbatim (d : divergent b a t = true) (ordinary : regular b a t = true) :
    path b a t (some l) (some r) (some h) = true ↔ MyersBudget.decision l r h = none := by
  simp [path,d,ordinary,clean]

theorem exact (d : divergent b a t = true) (ok : path b a t x y z = false) :
    regular b a t = true ∧ ∃ l r h out, x = some l ∧ y = some r ∧ z = some h ∧
      LineMerge.merge l r h = some out ∧ ∃ left ≤ MyersBudget.allowance,
      MyersBudget.merge l r h MyersBudget.allowance = some (out,left) := by
  simp [path,d] at ok
  obtain ⟨reg,cleaned⟩ := ok
  obtain ⟨l,r,h,o,u,v,w,dec⟩ := available.mp cleaned
  exact ⟨reg,l,r,h,o,u,v,w,MyersBudget.refinesMerge dec⟩

-- A genuine zero-byte blob is present. In particular it still participates
-- in all three equality shortcuts of the metered merge.
theorem emptyFile (ok : MyersBudget.decision [] r h = some out) :
    clean (some []) (some r) (some h) = true ∧ clean none (some r) (some h) = false := by
  simp [clean,ok]

def loses (old next : Option Raw) : Prop := next = none ∨ next = old

theorem persistent (ok : path b a t x y z = true)
    (u : loses x x') (v : loses y y') (w : loses z z') :
    path b a t x' y' z' = true := by
  have d := (Bool.and_eq_true_iff.mp ok).1
  rcases u with h|rfl
  · exact unavailable d (.inl h)
  rcases v with h|rfl
  · exact unavailable d (.inr (.inl h))
  rcases w with h|rfl
  · exact unavailable d (.inr (.inr h))
  exact ok

#print axioms edits
#print axioms equalEntry
#print axioms threeEntries
#print axioms single
#print axioms structural
#print axioms unavailable
#print axioms irregular
#print axioms chunked
#print axioms available
#print axioms verbatim
#print axioms exact
#print axioms emptyFile
#print axioms persistent

end Wvn.MergeConflict
