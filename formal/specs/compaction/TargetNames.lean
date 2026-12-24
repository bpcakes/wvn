import DeleteRecords

/- PS-WIRE-DEL-01. The name validated against a DeleteTarget uniquely
   identifies the object. This concerns logical PackStore keys before
   a provider maps segments to its own directory components. -/
namespace Wvn.TargetNames
open DeleteRecords

def decimal : List Char → Nat → Nat
  | [],n => n
  | c::cs,n => decimal cs (n * 10 + (c.toNat - 48))

theorem digit (small : k < 10) : k.digitChar.toNat - 48 = k := by
  have check : ∀ i : Fin 10, i.val.digitChar.toNat - 48 = i.val := by decide
  exact check ⟨k,small⟩

theorem digits (ds : List Char) (fuel : Nat) (enough : n < fuel) :
    decimal (Nat.toDigitsCore 10 fuel n ds) 0 = decimal ds n := by
  induction fuel generalizing ds n with
  | zero => omega
  | succ f ih =>
    rw [Nat.toDigitsCore]
    have d := digit (Nat.mod_lt n (by decide : 0 < 10))
    split
    · simp only [decimal,d,Nat.zero_mul,Nat.zero_add]
      congr
      omega
    · rw [ih _ (by omega)]
      simp only [decimal,d]
      congr
      omega

theorem parseDecimal (n : Nat) : decimal (toString n).toList 0 = n := by
  exact digits (n := n) [] (n+1) (by omega)

theorem asText (a b : String) : (a ++ b).toList = a.toList ++ b.toList := rfl
theorem recover (h : a.toList = String.toList b) : a = b := by
  cases a; cases b; exact congrArg String.mk h

theorem removeLeft (h : x ++ a = x ++ b) : a = (b : String) := by
  exact recover (List.append_cancel_left (show x.toList ++ a.toList = x.toList ++ b.toList from
    congrArg String.toList h))

theorem removeRight (h : a ++ x = b ++ x) : a = (b : String) := by
  exact recover (List.append_cancel_right (show a.toList ++ x.toList = b.toList ++ x.toList from
    congrArg String.toList h))

theorem noSlash (xs ys ps qs : List Char) (one : '/' ∉ xs) (two : '/' ∉ ys)
    (equal : xs ++ '/' :: ps = ys ++ '/' :: qs) : xs = ys ∧ ps = qs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simpa using equal
    | cons b ys => simp at equal; simp [← equal.1] at two
  | cons a xs ih =>
    cases ys with
    | nil => simp at equal; simp [equal.1] at one
    | cons b ys =>
      simp only [List.mem_cons,not_or] at one two
      simp only [List.cons_append,List.cons.injEq] at equal
      obtain ⟨rfl,rfl⟩ := ih ys one.2 two.2 equal.2
      simp [equal.1]

theorem splitRepo (va : WireFields.identifier true a = true)
    (vb : WireFields.identifier true b = true) (h : a ++ "/" ++ p = b ++ "/" ++ q) :
    a = b ∧ p = q := by
  have eq := congrArg String.toList h
  simp only [asText,List.append_assoc] at eq
  have sep := noSlash a.toList b.toList p.toList q.toList
    (WireFields.segmentOnly va) (WireFields.segmentOnly vb) eq
  exact ⟨recover sep.1,recover sep.2⟩

theorem pack {a b : DeleteAuthority.Key} (va : DeleteAuthority.valid a = true)
    (vb : DeleteAuthority.valid b = true) (h : DeleteAuthority.physical a = DeleteAuthority.physical b) :
    a = b := by
  have x := va
  have y := vb
  simp only [DeleteAuthority.valid,Bool.and_eq_true] at x y
  let tail (k : DeleteAuthority.Key) := DeleteAuthority.dir k.tree ++ "/" ++
    (k.checksum ++ ("-" ++ k.incarnation ++ DeleteAuthority.ext k.tree))
  have eq : a.repo ++ "/" ++ tail a = b.repo ++ "/" ++ tail b := by
    apply removeLeft (x := "packs/")
    simpa only [DeleteAuthority.physical,DeleteAuthority.directory,tail,String.append_assoc] using h
  obtain ⟨repo,tails⟩ := splitRepo x.1.1.1 y.1.1.1 eq
  have kind : a.tree = b.tree := by
    have same := congrArg (fun s => s.toList.head?) tails
    cases ea : a.tree <;> cases eb : b.tree <;> first | rfl |
      (simp [tail,ea,eb,DeleteAuthority.dir] at same)
  have digest := DeleteAuthority.extracted va
  rw [h,repo,kind,DeleteAuthority.extracted vb] at digest
  unfold tail at tails
  rw [kind,← digest] at tails
  have inc := removeLeft (removeRight (removeLeft (removeLeft tails)))
  cases a; cases b
  simp_all

def marker : Target → List Char
  | .pack _ => ['p','a']
  | .checkpoint _ => ['c','h']
  | .cache _ _ => ['c','a']

theorem marked (x : Target) : (name x).toList.take 2 = marker x := by
  cases x <;> rfl

theorem distinct {a b : Target} (va : valid a = true) (vb : valid b = true)
    (same : name a = name b) : a = b := by
  have heads := congrArg (fun s => s.toList.take 2) same
  change (name a).toList.take 2 = (name b).toList.take 2 at heads
  rw [marked,marked] at heads
  cases a <;> cases b <;> simp [marker] at heads
  · exact congrArg Target.pack (pack va vb same)
  · rename_i a b
    change "checkpoints/" ++ toString a ++ ".db.zst" =
      "checkpoints/" ++ toString b ++ ".db.zst" at same
    have eq := removeLeft (removeRight same)
    have inv := congrArg (fun t => decimal t.toList 0) eq
    simp only [parseDecimal] at inv
    exact congrArg Target.checkpoint inv
  · simp only [valid,Bool.and_eq_true] at va vb
    rename_i r k rr kk
    have h := splitRepo (p := k) (q := kk) va.1 vb.1 (by
      apply removeLeft (x := "cache/")
      simpa only [name,String.append_assoc] using same)
    rw [h.1,h.2]

#print axioms digit
#print axioms digits
#print axioms parseDecimal
#print axioms asText
#print axioms recover
#print axioms removeLeft
#print axioms removeRight
#print axioms noSlash
#print axioms splitRepo
#print axioms pack
#print axioms marked
#print axioms distinct

end Wvn.TargetNames
