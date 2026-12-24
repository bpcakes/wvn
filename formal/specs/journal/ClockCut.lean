import LogBounds

/- PS-CORE-03. A prefix of length n supplies the preceding clock and
   whether its last step was long. Genesis has no preceding interval.
   A quorum is verified separately against the target clock and the
   actual set of live GlobalAdmin principals in this prefix. -/
namespace Wvn.ClockCut
open LogBounds

inductive Authority where
  | automatic
  | client
  | admin
  | advance
  deriving DecidableEq, Repr

def tier : Nat → Option Authority
  | 0 => some .automatic
  | 1 => some .client
  | 2 => some .admin
  | 3 => some .advance
  | _ => none

structure Point where
  len : Nat
  clock : Nat
  long : Bool
  deriving DecidableEq, Repr

def longJump (s : Point) (t : Nat) :=
  decide (0 < s.len ∧ 43200000 < t - s.clock)

def signedAdmin (a : Authority) := decide (a = .admin ∨ a = .advance)

def allowed (s : Point) (t : Nat) (a : Authority) :=
  openForAppend s.len s.clock && clockOK t &&
    decide (s.clock ≤ t) &&
    (s.len == 0 || a == .advance ||
      (advances s.clock t &&
      (a != .automatic || decide (t-s.clock ≤ 3600000)) &&
      (!s.long || !longJump s t || signedAdmin a)))

def next (s : Point) (t : Nat) : Point := ⟨s.len+1,t,longJump s t⟩

def append (s : Point) (t : Nat) (a : Authority) :=
  if allowed s t a then some (next s t) else none

def online (s : Point) (t : Nat) (a : Authority) (wall : Nat) :=
  if s.len = 0 ∨ a = .advance ∨ wall ≤ s.clock+maxJump then append s t a else none

theorem commit : append s t a = some y ↔
    allowed s t a = true ∧ y = next s t := by
  unfold append
  cases h : allowed s t a <;> simp [eq_comm]

theorem bounds (ok : append s t a = some y) :
    y.len = s.len+1 ∧ y.len ≤ M-2 ∧ y.clock = t ∧ s.clock ≤ t ∧
    t < M-100000000 ∧ s.clock+10000 < M-100000000 ∧
    (y.long = true ↔ s.len > 0 ∧ s.clock+43200000 < t) := by
  obtain ⟨h,rfl⟩ := commit.mp ok
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,clockIff,openForAppend] at h
  simp only [next,longJump,decide_eq_true_eq]
  unfold M at *
  simp only [true_and]
  omega

theorem ordinary (ok : append s t a = some y) (after : s.len ≠ 0) (normal : a ≠ .advance) :
    t ≤ s.clock+86400000 ∧ (a = .automatic → t ≤ s.clock+3600000) ∧
      (s.long = true → s.clock+43200000 < t → a = .admin) := by
  have h := (commit.mp ok).1
  simp [allowed,longJump,signedAdmin,advanceIff,after,normal] at h
  cases b : s.long <;> cases a <;> simp_all <;> omega

theorem downtime (ok : online s t a wall = some y)
    (after : s.len ≠ 0) (gap : s.clock+86400000 < wall) :
    a = .advance ∧ append s t a = some y := by
  simp [online,after,maxJump,Nat.not_le.mpr gap] at ok
  exact ok

theorem consecutive (first : append s t a = some u) (second : append u z b = some v)
    (long : u.long = true) (again : v.long = true) : b = .admin ∨ b = .advance := by
  by_cases x : b = .advance
  · exact Or.inr x
  have len := (bounds first).1
  exact Or.inl ((ordinary second (by omega) x).2.2 long ((bounds second).2.2.2.2.2.2.mp again).2)

def fold := List.foldlM (fun (s : Point) (x : Nat × Authority) => append s x.1 x.2)

theorem splitSuffix (xs ys : List (Nat × Authority)) (s : Point) :
    fold s (xs ++ ys) = (fold s xs).bind (fun a => fold a ys) := by
  simp [fold,List.foldlM_append,Bind.bind]

theorem noRollback {xs : List (Nat × Authority)} (p : fold s xs = some y) :
    y.len = s.len+xs.length ∧ s.clock ≤ y.clock := by
  induction xs generalizing s with
  | nil => simp [fold] at p; simp [← p]
  | cons x xs ih =>
    change ((append s x.1 x.2).bind (fun z => fold z xs)) = some y at p
    obtain ⟨z,h,t⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨n,_,e,m,_⟩ := bounds h
    obtain ⟨n',m'⟩ := ih t
    rw [List.length_cons]; omega

theorem boundaries :
    append ⟨1,50,false⟩ 3600050 .automatic = some ⟨2,3600050,false⟩ ∧
    append ⟨1,50,false⟩ 3600051 .automatic = none ∧
    append ⟨2,50,true⟩ 43200050 .client = some ⟨3,43200050,false⟩ ∧
    append ⟨2,50,true⟩ 43200051 .client = none ∧
    append ⟨2,50,true⟩ 86400050 .admin = some ⟨3,86400050,true⟩ ∧
    append ⟨2,50,true⟩ 86400051 .admin = none ∧
    append ⟨2,50,true⟩ 86400051 .advance = some ⟨3,86400051,true⟩ := by decide

#print axioms commit
#print axioms bounds
#print axioms ordinary
#print axioms downtime
#print axioms consecutive
#print axioms splitSuffix
#print axioms noRollback
#print axioms boundaries

end Wvn.ClockCut
