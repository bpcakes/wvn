/- PS-WIRE-JF-01 and PS-WIRE-REL-01. All byte commitments are parameters.
   Scope and the ownership of disclosed fields are different observations. -/
namespace Wvn.BundleScope

structure Entry (Body : Type) where
  scope : Option String
  body : Body
  deriving DecidableEq, Repr

inductive Slot (Body Digest : Type) where
  | openEntry (entry : Entry Body)
  | stub (id : Digest)
  deriving DecidableEq, Repr

variable {B D : Type}

def visible (repo : Option String) (e : Entry B) : Bool :=
  decide (repo = none ∨ e.scope = none ∨ e.scope = repo)

def mask (leaf : Nat → Entry B → D) (repo : Option String) (n : Nat) :
    List (Entry B) → List (Slot B D)
  | [] => []
  | e::es => (if visible repo e then .openEntry e else .stub (leaf n e)) ::
      mask leaf repo (n+1) es

def commits (leaf : Nat → Entry B → D) (n : Nat) : List (Slot B D) → List D
  | [] => []
  | .openEntry e :: xs => leaf n e :: commits leaf (n+1) xs
  | .stub d :: xs => d :: commits leaf (n+1) xs

def level (combine : D → D → D) : List D → List D
  | [] => []
  | [x] => [x]
  | x::y::more => combine x y :: level combine more

theorem levelSize (combine : D → D → D) (xs : List D) :
    (level combine xs).length = (xs.length+1)/2 := by
  induction xs using level.induct with
  | case1 => simp [level]
  | case2 => simp [level]
  | case3 _ _ tail ih =>
    simp only [level,List.length_cons,ih]
    omega

def root (combine : D → D → D) : List D → Option D
  | [] => none
  | [x] => some x
  | a::b::xs => root combine (level combine (a::b::xs))
termination_by xs => xs.length
decreasing_by rw [levelSize]; simp only [List.length_cons]; omega

theorem promoted (combine : D → D → D) (a b c : D) :
    root combine [a,b,c] = some (combine (combine a b) c) := by
  rw [root,level,level,root,level,level,root]

theorem length (leaf : Nat → Entry B → D) (repo : Option String) (n : Nat)
    (xs : List (Entry B)) : (mask leaf repo n xs).length = xs.length := by
  induction xs generalizing n <;> simp_all [mask]

theorem leavesPreserved (leaf : Nat → Entry B → D) (repo : Option String) (n : Nat)
    (xs : List (Entry B)) :
    commits leaf n (mask leaf repo n xs) = commits leaf n (xs.map Slot.openEntry) := by
  induction xs generalizing n with
  | nil => rfl
  | cons e xs ih =>
    rw [mask]
    split <;> simp [commits,ih]

theorem rootPreserved (leaf : Nat → Entry B → D) (combine : D → D → D)
    (repo : Option String) (xs : List (Entry B)) :
    root combine (commits leaf 0 (mask leaf repo 0 xs)) =
      root combine (commits leaf 0 (xs.map Slot.openEntry)) :=
  congrArg (root combine) (leavesPreserved leaf repo 0 xs)

theorem disclosed (leaf : Nat → Entry B → D) (repo : Option String) (e : Entry B)
    (xs : List (Entry B)) (n : Nat) :
    Slot.openEntry e ∈ mask leaf repo n xs ↔ e ∈ xs ∧ visible repo e = true := by
  induction xs generalizing n with
  | nil => simp [mask]
  | cons y ys ih =>
    rw [mask]
    split
    · rename_i yes
      simp only [List.mem_cons,Slot.openEntry.injEq,ih]
      constructor
      · rintro (eq|⟨mem,vis⟩)
        · exact ⟨Or.inl eq,eq.symm ▸ yes⟩
        · exact ⟨Or.inr mem,vis⟩
      · rintro ⟨eq|mem,vis⟩
        · exact Or.inl eq
        · exact Or.inr ⟨mem,vis⟩
    · rename_i no
      simp only [List.mem_cons,reduceCtorEq,false_or,ih]
      constructor
      · exact fun ⟨mem,vis⟩ => ⟨Or.inr mem,vis⟩
      · rintro ⟨eq|mem,vis⟩
        · exact False.elim (no (eq ▸ vis))
        · exact ⟨mem,vis⟩

theorem foreignScopedEntryHidden (leaf : Nat → Entry B → D) (e : Entry B)
    (xs : List (Entry B)) (h : e.scope = some other) (ne : other ≠ r) :
    Slot.openEntry e ∉ mask leaf (some r) 0 xs := by
  simp [disclosed,visible,h,ne]

theorem globalEntryAlwaysShown (leaf : Nat → Entry B → D) (e : Entry B)
    (mem : e ∈ xs) (h : e.scope = none) :
    Slot.openEntry e ∈ mask leaf (some r) n xs :=
  (disclosed leaf _ _ _ _).mpr ⟨mem,by simp [visible,h]⟩

-- The equality holds for all leaf and parent implementations. No change
-- to the manifest's tip digest is necessary when a local slot is hidden.
theorem stubDoesNotProveScope (leaf : Nat → Entry B → D) (combine : D → D → D)
    (r : String) (body : B) :
    let localEntry : Entry B := ⟨some r,body⟩
    let hidden : List (Slot B D) := [.stub (leaf 0 localEntry)]
    hidden ≠ mask leaf (some r) 0 [localEntry] ∧
    root combine (commits leaf 0 hidden) =
      root combine (commits leaf 0 (mask leaf (some r) 0 [localEntry])) := by
  simp [mask,visible,commits]

-- A list of owners for Repository-private fields in an entry. It records
-- labels, not arbitrary opaque digest bytes.
def privateFor (r : String) (xs : List (Slot (List String) D)) :=
  xs.all fun s => match s with
    | .stub _ => true
    | .openEntry e => e.body.all (· == r)

theorem privacyExact (leaf : Nat → Entry (List String) → D) (xs : List (Entry (List String))) :
    privateFor r (mask leaf (some r) n xs) = true ↔
      ∀ e ∈ xs, visible (some r) e = true → ∀ owner ∈ e.body, owner = r := by
  induction xs generalizing n with
  | nil => simp [privateFor,mask]
  | cons e xs ih =>
    simp only [mask,List.forall_mem_cons]
    split <;> rename_i test <;> simp [privateFor] at ih ⊢
    all_goals simp [test,ih]

theorem enrollment (leaf : Nat → Entry (List String) → D) :
    privateFor "payroll" (mask leaf (some "payroll") 0 [⟨none,["acme"]⟩]) = false := by
  simp [privateFor,mask,visible]

theorem groupLanding (leaf : Nat → Entry (List String) → D) :
    privateFor "acme" (mask leaf (some "acme") 0 [⟨none,["acme","payroll"]⟩]) = false := by
  simp [privateFor,mask,visible]

#print axioms levelSize
#print axioms promoted
#print axioms length
#print axioms leavesPreserved
#print axioms rootPreserved
#print axioms disclosed
#print axioms foreignScopedEntryHidden
#print axioms globalEntryAlwaysShown
#print axioms stubDoesNotProveScope
#print axioms privacyExact
#print axioms enrollment
#print axioms groupLanding

end Wvn.BundleScope
