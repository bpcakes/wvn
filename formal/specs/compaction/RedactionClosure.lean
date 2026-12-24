import PrincipalKeys
import LogBounds

/- PS-MUT-GC-01. Catalog survival is indexed by role as well as digest.
   Tombstones apply to every physical copy of a targeted digest. A payload
   has at most two physical dependency edges after the root lookup. -/
namespace Wvn.RedactionClosure

structure Member where
  id : Nat
  kind : Nat
  deriving DecidableEq, BEq, Repr

structure Row where
  key : Nat
  member : Member
  deps : List Member
  deriving DecidableEq, Repr

abbrev Catalog := List Row
abbrev Tombstones := List Nat

def covered (rows : Catalog) (erased : Tombstones) : Nat → Member → Bool
  | 0,m => !erased.contains m.id && rows.any (fun x => decide (x.member = m ∧ x.deps = []))
  | n+1,m => !erased.contains m.id && rows.any (fun x =>
      decide (x.member = m) && x.deps.all (covered rows erased n))

theorem authenticated (ok : covered rows tomb n m = true) :
    m.id ∉ tomb ∧ ∃ x ∈ rows, x.member = m := by
  cases n
  · simp [covered] at ok
    obtain ⟨h,x,p,e,_⟩ := ok
    exact ⟨h,x,p,e⟩
  · simp [covered] at ok
    obtain ⟨h,x,p,e,_⟩ := ok
    exact ⟨h,x,p,e⟩

theorem descends (ok : covered rows tomb (n+1) m = true) :
    ∃ x ∈ rows, x.member = m ∧ ∀ child ∈ x.deps, covered rows tomb n child = true := by
  simp only [covered,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact ok.2

structure Plan where
  targets : List Nat
  remove : List Nat
  added : Catalog
  deriving DecidableEq, Repr

def after (before : Catalog) (p : Plan) : Catalog :=
  (before.filter fun row => !p.remove.contains row.key) ++ p.added

def indexed (rows : Catalog) (m : Member) :=
  rows.any fun x => decide (x.member = m)

def acceptable (old : Catalog) (erased : Tombstones) (p : Plan) : Bool :=
  let now := after old p
  let tomb := p.targets ++ erased
  now.all (fun row => !tomb.contains row.member.id) &&
    old.all (fun row => tomb.contains row.member.id || covered now tomb 2 row.member) &&
    now.all (fun row => covered now tomb 2 row.member)

theorem noResidue (ok : acceptable rows tomb p = true)
    (x : Row) (mem : x ∈ after rows p) : x.member.id ∉ p.targets ∧ x.member.id ∉ tomb := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1 x mem
  simpa using h

theorem survivor (ok : acceptable rows tomb p = true)
    (x : Row) (mem : x ∈ rows) (notHit : x.member.id ∉ p.targets)
    (live : x.member.id ∉ tomb) : covered (after rows p) (p.targets ++ tomb) 2 x.member = true := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).2 x mem
  simpa [notHit,live] using h

theorem mustRetire (ok : acceptable rows tomb p = true)
    (x : Row) (mem : x ∈ rows) (hit : x.member.id ∈ p.targets) : x.key ∈ p.remove := by
  by_cases h : x.key ∈ p.remove
  · exact h
  · have still : x ∈ after rows p := List.mem_append_left _ (List.mem_filter.mpr ⟨mem,by simp [h]⟩)
    exact False.elim ((noResidue ok x still).1 hit)

theorem sameRole (ok : acceptable rows tomb p = true)
    (x : Row) (mem : x ∈ rows) (keep : x.member.id ∉ p.targets) (live : x.member.id ∉ tomb) :
    ∃ replacement ∈ after rows p,
      replacement.member.id = x.member.id ∧ replacement.member.kind = x.member.kind := by
  obtain ⟨_,r,h,eq⟩ := authenticated (survivor ok x mem keep live)
  exact ⟨r,h,congrArg Member.id eq,congrArg Member.kind eq⟩

structure State where
  catalog : Catalog
  erased : Tombstones
  epoch : Nat

def update (s : State) (p : Plan) : Option State := do
  guard (acceptable s.catalog s.erased p)
  let n ← LogBounds.increment s.epoch
  return ⟨after s.catalog p,p.targets ++ s.erased,n⟩

theorem post (ok : update s p = some t) :
    acceptable s.catalog s.erased p = true ∧ t.catalog = after s.catalog p ∧
    t.erased = p.targets ++ s.erased ∧ t.epoch = s.epoch+1 ∧ t.epoch < LogBounds.M := by
  simp [update,guard,bind,pure,failure,Option.bind_eq_some_iff,LogBounds.incrementIff] at ok
  obtain ⟨h,_,⟨lt,rfl⟩,rfl⟩ := ok
  exact ⟨h,rfl,rfl,rfl,lt⟩

theorem monotone (ok : update s p = some t) (h : i ∈ s.erased) : i ∈ t.erased := by
  rw [(post ok).2.2.1]
  exact List.mem_append_right _ h

theorem revokesAll (ok : update s p = some t)
    (before : LogBounds.counterSum s.epoch scope = some generation) :
    LogBounds.counterSum t.epoch scope ≠ some generation := by
  have next := (post ok).2.2.2.1
  exact LogBounds.taintRevocation before (Or.inl (by omega)) (by omega) (Nat.le_refl _)

-- The old and new data Packs of the byte fixture. A signed receipt, its
-- artifact and its source Revision survive, the transcript does not.
def pre : Catalog := [⟨1,⟨1,3⟩,[]⟩,⟨1,⟨2,3⟩,[]⟩,⟨4,⟨3,6⟩,[]⟩,⟨5,⟨4,9⟩,[]⟩]
def replace : Plan := ⟨[2],[1],[⟨6,⟨1,3⟩,[]⟩]⟩

theorem rewrite :
    acceptable pre [] replace = true ∧
    acceptable pre [] {replace with added := []} = false ∧
    acceptable pre [] {replace with added := [⟨6,⟨1,4⟩,[]⟩]} = false ∧
    acceptable pre [] {replace with remove := []} = false := by decide

theorem sharedDictionary :
    let rows := [Row.mk 1 ⟨7,5⟩ [],Row.mk 2 ⟨8,4⟩ [⟨7,5⟩],Row.mk 3 ⟨9,2⟩ [⟨8,4⟩]]
    let p : Plan := ⟨[7],[1],[]⟩
    covered rows [] 2 ⟨9,2⟩ = true ∧ indexed (after rows p) ⟨9,2⟩ = true ∧
    acceptable rows [] p = false ∧
    acceptable rows [] ⟨[7],[1,2],[⟨4,⟨8,4⟩,[]⟩]⟩ = true := by decide

-- This satisfies non-target survival, yet leaves no receipt bytes for
-- a verifier which must recheck every historical Receipt signature.
theorem missingReceipt :
    let rows := [Row.mk 1 ⟨11,9⟩ []]
    let p : Plan := ⟨[11],[1],[]⟩
    acceptable rows [] p = true ∧ indexed (after rows p) ⟨11,9⟩ = false := by decide

#print axioms authenticated
#print axioms descends
#print axioms noResidue
#print axioms survivor
#print axioms mustRetire
#print axioms sameRole
#print axioms post
#print axioms monotone
#print axioms revokesAll
#print axioms rewrite
#print axioms sharedDictionary
#print axioms missingReceipt

end Wvn.RedactionClosure
