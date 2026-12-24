import ReadPath
/- Scope-tagged hydration at the stream and Slot handoff. A tag must include
   the complete disclosure of an indivisible object, including embedded
   metadata. Deriving that footprint from the binary format is separate. -/
namespace Wvn.Bundles
open Authority

inductive Form where
  | frame | row | physicalName | gap

structure UnitOfData (B : Type) where
  repo : Nat
  required : List Nat
  form : Form
  value : B

structure Recipient where
  grant : Grant
  actor : Nat
  atTime : Nat
  readVerb : Nat

def can (r : Recipient) (repo path : Nat) :=
  May r.grant r.atTime r.actor r.readVerb ⟨repo,path⟩

def entire (r : Recipient) (repo : Nat) := ∀ path, can r repo path

variable {B : Type}

def authorized (r : Recipient) (x : UnitOfData B) :=
  x.form = .frame ∧ (entire r x.repo ∨ (x.required ≠ [] ∧ ∀ p, p ∈ x.required → can r x.repo p))

open Classical in
noncomputable def project (r : Recipient) (xs : List (UnitOfData B)) :=
  xs.filter (fun x => decide (authorized r x))

-- The two checks may observe different grants, revocations and clocks.
noncomputable def release (stream handoff : Recipient) (xs : List (UnitOfData B)) :=
  project handoff (project stream xs)

variable {r h : Recipient} {x : UnitOfData B} {xs : List (UnitOfData B)}

theorem exactProjection : x ∈ project r xs ↔ x ∈ xs ∧ authorized r x := by
  simp [project]

theorem handoff : x ∈ release r h xs ↔ x ∈ xs ∧ authorized r x ∧ authorized h x := by
  simp only [release,exactProjection,and_assoc]

theorem restricted (ok : authorized r x) (limited : ¬entire r x.repo) :
    x.form = .frame ∧ x.required ≠ [] ∧ ∀ p, p ∈ x.required → can r x.repo p :=
  ⟨ok.1,ok.2.resolve_left limited⟩

theorem allPaths (ok : authorized r x) {p : Nat} (need : p ∈ x.required) :
    can r x.repo p := by
  rcases ok.2 with full | ⟨_,paths⟩
  · exact full p
  · exact paths p need

theorem whole (ok : entire r r.grant.repo)
    (one : ∀ a, a ∈ xs → a.repo = r.grant.repo ∧ a.form = .frame) : project r xs = xs := by
  classical
  apply List.filter_eq_self.mpr
  intro a present
  apply decide_eq_true
  exact ⟨(one a present).2,Or.inl (by rw [(one a present).1]; exact ok)⟩

theorem ownRepo (ok : authorized r x) : x.repo = r.grant.repo := by
  rcases ok.2 with full | ⟨nonempty,paths⟩
  · exact (full 0).2.2.2.1
  · cases e : x.required with
    | nil => contradiction
    | cons p rest => exact (paths p (by simp [e])).2.2.2.1

theorem blocked (stop : ¬h.grant.valid h.atTime ∨ h.grant.expires ≤ h.atTime ∨
    h.actor ≠ h.grant.actor ∨ x.repo ≠ h.grant.repo ∨ ¬h.grant.verb h.readVerb) :
    x ∉ release r h xs := by
  intro present
  have allowed := (handoff.mp present).2.2
  have anyPath : ∃ p, can h x.repo p := by
    rcases allowed.2 with full | ⟨nonempty,paths⟩
    · exact ⟨0,full 0⟩
    · cases e : x.required with
      | nil => contradiction
      | cons p rest => exact ⟨p,paths p (by simp [e])⟩
  obtain ⟨p,valid,live,actor,repo,verb,_⟩ := anyPath
  rcases stop with a | b | c | d | e
  · exact a valid
  · exact Nat.not_lt_of_ge b live
  · exact c actor
  · exact d repo
  · exact e verb

theorem noPhysicalMetadata (other : x.form ≠ .frame) :
    x ∉ release r h xs := fun exposed =>
  other (handoff.mp exposed).2.1.1

theorem deniedSibling {p : Nat} (inside : p ∈ x.required) (forbidden : ¬can h x.repo p) :
    x ∉ release r h xs :=
  fun exposed => forbidden (allPaths (handoff.mp exposed).2.2 inside)

theorem hiddenSuffix (extra : List (UnitOfData B))
    (hidden : ∀ a, a ∈ extra → ¬authorized r a) :
    release r h (xs ++ extra) = release r h xs := by
  have empty : project r extra = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a hit
    obtain ⟨member,ok⟩ := exactProjection.mp hit
    exact hidden a member ok
  have front : project r (xs ++ extra) = project r xs ++ project r extra :=
    List.filter_append _ _
  rw [release,front,empty,List.append_nil]
  rfl

-- A mixed Tree carries two directory entries. A successful check on the
-- first entry does not authorize exposing the second one in the same frame.
theorem mixedTree :
    ∃ (r : Recipient) (tree : UnitOfData (List Nat)) (p q : Nat),
    tree.form = .frame ∧ p ∈ tree.required ∧ q ∈ tree.required ∧
    can r tree.repo p ∧ ¬can r tree.repo q ∧ ¬authorized r tree := by
  let r : Recipient := ⟨⟨1,2,2,10,fun _ => True,fun _ => True,fun p => p = 9,
    fun _ => True⟩,2,0,1⟩
  let tree : UnitOfData (List Nat) := ⟨1,[0,9],.frame,[0,9]⟩
  have no : ¬can r tree.repo 9 := fun ok => ok.2.2.2.2.2.2 rfl
  refine ⟨r,tree,0,9,rfl,by simp [tree],by simp [tree],?_,no,?_⟩
  · exact ⟨trivial,by decide,rfl,rfl,trivial,trivial,by simp [r]⟩
  · exact fun ok => no (allPaths ok (by simp [tree]))

#print axioms exactProjection
#print axioms handoff
#print axioms restricted
#print axioms allPaths
#print axioms whole
#print axioms ownRepo
#print axioms blocked
#print axioms noPhysicalMetadata
#print axioms deniedSibling
#print axioms hiddenSuffix
#print axioms mixedTree
end Wvn.Bundles
