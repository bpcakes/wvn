/-
§§4.2, 6.2. One immutable authorized frame from FetchTrees or FetchBlobs. Byte positions
are naturals in [0,size). The transport decoder is responsible for turning
offset/length into this checked range without machine integer overflow.
-/
namespace Wvn.FrameAssembly
variable {B : Type}

structure Piece (B : Type) where
  offset : Nat
  len : Nat
  data : Nat → B

def covers (p : Piece B) (i : Nat) := p.offset ≤ i ∧ i < p.offset + p.len
def atByte (p : Piece B) (i : Nat) := p.data (i - p.offset)
abbrev Staging (B : Type) := Nat → Option B

def admissible (size : Nat) (s : Staging B) (p : Piece B) :=
  p.len > 0 ∧ p.len ≤ 1048576 ∧ p.offset + p.len ≤ size ∧
  ∀ i b, covers p i → s i = some b → b = atByte p i

open Classical in
noncomputable def put (s : Staging B) (p : Piece B) : Staging B :=
  fun i => if covers p i then some (atByte p i) else s i

theorem duplicate (s : Staging B) (p : Piece B) : put (put s p) p = put s p := by
  funext i
  by_cases hit : covers p i <;> simp [put, hit]

theorem reorder (s : Staging B) (p q : Piece B)
    (compatible : ∀ i, covers p i → covers q i → atByte p i = atByte q i) :
    put (put s p) q = put (put s q) p := by
  funext i
  by_cases a : covers p i
  · by_cases b : covers q i
    · simp [put, a, b, compatible i a b]
    · simp [put, a, b]
  · simp [put, a]

inductive Uploaded (size : Nat) : Staging B → Prop where
  | start : Uploaded size (fun _ => none)
  | write {s : Staging B} (prev : Uploaded size s) (p : Piece B) (ok : admissible size s p) :
      Uploaded size (put s p)

theorem noOverflow {s : Staging B} {size i : Nat} {b : B}
    (steps : Uploaded size s) (out : s i = some b) : i < size := by
  induction steps with
  | start => contradiction
  | write _ p ok ih =>
    by_cases hit : covers p i
    · exact Nat.lt_of_lt_of_le hit.2 ok.2.2.1
    · exact ih (by simpa [put, hit] using out)

theorem noConflict {size : Nat} {s : Staging B} {p : Piece B} (ok : admissible size s p)
    {i : Nat} {b : B} (old : s i = some b) : put s p i = some b := by
  by_cases hit : covers p i
  · simp [put, hit, ok.2.2.2 i b hit old]
  · simp [put, hit, old]

def Full (size : Nat) (s : Staging B) := ∀ i, i < size → ∃ b, s i = some b
def Exact (size : Nat) (expected : Nat → B) (s : Staging B) :=
  ∀ i, i < size → s i = some (expected i)

-- Every byte of each valid chunk matches its declared source. Full
-- coverage plus these local checks implies the exact hydrated frame.
theorem assemble {size : Nat} {expected : Nat → B} {s : Staging B} (ps : List (Piece B))
    (ok : ∀ p, p ∈ ps → ∀ i, covers p i → atByte p i = expected i)
    (prior : ∀ i b, s i = some b → b = expected i)
    (full : Full size (ps.foldl put s)) : Exact size expected (ps.foldl put s) := by
  induction ps generalizing s with
  | nil =>
    intro i lt
    obtain ⟨b,h⟩ := full i lt
    exact h.trans (congrArg some (prior i b h))
  | cons p tail ih =>
    apply ih (s := put s p) (fun q h => ok q (.tail _ h)) _ full
    intro i b hit
    by_cases inPiece : covers p i
    · have eq : some (atByte p i) = some b := by simpa [put,inPiece] using hit
      exact (Option.some.inj eq).symm.trans (ok p (.head _) i inPiece)
    · exact prior i b (by simpa [put,inPiece] using hit)

theorem incomplete {size : Nat} {s : Staging B}
    (i : Nat) (inside : i < size) (missing : s i = none) : ¬Full size s := by
  intro full
  obtain ⟨b,h⟩ := full i inside
  rw [missing] at h
  contradiction

#print axioms duplicate
#print axioms reorder
#print axioms noOverflow
#print axioms noConflict
#print axioms assemble
#print axioms incomplete
end Wvn.FrameAssembly
