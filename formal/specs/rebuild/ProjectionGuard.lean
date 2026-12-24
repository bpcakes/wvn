import ProjectionProduct
import LogSchemas

/- PS-PROJ-00..08. Effect bounds for the signed-prefix review profile.
   These are necessary conditions on a trace, independent of the changed
   bits supplied to KernelEvent. They describe the frame installation
   cut (including already visible Pack keys) and individual local steps.
   A permitted write does not by itself establish the domain transition. -/
namespace Wvn.ProjectionGuard
open ProjectionProduct
open SequenceWire (Digest)

inductive Cause where
  | frame (raw : ByteArray)
  | runtime (kind : Nat)

-- PS-PROJ-06 groups live rows with credentials, both stop sets, live
-- dependencies, consumed groups, next admission numbers, policies and
-- primary branches at coordinate 33. Creation initializes the
-- allocator. SetAccessGrant can select an existing primary (variant 2).
def targets : Nat → List Nat
  | 0 => [1,2,9,10,11]
  | 1 => [1,2,22]
  | 2 => [33,39]
  | 3 => [9,10,39]
  | 4 => [10,39]
  | 5 | 6 => [10,39]
  | 7 => [11,12,33,39]
  | 8 => [13,39]
  | 9 => [6,39]
  | 10 => [14,15,22,31,32,33,35,39]
  | 11 => [31,32,33,35,39]
  | 12 => [31,32,39]
  | 13 => [23]
  | 14 => [14,15,22,25,26,35]
  | 15 => [27,39]
  | 16 => [31,33,35,39]
  | 17 => [28,29,30,31,32,33,35,39]
  | 18 => [36,39]
  | 19 => [38,39]
  | 20 => [14,15,16,22,28,39]
  | 21 => [14,15,22,39]
  | _ => []

def runtime : Nat → Option (List Nat)
  | 0 => some [3]       -- node observation
  | 1 => some [6,20]    -- checkpoint observation
  | 2 => some [17,22]   -- staged upload
  | 3 => some [18]      -- reader pin
  | 4 => some [21]      -- cache
  | 5 => some [24]      -- job lease
  | 6 => some [34]      -- lane
  | 7 => some [37]      -- bisect
  | 8 => some [19]      -- delete records
  | 9 => some [15]      -- unreferenced physical incarnation
  | 10 => some []       -- observation without mutation
  | 11 => some [3,6,17,18,22,24,34,37]  -- restart before serving
  | _ => none

def scope : Cause → Option (List Nat)
  | .frame bytes => do
    let tags ← LogSchemas.tags bytes
    return [0,4,5,7,40] ++ tags.flatMap targets
  | .runtime k => runtime k

abbrev Cell := Option Digest
abbrev Snapshot := Store Cell
abbrev Input := Cause × List Digest

def progress (s t : Snapshot) : Cause → Bool
  | .runtime _ => true
  | .frame _ => decide (s 0 ≠ t 0 ∧ s 5 ≠ t 5 ∧ s 7 ≠ t 7)

def overlay (s t : Snapshot) (keys : List Nat) : Snapshot :=
  fun i => if i ∈ keys then t i else s i

-- Construct the authorized post-image and compare the entire declaration.
-- A stale flag or a declaration changing a disjoint field cannot commit.
def step (s : Snapshot) (input : Input) : Option Snapshot := do
  let keys ← scope input.1
  let raw := observe input.2
  let t := overlay s raw keys
  guard (input.2.length = 41 && progress s t input.1 &&
    (List.range 41).all (fun i => t i == raw i))
  return t

def accepts (a b : List Digest) (c : Cause) :=
  decide (a.length = 41) && (step (observe a) (c,b)).isSome

theorem effect (yes : step s (c,post) = some t) :
    ∃ keys, scope c = some keys ∧ footprint s t keys ∧
      progress s t c = true ∧ ∀ k, k < 41 → t k = post[k]? := by
  simp [step,Option.bind_eq_some_iff] at yes
  obtain ⟨ks,cut,⟨_,gate⟩,rfl⟩ := yes
  unfold guard at gate
  split at gate
  case isFalse => contradiction
  rename_i h
  obtain ⟨⟨_,advance⟩,equal⟩ := h
  refine ⟨ks,cut,?_,advance,?_⟩
  · intro k diff
    exact Classical.byContradiction fun miss => diff (by simp [overlay,miss])
  · intro k h
    exact equal _ h

theorem silent (yes : step s (c,post) = some t) (cut : scope c = some ks)
    (miss : ∀ i ∈ indices m, i ∉ ks) : project s m = project t m := by
  obtain ⟨k,eq,h,_⟩ := effect yes
  rw [cut] at eq
  cases eq
  exact disjoint h miss

theorem installed (yes : step s (.frame raw,post) = some t) :
    project s 0 ≠ project t 0 ∧ project s 1 ≠ project t 1 := by
  obtain ⟨_,_,_,p,_⟩ := effect yes
  exact appendLength (of_decide_eq_true p).1

-- The relation is indexed by the local coordinate list. It never needs
-- the other seven endpoint vectors to check an unchanged observation.
def permits (ks : List Nat) (m : Family) (a b : List Cell) :=
  a.length = (indices m).length ∧ b.length = a.length ∧
  ∀ j k : Nat, (indices m)[j]? = some k → k ∉ ks → a[j]? = b[j]?

def allowed : Relations Cell := fun m a b =>
  ∃ c ks, scope c = some ks ∧ permits ks m a b

theorem enabled : LocalProof step allowed := by
  intro s input t ok m _
  obtain ⟨c,post⟩ := input
  obtain ⟨ks,cut,writes,_⟩ := effect ok
  refine ⟨c,ks,cut,by simp [project],by simp [project],?_⟩
  intro j k hit miss
  have eq : s k = t k := Classical.byContradiction fun diff => miss (writes k diff)
  simp [project,List.getElem?_map,hit,eq]

theorem path (ok : LogReplay.replay step s inputs = some t) :
    Path allowed m (project s m) (project t m) :=
  history enabled ok m

theorem runtimePreserves (yes : step s (.runtime n,post) = some t) :
    s 0 = t 0 ∧ s 7 = t 7 ∧ s 40 = t 40 := by
  obtain ⟨ks,keys,writes,_⟩ := effect yes
  have fixed : 0 ∉ ks ∧ 7 ∉ ks ∧ 40 ∉ ks := by
    simp only [scope,runtime] at keys
    split at keys <;> cases keys <;> decide
  exact ⟨Classical.byContradiction (fun h => fixed.1 (writes _ h)),
    Classical.byContradiction (fun h => fixed.2.1 (writes _ h)),
    Classical.byContradiction (fun h => fixed.2.2 (writes _ h))⟩

theorem reported (ok : accepts a b cause = true) :
    ∃ t, step (observe a) (cause,b) = some t ∧
      ∀ m, project t m = project (observe b) m := by
  obtain ⟨t,run⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨_,_,_,_,all⟩ := effect run
  exact ⟨t,run,fun m => between.mpr fun k mem => all k (bounded m k mem)⟩

theorem unrelated (ok : accepts a b c = true) (mask : scope c = some keys)
    (miss : ∀ i ∈ indices m, i ∉ keys) : stutter a b m = true := by
  obtain ⟨_,h,agrees⟩ := reported ok
  exact decide_eq_true (Eq.trans (silent h mask miss) (agrees m))

theorem appendEvents (ok : accepts a b (.frame raw) = true) :
    stutter a b 0 = false ∧ stutter a b 1 = false := by
  obtain ⟨_,h,agrees⟩ := reported ok
  obtain ⟨h0,h1⟩ := installed h
  simp only [stutter,← agrees,decide_eq_false_iff_not,h0,h1,not_false_eq_true,and_self]

-- A frame containing only RedactContent cannot edit the dependency
-- or stop-marker state at M6 coordinate 33. A local restart also has
-- no such transition. These are constraints on incremental projection.
theorem redaction (ok : accepts a b (.frame raw) = true)
    (only : LogSchemas.tags raw = some [20]) : a[33]? = b[33]? := by
  have mask : scope (.frame raw) = some ([0,4,5,7,40] ++ targets 20) := by
    simp [scope,only]
  have silentAt := unrelated (m := 5) ok mask (by decide)
  exact (observed a b).mp silentAt 33 (by decide)

theorem restart (ok : accepts a b (.runtime 11) = true) : a[33]? = b[33]? := by
  obtain ⟨t,h,_⟩ := reported ok
  obtain ⟨keys,same,write,_,agree⟩ := effect h
  have fixed : 33 ∉ keys := by
    simp [scope,runtime] at same
    subst keys
    decide
  exact Eq.trans (show observe a 33 = t 33 from
    Classical.byContradiction fun diff => fixed (write _ diff)) (agree _ (by decide))

#print axioms redaction
#print axioms restart
#print axioms effect
#print axioms silent
#print axioms installed
#print axioms enabled
#print axioms path
#print axioms runtimePreserves
#print axioms reported
#print axioms unrelated
#print axioms appendEvents

end Wvn.ProjectionGuard
