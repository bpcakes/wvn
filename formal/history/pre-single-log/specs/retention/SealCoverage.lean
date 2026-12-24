import VectorBackup
import FrameWire
/- sharded WIRE-CTL-09 and RFC §3.1. Even a Repository that has never
   appended a local frame needs an explicit row in backup.db. -/
namespace Wvn.SealCoverage
open VectorBackup WireCbor WireFields JournalFrame

-- A text-only shard grammar is an intentionally invalid control.
def named (label : Nat → String) : Shard → Data
  | .control => .text "control"
  | .repo r => .text (shardName (label r))

abbrev Represents (f : Shard → Data) (m : VectorBackup.Map) (pairs : List (Data × Data)) :=
  ∀ sh n, m sh = some n → (f sh,Data.nat n) ∈ pairs

theorem impossible (committed : Committed e b d start logs ordinal now)
    (created : r ∈ (d.projected .control).roster)
    (coverage : Represents (named label) b.cursors pairs) : FrameWire.cut (.map pairs) = false := by
  obtain ⟨n,row⟩ := (committed.domain r).mpr created
  have required := coverage (.repo r) n (committed.bookedMap.symm ▸ row)
  exact FrameWire.noCut (repo := label r) required

-- Published representation. Reuse the two different JournalFrame
-- ShardId variants, preserving the control/Repository distinction for
-- a Repository literally named "control". This is not a wire exception.
def tagged (label : Nat → String) : Shard → Data
  | .control => .array [.nat 0,.array []]
  | .repo r => .array [.nat 1,.text (label r)]

theorem distinct {label : Nat → String} (unique : ∀ x y, label x = label y → x = y) :
    tagged label a = tagged label b → a = b := by
  cases a <;> cases b <;> simp [tagged]
  exact unique _ _

def packRows (f : Shard → Data) (xs : List (Shard × Nat)) :=
  xs.map fun e => (f e.1,Data.nat e.2)

theorem lossless {label : Nat → String} (unique : ∀ x y, label x = label y → x = y) :
    (tagged label s,Data.nat n) ∈ packRows (tagged label) xs ↔ (s,n) ∈ xs := by
  constructor
  · intro h
    obtain ⟨⟨sh,k⟩,hit,eq⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq,Data.nat.injEq] at eq
    rwa [← distinct unique eq.1,← eq.2]
  · exact List.mem_map_of_mem

-- An exact map must include one control row in addition to the roster.
theorem rosterBound (sized : (packRows (tagged label) ((.control,n)::rows)).length ≤ maxArray) :
    rows.length ≤ 65535 := by
  simp [packRows,maxArray] at sized
  omega

theorem missingZero {rows : List (Shard × Nat)} {m : VectorBackup.Map} (exact : ∀ sh v, (sh,v) ∈ rows ↔ m sh = some v)
    (required : m (.repo r) = some 0) :
    (tagged label (.repo r),Data.nat 0) ∈ packRows (tagged label) rows :=
  List.mem_map_of_mem ((exact _ _).mpr required)

#print axioms impossible
#print axioms distinct
#print axioms lossless
#print axioms rosterBound
#print axioms missingZero
end Wvn.SealCoverage
