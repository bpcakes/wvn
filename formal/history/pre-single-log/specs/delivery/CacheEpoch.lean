import Capacity
import Windows
/- §3.1 item 2 and §4.2. A load first registers its physical
   request key. Joining a flight or using its cached result adds no call.
   This models a residency epoch retaining completed entries and failures. -/
namespace Wvn.CacheEpoch
open Delivery Capacity Windows

def starts (seen : List Nat) : List Nat → List Nat
  | [] => []
  | k :: ks => if k ∈ seen then starts seen ks
               else k :: starts (k :: seen) ks

theorem actual (seen ks : List Nat) (k : Nat) :
    k ∈ starts seen ks ↔ k ∈ ks ∧ k ∉ seen := by
  induction ks generalizing seen with
  | nil => simp [starts]
  | cons a xs ih =>
    rw [starts]
    split <;> simp only [List.mem_cons,ih] <;> grind

theorem noRepeat (seen ks : List Nat) : (starts seen ks).Nodup := by
  induction ks generalizing seen with
  | nil => exact .nil
  | cons a xs ih =>
    rw [starts]
    split
    · exact ih _
    · exact List.nodup_cons.mpr ⟨by simp [actual],ih _⟩

theorem calls (seen : List Nat) (requests : List Need) (packs : List Nat) (sizes : Nat → Nat)
    (bounded : ∀ p, p ∈ packs → sizes p ≤ limit)
    (eligible : ∀ n, n ∈ requests → valid sizes packs n) :
    (starts seen (requests.map route)).length ≤ packs.length * 9 := by
  refine Nat.le_trans (count (noRepeat _ _) ?_) (cold requests packs sizes bounded eligible)
  intro k hit
  exact (served _ k).mpr ((actual _ _ _).mp hit).1

-- Serial completed requests are enough to exhibit the ambiguity. If an
-- unpinned window may be dropped within one generation, single-flight
-- enforces no upper bound on the number of calls in that generation.
inductive Action where
  | get (k : Nat)
  | evict (k : Nat)

def traffic (residentKeys : List Nat) : List Action → List Nat
  | [] => []
  | .evict k :: rest => traffic (residentKeys.erase k) rest
  | .get k :: rest => if k ∈ residentKeys then traffic residentKeys rest
                      else k :: traffic (k :: residentKeys) rest

def churn (k : Nat) : Nat → List Action
  | 0 => []
  | n+1 => .get k :: .evict k :: churn k n

theorem arbitraryCalls (k n : Nat) : traffic [] (churn k n) = List.replicate n k := by
  induction n with
  | zero => rfl
  | succ n ih => simp [churn,traffic,ih,List.replicate_succ]

theorem tenth :
    let need := Need.payload 1 0
    valid (fun _ => 1) [1] need ∧
    9 < (traffic [] (churn (route need) 10)).length ∧
    (flights (traffic [] (churn (route need) 10))).length = 1 := by
  exact ⟨⟨by simp,by decide⟩,by decide,by decide⟩

structure Budget where
  ram : Nat
  nvme : Nat

def admits (size : Nat → Budget) (cap : Budget) (pins : List Nat) :=
  fits (fun i => (size i).ram) cap.ram pins ∧
  fits (fun i => (size i).nvme) cap.nvme pins

def within (size : Nat → Budget) (cap : Budget) (pins actualKeys : List Nat) :=
  resident (fun i => (size i).ram) cap.ram pins actualKeys ∧
  resident (fun i => (size i).nvme) cap.nvme pins actualKeys

-- Size must aggregate all simultaneously held copies of that physical key
-- in each tier. It is not necessarily the compressed size of the Pack.
theorem both (size : Nat → Budget) (cap : Budget) (active staged readers : List Nat) :
    admits size cap (active ++ staged ++ readers) ↔
      ∃ keys, within size cap active keys ∧ within size cap staged keys ∧
        within size cap readers keys := by
  generalize h : active ++ staged ++ readers = pins
  constructor
  · rintro ⟨ram,disk⟩
    have share : ∀ xs, (∀ k, k ∈ xs → k ∈ pins) → within size cap xs (flights pins) := by
      intro xs contained
      have kept := fun i m => (served pins i).mpr (contained i m)
      exact ⟨⟨ram,kept⟩,disk,kept⟩
    refine ⟨_,share active ?_,share staged ?_,share readers ?_⟩ <;>
      intro k hit <;> simp [← h,hit]
  · rintro ⟨ks,a,s,r⟩
    have all : ∀ k, k ∈ pins → k ∈ ks := by
      intro k m
      rw [← h,List.mem_append,List.mem_append] at m
      rcases m with (m|m)|m
      · exact a.1.2 k m
      · exact s.1.2 k m
      · exact r.1.2 k m
    exact ⟨(admission _ _ _).mpr ⟨ks,a.1.1,all⟩,(admission _ _ _).mpr ⟨ks,a.2.1,all⟩⟩

theorem readerMatters :
    let size := fun (_ : Nat) => Budget.mk 1 2
    let cap := Budget.mk 3 4
    admits size cap ([0] ++ [1] ++ [1]) ∧ ¬ admits size cap ([0] ++ [1] ++ [2]) := by
  simp [admits,fits,cost,flights]

#print axioms actual
#print axioms noRepeat
#print axioms calls
#print axioms arbitraryCalls
#print axioms tenth
#print axioms both
#print axioms readerMatters
end Wvn.CacheEpoch
