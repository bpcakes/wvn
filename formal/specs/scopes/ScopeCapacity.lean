/- Bound expanded path occurrences even when many names reference the same Tree. -/
namespace Wvn.ScopeCapacity

abbrev Path := List String

def paths : Nat → List Path
  | 0 => [["f"]]
  | n+1 => (paths n).map ("a" :: ·) ++ (paths n).map ("b" :: ·)

theorem count (n : Nat) : (paths n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [paths,ih,Nat.pow_succ,Nat.mul_two]

theorem separated (n : Nat) : (paths n).Nodup := by
  induction n with
  | zero => simp [paths]
  | succ n ih =>
    simp only [paths,List.Nodup,List.pairwise_append,List.pairwise_map]
    refine ⟨ih.imp (by simp),ih.imp (by simp),?_⟩
    intro x h y k
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
    simp

theorem lengths (hit : p ∈ paths n) :
    p.length = n + 1 ∧ ∀ s ∈ p, s = "a" ∨ s = "b" ∨ s = "f" := by
  induction n generalizing p with
  | zero => simp [paths] at hit; simp [hit]
  | succ n ih =>
    simp only [paths,List.mem_append,List.mem_map] at hit
    rcases hit with ⟨q,h,rfl⟩|⟨q,h,rfl⟩ <;>
      obtain ⟨len,all⟩ := ih h <;> simp [len] <;> exact all

theorem enough {α : Type} [DecidableEq α] {xs ys : List α} (nodup : xs.Nodup) (all : ∀ p ∈ xs, p ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have hit := all a (.head _)
    have pos := List.length_pos_of_mem hit
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nodup
    have le := ih (ys := ys.erase a) unique (by
      intro p h
      have ne : p ≠ a := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (all p (.tail _ h)))
    rw [List.length_erase_of_mem hit] at le
    simp only [List.length_cons]; omega

def directories : Nat → List Path
  | 0 => [[]]
  | n+1 => [] :: ((directories n).map ("a" :: ·) ++ (directories n).map ("b" :: ·))

theorem dirCount (n : Nat) : (directories n).length + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [directories,List.length_cons,List.length_append,List.length_map,List.length_map,
        Nat.pow_succ _ (n+1)]
    omega

theorem dirNames (n : Nat) : (directories n).Nodup := by
  induction n with
  | zero => simp [directories]
  | succ n ih =>
    rw [directories,List.nodup_cons]
    refine ⟨by simp,?_⟩
    simp only [List.Nodup,List.pairwise_append,List.pairwise_map]
    refine ⟨ih.imp (by simp),ih.imp (by simp),?_⟩
    intro x h y k
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
    simp

#print axioms count
#print axioms separated
#print axioms lengths
#print axioms enough
#print axioms dirCount
#print axioms dirNames

end Wvn.ScopeCapacity
