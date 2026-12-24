import CheckWire
import TreeReader
/- sharded CORE-02, sharded WIRE-TREE-01 and sharded WIRE-CHK-02.
   A content-addressed DAG can describe many paths with very few Trees.
   Resolve both child names, counting directory occurrences by path. -/
namespace Wvn.ScopeCapacity
open WireCbor BonsaiTree BonsaiWire TreeReader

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

inductive Binary (s : Store) : Nat → Node → Prop where
  | last (found : Data.array [.text "f",e] ∈ t.entries) (file : leaf e = true) :
      Binary s 0 t
  | pair (left : Data.array [.text "a",dir c] ∈ t.entries)
      (right : Data.array [.text "b",dir c] ∈ t.entries)
      (child : load s false c.id = some c) (more : Binary s k c) :
      Binary s (k+1) t

theorem allPaths (ok : Binary s k t) (hit : p ∈ paths k) :
    ∃ e, Resolves s t p e := by
  induction ok generalizing p with
  | last member isFile =>
    simp [paths] at hit
    subst p
    exact ⟨_,.here member isFile⟩
  | pair left right child _ ih =>
    simp only [paths,List.mem_append,List.mem_map] at hit
    rcases hit with ⟨q,h,rfl⟩|⟨q,h,rfl⟩
    · obtain ⟨e,step⟩ := ih h
      exact ⟨e,.childPath left child step⟩
    · obtain ⟨e,step⟩ := ih h
      exact ⟨e,.childPath right child step⟩

def levels (s : Store) : Nat → Node → Bool
  | 0,t => match t.entries with
    | [.array [.text "f",e]] => leaf e
    | _ => false
  | n+1,t => match t.entries with
    | [.array [.text "a",.array [.nat 2,.array [.bytes a,.flag c,.flag m]]],
       .array [.text "b",.array [.nat 2,.array [.bytes b,.flag d,.flag u]]]] =>
      (load s false a).any fun child =>
        decide (a = b ∧ c = d ∧ m = u ∧ child.conflict = c ∧ child.submodule = m) &&
        levels s n child
    | _ => false

theorem sound (yes : levels s k t = true) : Binary s k t := by
  induction k generalizing t with
  | zero =>
    rw [levels] at yes
    split at yes
    · rename_i h
      exact .last (by rw [h]; exact .head _) yes
    · contradiction
  | succ n ih =>
    rw [levels] at yes
    split at yes
    · rename_i a c m b d u h
      cases eq : load s false a with
      | none => simp [eq] at yes
      | some x =>
        have same := (authenticated eq).1
        simp [eq] at yes
        obtain ⟨⟨rfl,rfl,rfl,cf,md⟩,ok⟩ := yes
        apply Binary.pair _ _ _ (ih ok)
        · simp [h,dir,same,cf,md]
        · simp [h,dir,same,cf,md]
        · exact same.symm ▸ eq
    · contradiction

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

def represents (s : Store) (t : Node) (xs : List (Data × Data)) :=
  ∀ p e, Resolves s t p e → some p ∈ xs.map (RevisionWire.path ∘ Prod.fst)

theorem minEntries (valid : Binary s k t) (total : represents s t xs) :
    2^k ≤ xs.length := by
  let keys := xs.map (fun x => (RevisionWire.path x.1).getD [])
  have le : (paths k).length ≤ keys.length := by
    apply enough (separated k)
    intro p member
    obtain ⟨e,r⟩ := allPaths valid member
    obtain ⟨kv,inMap,h⟩ := List.mem_map.mp (total p e r)
    exact List.mem_map.mpr ⟨kv,inMap,by simpa [Function.comp_def] using congrArg (·.getD []) h⟩
  simpa [keys,count] using le

theorem unrepresentable (yes : levels s k t = true) (tooWide : 16 < k)
    (legal : CheckWire.manifest (.array [.nat 1,.flag true,.map xs,.array dirs]) = true) :
    ¬ represents s t xs := by
  intro all
  have large := minEntries (sound yes) all
  have limit := (CheckWire.directories legal).1
  simp only [CheckWire.objectMap,Bool.and_eq_true,decide_eq_true_eq] at limit
  have bigger : 2^17 ≤ 2^k := Nat.pow_le_pow_right (by decide) tooWide
  omega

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

theorem childOf (member : p ∈ directories k) : ∃ a rest, p ++ a :: rest ∈ paths k := by
  induction k generalizing p with
  | zero =>
    simp [directories] at member
    exact ⟨"f",[],by simp [member,paths]⟩
  | succ n ih =>
    simp only [directories,List.mem_cons,List.mem_append,List.mem_map] at member
    rcases member with h|⟨q,h,rfl⟩|⟨q,h,rfl⟩
    · obtain ⟨q,hit⟩ := List.exists_mem_of_ne_nil (paths n) (show paths n ≠ [] from by
        intro no
        have := count n
        rw [no] at this
        exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))) this.symm)
      exact ⟨"a",q,by simp [h,paths,hit]⟩
    · obtain ⟨a,r,mem⟩ := ih h
      exact ⟨a,r,by simp [paths,mem]⟩
    · obtain ⟨a,r,mem⟩ := ih h
      exact ⟨a,r,by simp [paths,mem]⟩

def directory : Data → Path
  | .array [p,_] => (RevisionWire.path p).getD []
  | _ => []

def listsEvery (s : Store) (t : Node) (dirs : List Data) :=
  ∀ p a rest e, Resolves s t (p ++ (a :: rest)) e → p ∈ dirs.map directory

theorem minDirectories (valid : Binary s k t) (all : listsEvery s t dirs) :
    2^(k+1) ≤ dirs.length + 1 := by
  have le : (directories k).length ≤ (dirs.map directory).length := by
    apply enough (dirNames k)
    intro p member
    obtain ⟨a,r,hit⟩ := childOf member
    obtain ⟨e,found⟩ := allPaths valid hit
    exact all p a r e found
  rw [List.length_map] at le
  rw [← dirCount]
  exact Nat.succ_le_succ le

theorem listingsOverflow (yes : levels s k t = true) (tooWide : 16 ≤ k)
    (legal : CheckWire.manifest (.array [.nat 1,.flag true,entries,.array dirs]) = true) :
    ¬ listsEvery s t dirs := by
  intro all
  have large := minDirectories (sound yes) all
  have limit := (CheckWire.directories legal).2.1
  have bigger : 2^17 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

def counts (s : Store) (id : ByteArray) (k : Nat) : Option (Nat × Nat) := do
  guard (k ≤ 32)
  let t ← load s true id
  guard (levels s k t)
  return (2^k,2^(k+1)-1)

theorem measured (ok : counts s key k = some (files,dirs)) :
    ∃ t, load s true key = some t ∧ Binary s k t ∧
      files = (paths k).length ∧ dirs = (directories k).length := by
  simp [counts,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,t,h,valid,rfl,rfl⟩ := ok
  refine ⟨t,h,sound valid,(count k).symm,?_⟩
  rw [← dirCount]; omega

#print axioms count
#print axioms separated
#print axioms lengths
#print axioms allPaths
#print axioms sound
#print axioms enough
#print axioms minEntries
#print axioms unrepresentable
#print axioms dirCount
#print axioms dirNames
#print axioms childOf
#print axioms minDirectories
#print axioms listingsOverflow
#print axioms measured
end Wvn.ScopeCapacity
