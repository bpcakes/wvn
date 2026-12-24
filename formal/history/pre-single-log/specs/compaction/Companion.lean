import PackCatalog
/- §3.1 offline maintenance. The uncovered set is a set of members, not a kind-
   homogeneous, size-bounded Pack. We consider compressed byte lengths
   after encoding. A partition need not optimize the number of Packs. -/
namespace Wvn.Companion
open PhysicalKey
structure Frame where
  id : Member
  kind : Kind
  size : Nat

def payload (xs : List Frame) := (xs.map Frame.size).sum

def fits (repo : Nat) (xs : List Frame) :=
  payload xs ≤ Windows.limit ∧ ∃ kind, ∀ x, x ∈ xs → x.kind = kind ∧
    x.id.repo = repo ∧ 0 < x.size

theorem mixed {a b : Frame} {xs : List Frame} {repo : Nat} (x : a ∈ xs)
    (y : b ∈ xs) (diff : a.kind ≠ b.kind) : ¬ fits repo xs := by
  rintro ⟨_,_,all⟩
  exact diff ((all a x).1.trans (all b y).1.symm)

theorem oneImpossible :
    let a : Frame := ⟨⟨1,2⟩,.tree,8⟩
    let b : Frame := ⟨⟨1,3⟩,.data,9⟩
    fits 1 [a] ∧ fits 1 [b] ∧ ¬fits 1 [a,b] := by
  dsimp only
  refine ⟨⟨by decide,.tree,?_⟩,⟨by decide,.data,?_⟩,?_⟩
  · simp
  · simp
  · exact mixed (.head _) (.tail _ (.head _)) (by decide)

theorem payloadSum (a b : List Frame) : payload (a ++ b) = payload a + payload b := by
  induction a with
  | nil => simp [payload]
  | cons x a ih =>
    unfold payload at ih ⊢
    rw [List.cons_append,List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem twoMax {a b : List Frame} {r : Nat} (x : fits r a) (y : fits r b) :
    payload (a ++ b) ≤ 2 * Windows.limit := by
  have bound := Nat.add_le_add x.1 y.1
  rw [payloadSum,Nat.two_mul]
  exact bound

-- Distinct chunk IDs. The example uses 65 individually valid sizes,
-- each four MiB after compression. It is an arithmetic bound only.
def large := (List.range 65).map fun i => Frame.mk ⟨1,i⟩ .data (4*1024*1024)

theorem twoInsufficient :
    large.length = 65 ∧ payload large = 272629760 ∧
    ∀ a b, fits 1 a → fits 1 b → payload (a ++ b) < payload large := by
  refine ⟨by decide,by decide,?_⟩
  intro a b x y
  exact Nat.lt_of_le_of_lt (twoMax x y) (by decide : 2*Windows.limit < payload large)

-- A multi-Pack round always has an admissible shape when every frame
-- fits, assuming fresh incarnations, storage and verification capacity.
theorem partition {repo : Nat} {delta : List Frame}
    (admissible : ∀ x, x ∈ delta → x.id.repo = repo ∧ 0 < x.size ∧ x.size ≤ Windows.limit) :
    ∃ groups : List (List Frame), groups.flatten = delta ∧
      ∀ g, g ∈ groups → fits repo g := by
  have flat : ∀ xs : List Frame, (xs.map (fun x => [x])).flatten = xs := by
    intro xs
    induction xs <;> simp [*]
  refine ⟨delta.map (fun x => [x]),flat _,?_⟩
  intro g h
  obtain ⟨x,hit,rfl⟩ := List.mem_map.mp h
  obtain ⟨same,pos,small⟩ := admissible x hit
  exact ⟨by simpa [payload] using small,x.kind,by simp [same,pos]⟩

-- Connect the partition to the Missing predicate. Every staged group
-- is verified and receives a fresh key, outside the target set.
theorem covers {delta : List Frame} {groups : List (List Frame)}
    {loc : Key → Member → Prop} {v : Index.View Member Key} {prior : Key → Prop} {staged : Key → Prop}
    (enumerated : ∀ m, Index.Missing loc v prior m → ∃ f, f ∈ delta ∧ f.id = m)
    (all : groups.flatten = delta)
    (verified : ∀ g, g ∈ groups → ∃ key, staged key ∧ ¬v.target key ∧
      ∀ f, f ∈ g → loc key f.id) :
    ∀ m, Index.Missing loc v prior m →
      Index.Has loc (fun k => staged k ∧ ¬v.target k) m := by
  intro m missing
  obtain ⟨f,member,rfl⟩ := enumerated m missing
  rw [← all] at member
  obtain ⟨g,hit,inside⟩ := List.mem_flatten.mp member
  obtain ⟨k,ready,outside,lists⟩ := verified g hit
  exact ⟨k,⟨ready,outside⟩,lists f inside⟩

#print axioms mixed
#print axioms oneImpossible
#print axioms payloadSum
#print axioms twoMax
#print axioms twoInsufficient
#print axioms partition
#print axioms covers
end Wvn.Companion
