import Closure
/- §§3.1–3.2 and 9.1. A selected physical representation per member.
   The caller verifies the exact row, frame, codec and decoded child
   identifiers. This pass computes the required set without consulting
   the proposed pins, then checks each selected physical location. -/
namespace Wvn.DependencyWalk

structure Row where
  repo : Nat
  pack : Nat
  kind : Nat
  plain : Nat
  raw : Bool
  verified : Bool
  chunks : List Nat
  dictionary : Option Nat

abbrev Index := List (Nat × Row)

def children (index : Index) (id : Nat) :=
  match index.lookup id with
  | none => []
  | some r => r.chunks ++ r.dictionary.toList

def walk (index : Index) (root : Nat) :=
  let one := children index root
  root :: (one ++ one.flatMap (children index))

def edge (index : Index) (m child : Nat) := child ∈ children index m

theorem reach {id : Nat} (hit : id ∈ walk index root) : Graph.Reach (edge index) root id := by
  simp only [walk,List.mem_cons,List.mem_append,List.mem_flatMap] at hit
  rcases hit with rfl | child | ⟨mid,one,two⟩
  · exact .root
  · exact .edge .root child
  · exact .edge (.edge .root one) two

def shape (repo : Nat) (r : Row) :=
  decide (r.repo = repo ∧ r.verified = true ∧
   ((r.kind = 2 ∧ r.chunks ≠ [] ∧ r.chunks.length ≤ 16384 ∧ r.plain ≤ 1048576) ∨
    ((r.kind = 1 ∨ r.kind = 3 ∨ r.kind = 6) ∧ r.chunks = [] ∧
       r.plain ≤ (if r.kind = 3 then 262144 else 52428800)) ∨
    (r.kind = 4 ∧ r.chunks = [] ∧ 0 < r.plain ∧ r.plain ≤ 4194304) ∨
    (r.kind = 5 ∧ r.chunks = [] ∧ r.dictionary = none ∧ r.raw = true ∧ r.plain ≤ 65536)))

def kind (index : Index) (id k : Nat) :=
  (index.lookup id).any (fun r => decide (r.kind = k))

def member (index : Index) (repo : Nat) (pins : List Nat) (m : Nat) :=
  (index.lookup m).any fun r =>
    shape repo r && decide (r.pack ∈ pins ∧ (r.raw = false ∨ r.dictionary = none)) &&
      (r.chunks.all fun id => kind index id 4) &&
      (r.dictionary.toList.all fun id => kind index id 5)

def check (index : Index) (repo root : Nat) (pins : List Nat) :=
  (kind index root 1 || kind index root 2 || kind index root 3 || kind index root 6) && (walk index root).all (member index repo pins)

variable {index : Index} {root repo m n : Nat} {pins : List Nat}

theorem located (yes : check index repo root pins = true) (hit : m ∈ walk index root) :
    ∃ r, index.lookup m = some r ∧ shape repo r = true ∧ (r.pack ∈ pins ∧ (r.raw = false ∨ r.dictionary = none)) ∧
      (∀ id ∈ r.chunks, kind index id 4 = true) ∧
      ∀ id ∈ r.dictionary.toList, kind index id 5 = true := by
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 m hit
  simpa [member,Option.any_eq_true,List.all_eq_true,and_assoc] using good

theorem raw (yes : check index repo root pins = true) (hit : m ∈ walk index root)
    (row : index.lookup m = some r) (clear : r.raw = true) :
    r.dictionary = none := by
  obtain ⟨s,h,_,l,_⟩ := located yes hit
  rw [row] at h
  cases h
  exact l.2.resolve_left (by simp [clear])

theorem rootKind (yes : check index repo root pins = true) :
    ∃ r, index.lookup root = some r ∧ (((r.kind = 1 ∨ r.kind = 2) ∨ r.kind = 3) ∨ r.kind = 6) := by
  have rule := (Bool.and_eq_true_iff.mp yes).1
  cases h : index.lookup root <;> simp [kind,h] at rule ⊢
  exact rule

theorem nextKind (yes : check index repo root pins = true)
    (hit : m ∈ walk index root) (child : edge index m n) :
    ∃ r s, index.lookup m = some r ∧ index.lookup n = some s ∧
      ((r.kind = 2 ∧ s.kind = 4) ∨ s.kind = 5) := by
  obtain ⟨r,row,typed,_,cs,dict⟩ := located yes hit
  simp [edge,children,row] at child
  rcases child with chunk | dictionary
  · have valid := cs n chunk
    simp [kind,Option.any_eq_true] at valid
    obtain ⟨s,other,kind4⟩ := valid
    have kind2 : r.kind = 2 := by
      simp only [shape,decide_eq_true_eq] at typed
      rcases typed.2.2 with h | h | h | h
      · exact h.1
      all_goals simp [h.2.1] at chunk
    exact ⟨r,s,row,other,.inl ⟨kind2,kind4⟩⟩
  · have valid := dict n (by simp [dictionary])
    simp [kind,Option.any_eq_true] at valid
    obtain ⟨s,other,kind5⟩ := valid
    exact ⟨r,s,row,other,.inr (kind5)⟩

theorem dictionaryLeaf (yes : check index repo root pins = true)
    (hit : m ∈ walk index root) (row : index.lookup m = some r) (dict : r.kind = 5) :
    r.repo = repo ∧ r.raw = true ∧ r.plain ≤ 65536 ∧ children index m = [] := by
  obtain ⟨a,ok,typed,_⟩ := located yes hit
  have eq := Option.some.inj (ok.symm.trans row)
  subst a
  simp [shape,dict] at typed
  simp [children,row,typed]

theorem twoHops (yes : check index repo root pins = true)
    (one : edge index root m) (two : edge index m n) : children index n = [] := by
  obtain ⟨_,r,_,row,step⟩ := nextKind yes (by simp [walk]) one
  obtain ⟨_,s,parent,child,rule⟩ := nextKind yes (by simp [walk,show m ∈ children index root from one]) two
  have k : s.kind = 5 := by
    have eq := Option.some.inj (parent.symm.trans row)
    grind
  have hit : n ∈ walk index root := by
    simp only [walk,List.mem_cons,List.mem_append,List.mem_flatMap]
    exact .inr (.inr ⟨m,one,two⟩)
  exact (dictionaryLeaf yes hit child k).2.2.2

theorem closed (yes : check index repo root pins = true) :
    m ∈ walk index root ↔ Graph.Reach (edge index) root m := by
  refine ⟨reach,fun path => ?_⟩
  induction path with
  | root => simp [walk]
  | @edge a b _ link prior =>
    simp only [walk,List.mem_cons,List.mem_append,List.mem_flatMap] at prior ⊢
    rcases prior with rfl | one | ⟨mid,one,two⟩
    · exact .inr (.inl link)
    · exact .inr (.inr ⟨a,one,link⟩)
    · simp [edge,twoHops yes one two] at link

theorem pinned (yes : check index repo root pins = true)
    (path : Graph.Reach (edge index) root m) :
    ∃ r, index.lookup m = some r ∧ r.repo = repo ∧ r.verified = true ∧ r.pack ∈ pins := by
  obtain ⟨r,row,typed,mem,_⟩ := located yes ((closed yes).mpr path)
  simp only [shape,decide_eq_true_eq] at typed
  exact ⟨r,row,typed.1,typed.2.1,mem.1⟩

#print axioms reach
#print axioms located
#print axioms raw
#print axioms rootKind
#print axioms nextKind
#print axioms dictionaryLeaf
#print axioms twoHops
#print axioms closed
#print axioms pinned
end Wvn.DependencyWalk
