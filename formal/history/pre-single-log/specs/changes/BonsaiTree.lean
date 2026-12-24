import BonsaiWire
/- sharded WIRE-TREE-01..03. Reference reconstruction from canonical leaf paths.
   Hash input is the full domain-separated Tree. The primitive returns none
   on an unknown preimage in the finite oracle. Independent child Trees are
   validated at every descent, including the empty-root exception. -/
namespace Wvn.BonsaiTree
open WireCbor BonsaiWire

abbrev Digest := ByteArray → Option ByteArray

structure Node where
  id : ByteArray
  raw : ByteArray
  entries : List Data
  conflict : Bool
  submodule : Bool

def body (c m : Bool) (entries : List Data) : Data :=
  .array [.nat 1,.flag c,.flag m,.array entries]

def dir (x : Node) : Data :=
  .array [.nat 2,.array [.bytes x.id,.flag x.conflict,.flag x.submodule]]

def finish (digest : Digest) (root : Bool) (rows : List Data) : Option Node := do
  let c := rows.any (TreeWire.hasConflict ∘ TreeWire.value)
  let m := rows.any (TreeWire.hasSubmodule ∘ TreeWire.value)
  let d := body c m rows
  guard (TreeWire.valid root d = true)
  let raw ← encodeAt 16 d
  guard (raw.size ≤ 52428800)
  let id ← digest (preimage .tree raw)
  guard (id.size = 32)
  return ⟨id,raw,rows,c,m⟩

def Verified (digest : Digest) (root : Bool) (n : Node) :=
  TreeWire.valid root (body n.conflict n.submodule n.entries) = true ∧
  encodeAt 16 (body n.conflict n.submodule n.entries) = some n.raw ∧
  n.raw.size ≤ 52428800 ∧ digest (preimage .tree n.raw) = some n.id ∧ n.id.size = 32

theorem encoded (ok : finish digest root rows = some n) :
    Verified digest root n ∧ n.entries = rows := by
  simp [finish,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨valid,raw,encoded,size,id,hit,width,rfl⟩ := ok
  exact ⟨⟨valid,encoded,size,hit,width⟩,rfl⟩

def unique : List String → List String
  | [] => []
  | x::xs => if x ∈ xs then unique xs else x :: unique xs

theorem allNames (s : String) (xs : List String) : s ∈ unique xs ↔ s ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    rw [unique]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun z => z.elim (fun a => a.symm ▸ h) id⟩
    · simp [ih]

def names (xs : List Row) :=
  (unique (xs.filterMap fun row => row.1.head?)).mergeSort
    (fun a b => decide (a.toUTF8.toList ≤ b.toUTF8.toList))

def takeName (s : String) : Row → Option Row
  | (x::p,v) => if s = x then some (p,v) else none
  | _ => none

def below (xs : List Row) (s : String) := xs.filterMap (takeName s)

theorem atName (hit : (s::p,v) ∈ xs) : s ∈ names xs := by
  rw [names,List.mem_mergeSort,allNames,List.mem_filterMap]
  exact ⟨_,hit,rfl⟩

theorem path : (p,v) ∈ below xs s ↔ (s::p,v) ∈ xs := by
  rw [below,List.mem_filterMap]
  constructor
  · rintro ⟨⟨_|⟨x,ys⟩,e⟩,hit,h⟩
    · contradiction
    · simp [takeName] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact hit
  · exact fun hit => ⟨_,hit,by simp [takeName]⟩

def entry (recurse : List Row → Option Node) (xs : List Row) (s : String) : Option Data := do
  let inside := below xs s
  let value ← match inside with
    | [([],v)] => if leaf v then some v else none
    | rest => (recurse rest).map dir
  return .array [.text s,value]

def build (digest : Digest) : Nat → Bool → List Row → Option Node
  | 0,_,_ => none
  | k+1,root,xs => do
    guard (xs.all fun r => !r.1.isEmpty)
    let rows ← (names xs).mapM (entry (build digest k false) xs)
    finish digest root rows

def tree (digest : Digest) (xs : List Row) := build digest 2049 true xs

theorem mapExact {f : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) : y ∈ ys ↔ ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at ok; simp [ok]
  | cons a xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨b,h,bs,tail,rfl⟩ := ok
    rw [List.mem_cons,ih tail]
    constructor
    · rintro (rfl | ⟨x,hit,eq⟩)
      · exact ⟨_,.head _,h⟩
      · exact ⟨_,.tail _ hit,eq⟩
    · rintro ⟨x,hit,eq⟩
      rcases List.mem_cons.mp hit with rfl | rest
      · exact .inl (Option.some.inj (eq.symm.trans h))
      · exact .inr ⟨x,rest,eq⟩

theorem complete {f : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) (hit : x ∈ xs) : ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨b,h,bs,tail,rfl⟩ := ok
    rcases List.mem_cons.mp hit with rfl | rest
    · exact ⟨_,.head _,h⟩
    · obtain ⟨y,inTail,eq⟩ := ih tail rest
      exact ⟨_,.tail _ inTail,eq⟩

theorem opened (ok : build digest (k+1) root xs = some n) :
    Verified digest root n ∧ (∀ r ∈ xs, r.1 ≠ []) ∧
    (names xs).mapM (entry (build digest k false) xs) = some n.entries := by
  rw [build] at ok
  simp [guard,Option.bind_eq_some_iff] at ok
  obtain ⟨nonempty,rows,map,sealed⟩ := ok
  obtain ⟨valid,e⟩ := encoded sealed
  refine ⟨valid,?_,e.symm ▸ map⟩
  rintro ⟨p,v⟩ hit rfl
  exact nonempty v hit

theorem choices (ok : entry recurse xs s = some y) :
    (∃ v, below xs s = [([],v)] ∧ leaf v = true ∧ y = .array [.text s,v]) ∨
    (∃ b, recurse (below xs s) = some b ∧ y = .array [.text s,dir b]) := by
  have unpack : ∀ input : Option Node,
      ((input.map dir).bind fun v => some (Data.array [.text s,v])) = some y →
      ∃ b, input = some b ∧ y = .array [.text s,dir b] := by
    intro input eq
    cases input with
    | none => contradiction
    | some b => exact ⟨b,rfl,(Option.some.inj eq).symm⟩
  unfold entry at ok
  cases h : below xs s with
  | nil => right; apply unpack; simpa [h] using ok
  | cons q qs =>
    obtain ⟨p,v⟩ := q
    cases p <;> cases qs
    · left
      by_cases good : leaf v = true
      · simpa [h,good] using ok.symm
      · simp [h,good] at ok
    all_goals right; apply unpack; simpa [h] using ok

inductive Resolves (digest : Digest) : Node → Path → Data → Prop where
  | here {n : Node} (hit : Data.array [.text s,v] ∈ n.entries) (isLeaf : leaf v = true) :
      Resolves digest n [s] v
  | inner {n child : Node} (hit : Data.array [.text s,dir child] ∈ n.entries)
      (auth : Verified digest false child) (link : Resolves digest child tail v) :
      Resolves digest n (s::tail) v

theorem covers (ok : build digest k root xs = some n) (hit : (p,v) ∈ xs) :
    Resolves digest n p v := by
  induction k generalizing n root xs p with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨_,nonempty,rows⟩ := opened ok
    cases p with
    | nil => exact False.elim (nonempty _ hit rfl)
    | cons s tail =>
      obtain ⟨y,inside,rendered⟩ := complete rows (atName hit)
      have found := path.mpr hit
      rcases choices rendered with ⟨v',single,good,rfl⟩ | ⟨b,child,rfl⟩
      · simp [single] at found
        cases found.1
        cases found.2
        exact .here inside good
      · have rest := ih child found
        cases k with
        | zero => contradiction
        | succ k => exact .inner inside (opened child).1 rest

theorem allEncoded (ok : build digest (k+1) root xs = some n) (hit : y ∈ n.entries) :
    ∃ s ∈ names xs, (∃ v, ([s],v) ∈ xs ∧ leaf v = true ∧ y = .array [.text s,v]) ∨
      (∃ b, build digest k false (below xs s) = some b ∧ Verified digest false b ∧
        y = .array [.text s,dir b]) := by
  obtain ⟨s,fromXS,entryOK⟩ := (mapExact (opened ok).2.2).mp hit
  refine ⟨s,fromXS,?_⟩
  rcases choices entryOK with ⟨v,single,good,id⟩ | ⟨b,child,id⟩
  · exact .inl ⟨v,path.mp (by rw [single]; exact .head _),good,id⟩
  · cases k with
    | zero => contradiction
    | succ k => exact .inr ⟨b,child,(opened child).1,id⟩

theorem retained (published : publish s before delta = some rows)
    (derived : tree digest rows = some n) (baseOK : decode false before = some base)
    (old : (p,v) ∈ base) (hidden : s.read p = false) :
    Verified digest true n ∧ Resolves digest n p v := by
  obtain ⟨_,_,decodedBase,_,_,_,_,unchanged⟩ := commit published
  cases Option.some.inj (decodedBase.symm.trans baseOK)
  exact ⟨(opened derived).1,covers derived ((unchanged p v hidden).mpr old)⟩

#print axioms encoded
#print axioms allNames
#print axioms atName
#print axioms path
#print axioms mapExact
#print axioms complete
#print axioms opened
#print axioms choices
#print axioms covers
#print axioms allEncoded
#print axioms retained
end Wvn.BonsaiTree
