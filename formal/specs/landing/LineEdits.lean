import CanonicalHunks

/- PS-MUT-LAND-01. Turn the shifted absolute spans into a lossless
   partition. Only scripts reconstructing both input files can be used
   as witnesses to a clean merge. -/
namespace Wvn.LineEdits
open MatchingBlock (Lines File)
open CanonicalHunks (Span hunks)

inductive Chunk
  | keep (shared : Lines)
  | edit (old new : Lines)

def before : Chunk → Lines
  | .keep x | .edit x _ => x

def after : Chunk → Lines
  | .keep x | .edit _ x => x

def pieces (a b : File) : Nat → List Span → List Chunk
  | i,[] => [.keep (a.extract i).toList]
  | i,e::es =>
    .keep (a.extract i e.l).toList ::
    .edit (a.extract e.l e.r).toList (b.extract e.x e.y).toList ::
    pieces a b e.r es

def partition (base side : Lines) : Option (List Chunk) := do
  let spans ← hunks base.toArray side.toArray
  let cs := pieces base.toArray side.toArray 0 spans
  guard (cs.flatMap before = base ∧ cs.flatMap after = side)
  return cs

structure Edit where
  start : Nat
  stop : Nat
  output : Lines
  deriving DecidableEq

def locate : List Chunk → Nat → List Edit
  | [],_ => []
  | .keep common::cs, i => locate cs (i + common.length)
  | .edit old new::cs, i => ⟨i,i+old.length,new⟩ :: locate cs (i+old.length)

def edits (base side : Lines) :=
  (partition base side).map fun cs => locate cs 0

def replay : Lines → Nat → List Edit → Lines
  | base,_,[] => base
  | base,i,e::es =>
    base.take (e.start-i) ++ e.output ++ replay (base.drop (e.stop-i)) e.stop es

def Ordered : Nat → Nat → List Edit → Prop
  | i,n,[] => i ≤ n
  | i,n,e::es => i ≤ e.start ∧ e.start ≤ e.stop ∧ Ordered e.stop n es

theorem covers (h : partition xs ys = some cs) :
    cs.flatMap before = xs ∧ cs.flatMap after = ys ∧
    ∃ es, hunks xs.toArray ys.toArray = some es ∧
      cs = pieces xs.toArray ys.toArray 0 es := by
  simp [partition,guard,Option.bind_eq_some_iff] at h
  obtain ⟨es,ok,⟨l,r⟩,rfl⟩ := h
  exact ⟨l,r,es,ok,rfl⟩

theorem later {e : Edit} (mem : e ∈ locate cs i) : i ≤ e.start := by
  induction cs generalizing i with
  | nil => simp [locate] at mem
  | cons c cs ih =>
    cases c with
    | keep x =>
      rw [locate] at mem
      have h := ih mem
      omega
    | edit x y =>
      simp only [locate,List.mem_cons] at mem
      rcases mem with rfl | rest
      · exact Nat.le_refl i
      · exact Nat.le_trans (Nat.le_add_right _ _) (ih rest)

theorem ordered (cs : List Chunk) (i : Nat) :
    Ordered i (i + (cs.flatMap before).length) (locate cs i) := by
  induction cs generalizing i with
  | nil => simp [locate,Ordered]
  | cons c cs ih =>
    cases c with
    | keep x =>
      simpa [before,locate,← Nat.add_assoc] using
        (show Ordered i ((i+x.length)+(cs.flatMap before).length) (locate cs (i+x.length)) from by
          have ok := ih (i+x.length)
          cases h : locate cs (i+x.length) with
          | nil => rw [Ordered]; omega
          | cons e es =>
            rw [h,Ordered] at ok
            exact ⟨by omega,ok.2⟩)
    | edit x y =>
      simp only [List.flatMap_cons,before,List.length_append,← Nat.add_assoc,locate,Ordered]
      exact ⟨Nat.le_refl _,Nat.le_add_right _ _,ih _⟩

theorem copy (p xs : Lines) (i : Nat) (cs : List Chunk) :
    replay (p ++ xs) i (locate cs (i+p.length)) =
      p ++ replay xs (i+p.length) (locate cs (i+p.length)) := by
  cases h : locate cs (i+p.length) with
  | nil => simp [replay]
  | cons e es =>
    have h₁ : i+p.length ≤ e.start := later (cs := cs) (by rw [h]; simp)
    have h₂ := ordered cs (i+p.length)
    rw [h,Ordered] at h₂
    have a : e.start - i = p.length + (e.start - (i+p.length)) := by omega
    have b : e.stop - i = p.length + (e.stop - (i+p.length)) := by omega
    simp [replay,a,b,List.take_add,← List.drop_drop (i := e.stop - (i+p.length)),List.append_assoc]

theorem reconstruct (cs : List Chunk) (i : Nat) :
    replay (cs.flatMap before) i (locate cs i) = cs.flatMap after := by
  induction cs generalizing i with
  | nil => simp [locate,replay]
  | cons c cs ih =>
    cases c with
    | keep x =>
      simp only [List.flatMap_cons,before,after,locate,copy,ih]
    | edit x y =>
      simp [before,after,locate,replay,ih]

theorem faithful (h : edits base side = some es) :
    Ordered 0 base.length es ∧ replay base 0 es = side := by
  simp [edits,Option.map_eq_some_iff] at h
  obtain ⟨cs,ok,rfl⟩ := h
  obtain ⟨l,r,_⟩ := covers ok
  have o := ordered cs 0
  rw [l,Nat.zero_add] at o
  have yes := reconstruct cs 0
  rw [l,r] at yes
  exact ⟨o,yes⟩

#print axioms covers
#print axioms later
#print axioms ordered
#print axioms copy
#print axioms reconstruct
#print axioms faithful

end Wvn.LineEdits
