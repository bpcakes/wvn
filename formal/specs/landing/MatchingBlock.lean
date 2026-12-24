import TextLines

/- PS-MUT-LAND-01. A diagonal carries its own reversed sequence of matches,
   sharing earlier tails. This is equivalent to following the selected
   predecessor pointers back from the first finished diagonal. -/
namespace Wvn.MatchingBlock
open TextLines (Raw)
abbrev Lines := List Raw
abbrev File := Array Raw
abbrev Pair := Nat × Nat

structure Cursor where
  x : Nat
  y : Nat
  pairs : List Pair
  deriving DecidableEq

def zero : Cursor := ⟨0,0,[]⟩
def right (c : Cursor) : Cursor := { c with x := c.x + 1 }
def down (c : Cursor) : Cursor := { c with y := c.y + 1 }
def keep (c : Cursor) : Cursor := ⟨c.x+1,c.y+1,(c.x,c.y)::c.pairs⟩

def same (a b : File) (c : Cursor) : Bool :=
  c.x < a.size && c.y < b.size && a[c.x]? == b[c.y]?

def snake (a b : File) : Nat → Cursor → Cursor
  | 0,c => c
  | k+1,c => if same a b c then snake a b k (keep c) else c

def extend (a b : File) (c : Cursor) :=
  snake a b (a.size-c.x) c

/-- Predecessor diagonals k-1 and k+1. A tied x takes k-1. -/
def choose (l r : Cursor) := if l.x < r.x then down r else right l

def interior (a b : File) : Cursor → List Cursor → List Cursor
  | l,[] => [extend a b (right l)]
  | l,r::rs => extend a b (choose l r) :: interior a b r rs

def wave (a b : File) : List Cursor → List Cursor
  | [] => [extend a b zero]
  | c::cs => extend a b (down c) :: interior a b c cs

def done (a b : File) (c : Cursor) : Bool := c.x ≥ a.size && c.y ≥ b.size

def search (a b : File) : Nat → List Cursor → List Pair
  | 0,_ => []
  | k+1,prev =>
    let level := wave a b prev
    match level.find? (done a b) with
    | some c => c.pairs.reverse
    | none => search a b k level

def myers (a b : File) : List Pair :=
  if a.isEmpty || b.isEmpty then [] else search a b (a.size+b.size+1) []

inductive Path (a b : File) : Nat → Cursor → Prop where
  | start : Path a b 0 zero
  | deletion : Path a b d c → Path a b (d+1) (right c)
  | insertion : Path a b d c → Path a b (d+1) (down c)
  | matched : Path a b d c → same a b c = true → Path a b d (keep c)

theorem tie (h : l.x = r.x) : choose l r = right l := by simp [choose,h]

theorem distance (p : Path a b d c) :
    c.x + c.y = d + 2*c.pairs.length := by
  induction p <;> simp [right,down,zero,keep] <;> omega

theorem onLine (p : Path a b d c) (h : (i,j) ∈ c.pairs) :
    i < a.size ∧ j < b.size ∧ a[i]? = b[j]? := by
  induction p with
  | start => simp [zero] at h
  | deletion _ ih | insertion _ ih => exact ih h
  | matched _ yes ih =>
    rcases List.mem_cons.mp h with eq | old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simpa [same,and_assoc] using yes
    · exact ih old

theorem extendsPath (p : Path a b d c) : Path a b d (snake a b n c) := by
  induction n generalizing c with
  | zero => exact p
  | succ n ih =>
    rw [snake]; split
    · exact ih (p.matched ‹_›)
    · exact p

theorem inside (p : Path a b d l) (ps : ∀ c ∈ cs, Path a b d c) :
    (interior a b l cs).length = cs.length+1 ∧
    ∀ c ∈ interior a b l cs, Path a b (d+1) c := by
  induction cs generalizing l with
  | nil =>
    simp only [interior,List.length_cons,List.length_nil,List.mem_singleton,forall_eq]
    exact ⟨trivial,extendsPath p.deletion⟩
  | cons r rs ih =>
    have pr := ps r (by simp)
    obtain ⟨len,paths⟩ := ih pr (fun c h => ps c (by simp [h]))
    refine ⟨by simp [interior,len],fun c mem => ?_⟩
    rw [interior,List.mem_cons] at mem
    rcases mem with rfl | rest
    · apply extendsPath
      unfold choose
      split
      · exact pr.insertion
      · exact p.deletion
    · exact paths _ rest

def Prior (a b : File) (prev : List Cursor) :=
  ∀ c ∈ prev, Path a b (prev.length-1) c

theorem next (a b : File) (h : Prior a b prev) :
    (wave a b prev).length = prev.length+1 ∧
    ∀ c ∈ wave a b prev, Path a b prev.length c := by
  cases prev with
  | nil =>
    refine ⟨rfl,fun c hc => ?_⟩
    rw [wave,List.mem_singleton] at hc
    exact hc.symm ▸ extendsPath Path.start
  | cons c cs =>
    have first : Path a b cs.length c := h c (by simp)
    obtain ⟨len,paths⟩ := inside first (cs := cs) (fun d hd => h d (by simp [hd]))
    refine ⟨by simp [wave,len],fun x hx => ?_⟩
    rw [wave,List.mem_cons] at hx
    rcases hx with rfl | rest
    · exact extendsPath first.insertion
    · exact paths _ rest

theorem valid (hp : Prior a b prev) (mem : (i,j) ∈ search a b k prev) :
    i < a.size ∧ j < b.size ∧ a[i]? = b[j]? := by
  induction k generalizing prev with
  | zero => simp [search] at mem
  | succ k ih =>
    obtain ⟨len,paths⟩ := next a b hp
    simp only [search] at mem
    split at mem
    · rename_i c found
      exact onLine (paths c (List.mem_of_find?_eq_some found)) (List.mem_reverse.mp mem)
    · exact ih (by unfold Prior; rw [len,Nat.add_sub_cancel]; exact paths) mem

theorem sound (mem : (i,j) ∈ myers a b) :
    i < a.size ∧ j < b.size ∧ a[i]? = b[j]? := by
  unfold myers at mem
  split at mem
  · contradiction
  · exact valid (by simp [Prior]) mem

#print axioms tie
#print axioms distance
#print axioms onLine
#print axioms extendsPath
#print axioms inside
#print axioms next
#print axioms valid
#print axioms sound

end Wvn.MatchingBlock
