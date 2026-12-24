import PatienceAlignment

/- PS-MUT-LAND-01. Absolute half-open base and side intervals. Shifting
   a repeated line must re-test the right neighbour before shifting again. -/
namespace Wvn.CanonicalHunks
open MatchingBlock (File Pair)

structure Span where
  l : Nat
  r : Nat
  x : Nat
  y : Nat
  deriving DecidableEq

def gap (e : Span) : List Span :=
  if e.l < e.r ∨ e.x < e.y then [e] else []

def raw (n m : Nat) : Nat → Nat → List Pair → List Span
  | i,j,[] => gap ⟨i,n,j,m⟩
  | i,j,(p,q)::ps => gap ⟨i,p,j,q⟩ ++ raw n m (p+1) (q+1) ps

def touches (e f : Span) : Prop := e.r = f.l ∧ e.y = f.x
instance (e f : Span) : Decidable (touches e f) := by unfold touches; infer_instance

def slide (a b : File) (e : Span) : Prop :=
  e.r < a.size ∧ e.y < b.size ∧ (e.l < e.r ∨ e.x < e.y) ∧
  (e.l = e.r ∨ (e.l < e.r ∧ a[e.l]? = a[e.r]?)) ∧
  (e.x = e.y ∨ (e.x < e.y ∧ b[e.x]? = b[e.y]?))

instance (a b : File) (e : Span) : Decidable (slide a b e) := by
  unfold slide; infer_instance

def shift (e : Span) : Span := ⟨e.l+1,e.r+1,e.x+1,e.y+1⟩
def joint (e f : Span) : Span := ⟨e.l,f.r,e.x,f.y⟩

def normalize (a b : File) (es : List Span) : List Span :=
  match es with
  | [] => []
  | e :: tail =>
    match tail with
    | f :: rest =>
      if touches e f then normalize a b (joint e f :: rest)
      else if slide a b e then normalize a b (shift e :: f :: rest)
      else e :: normalize a b (f :: rest)
    | [] =>
      if slide a b e then normalize a b [shift e] else [e]
termination_by (es.length, a.size - ((es.head?.map Span.r).getD a.size))
decreasing_by all_goals simp_all [shift,slide] <;> omega

def hunks (a b : File) : Option (List Span) := do
  let ps ← PatienceAlignment.matching a b
  return normalize a b (raw a.size b.size 0 0 ps)

theorem sizes (e : Span) :
    (shift e).r - (shift e).l = e.r-e.l ∧
    (shift e).y - (shift e).x = e.y-e.x := by simp [shift]

theorem insert (ok : slide a b e) (h : e.l = e.r) :
    e.x < e.y ∧ e.y < b.size ∧ b[e.x]? = b[e.y]? := by
  rcases ok with ⟨_,bound,alt,_,rfl'|⟨lt,eq⟩⟩
  · omega
  · exact ⟨lt,bound,eq⟩

theorem delete (ok : slide a b e) (h : e.x = e.y) :
    e.l < e.r ∧ e.r < a.size ∧ a[e.l]? = a[e.r]? := by
  rcases ok with ⟨bound,_,alt,eq|⟨lt,eq⟩,_⟩
  · omega
  · exact ⟨lt,bound,eq⟩

theorem both (ok : slide a b e) (l : e.l < e.r) (r : e.x < e.y) :
    a[e.l]? = a[e.r]? ∧ b[e.x]? = b[e.y]? := by
  exact ⟨(ok.2.2.2.1.resolve_left (Nat.ne_of_lt l)).2,(ok.2.2.2.2.resolve_left (Nat.ne_of_lt r)).2⟩

theorem coalesce (a b : File) (h : touches e f) :
    normalize a b (e::f::rest) = normalize a b (joint e f::rest) := by
  rw [normalize, if_pos h]

theorem ready (h : hunks a b = some es) :
    ∃ ps, PatienceAlignment.matching a b = some ps ∧
    es = normalize a b (raw a.size b.size 0 0 ps) := by
  simp [hunks,Option.bind_eq_some_iff] at h
  obtain ⟨ps,ok,rfl⟩ := h
  exact ⟨ps,ok,rfl⟩

#print axioms sizes
#print axioms insert
#print axioms delete
#print axioms both
#print axioms coalesce
#print axioms ready

end Wvn.CanonicalHunks
