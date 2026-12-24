import TraceSpec
/- Independent successor tables for bounded reductions. A transition is
   its action number followed by its entire destination. Compare sets
   in both directions, including every initial state and dead end.
   These checks compare two finite models. Applying the result to
   the concrete protocol also requires a simulation from that protocol. -/
namespace Wvn.FiniteGraph

abbrev Row := List Nat
abbrev Rows := List Row

structure Model where
  starts : Rows
  next : Row → Option Rows

def same (a b : Rows) : Bool :=
  a.all (fun r => decide (r ∈ b)) && b.all (fun r => decide (r ∈ a))

theorem same_iff (a b : Rows) :
    same a b = true ↔ ∀ r, r ∈ a ↔ r ∈ b := by
  simp only [same, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨f,g⟩ r => ⟨f r,g r⟩,fun h => ⟨fun r => (h r).mp,fun r => (h r).mpr⟩⟩

def step (m : Model) (s : Row) (a : Nat) (t : Row) : Option Bool := do
  return decide (a :: t ∈ (← m.next s))

def compareAt (m : Model) (s : Row) (terminal : Bool) (edges : Rows) : Option Bool := do
  let ys ← m.next s
  return (ys.isEmpty == terminal) && same ys edges

def machine (m : Model) : TraceSpec.Machine Row Nat where
  init s := s ∈ m.starts
  step s a t := a :: t ∈ (m.next s).getD []

theorem step_iff (decoded : m.next s = some ys) :
    step m s a t = some true ↔ (machine m).step s a t := by
  simp [machine, step, decoded]

theorem compare_iff :
    compareAt m s term edges = some true ↔
      ∃ ys, m.next s = some ys ∧ ys.isEmpty = term ∧ ∀ r, r ∈ ys ↔ r ∈ edges := by
  cases h : m.next s <;> simp [compareAt, h, same_iff]

/-- Side conditions of the Safe graph traversal after an injective state encoding. -/
structure Observation (m : Model) where
  seen : Row → Prop
  initial : Rows
  idle : Row → Bool
  edges : Row → Rows
  start : ∀ s ∈ initial, seen s
  closed : ∀ s a t, seen s → a :: t ∈ edges s → seen t
  seeds : same m.starts initial = true
  rows : ∀ s, seen s → compareAt m s (idle s) (edges s) = some true

variable {m : Model} (o : Observation m)

def observed : TraceSpec.Machine Row Nat where
  init s := s ∈ o.initial
  step s a t := a :: t ∈ o.edges s

theorem terminals (hs : o.seen s) :
    o.idle s = true ↔ m.next s = some [] := by
  obtain ⟨ys,h,eq,_⟩ := compare_iff.mp (o.rows s hs)
  cases ys <;> simp [h,← eq]

theorem agree (hs : o.seen s) :
    TraceSpec.allowed (machine m) s tag t ↔ TraceSpec.allowed (observed o) s tag t := by
  obtain ⟨ys,h,_,complete⟩ := compare_iff.mp (o.rows s hs)
  cases tag <;> simp [TraceSpec.allowed, machine, observed, h, complete]

theorem reaches (hs : o.seen s) (e : TraceSpec.allowed (observed o) s tag t) :
    o.seen t := by
  cases tag with
  | action a => exact o.closed s a t hs e.2
  | stutter _ => exact (show s = t from e) ▸ hs

theorem paths (hs : o.seen s) :
    TraceSpec.Path (machine m) s es t ↔ TraceSpec.Path (observed o) s es t := by
  constructor
  · intro p
    induction p with
    | empty => exact .empty
    | next h _ ih =>
      have e := (agree o hs).mp h
      exact .next e (ih (reaches o hs e))
  · intro p
    induction p with
    | empty => exact .empty
    | next h _ ih => exact .next ((agree o hs).mpr h) (ih (reaches o hs h))

theorem traces :
    TraceSpec.Accepts (machine m) s es t ↔ TraceSpec.Accepts (observed o) s es t := by
  have en := (same_iff _ _).mp o.seeds s
  constructor
  · rintro ⟨start,p⟩
    exact ⟨en.mp start,(paths o (o.start s (en.mp start))).mp p⟩
  · rintro ⟨start,p⟩
    exact ⟨en.mpr start,(paths o (o.start s start)).mpr p⟩

#print axioms same_iff
#print axioms step_iff
#print axioms compare_iff
#print axioms terminals
#print axioms agree
#print axioms reaches
#print axioms paths
#print axioms traces

end Wvn.FiniteGraph
