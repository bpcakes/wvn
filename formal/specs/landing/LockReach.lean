import LockEndpoint
/- PS-WIRE-POL-01. A closed superset can incorrectly excuse a removal.
   Take local workspace packages as roots. Check that the supplied
   root_reachable is the least closed set, even in a cycle. -/
namespace Wvn.LockReach
abbrev Edge := String × String × Nat

structure Graph where
  format : Nat
  ids : List String
  localNodes : List String
  edges : List Edge
  reachable : List String

inductive Path (g : Graph) : String → Prop where
  | root (hit : x ∈ g.localNodes) : Path g x
  | edge (previous : Path g x) (link : (x,y,k) ∈ g.edges) : Path g y

def visit (g : Graph) (seen : List String) : List String :=
  g.ids.filter fun v => decide (v ∈ seen) ||
    g.edges.any (fun (x,y,_) => decide (x ∈ seen ∧ y = v))

def walk (g : Graph) (seen : List String) : Nat → List String
  | 0 => seen
  | n+1 =>
    let next := visit g seen
    if next = seen then seen else walk g next n

def found (g : Graph) := walk g g.localNodes g.ids.length

def endpoints (g : Graph) :=
  decide (g.ids.Nodup ∧ g.edges.Nodup ∧ g.reachable.Nodup ∧
    (∀ n ∈ g.reachable, n ∈ g.ids) ∧ (∀ n ∈ g.localNodes, n ∈ g.reachable)) &&
    g.edges.all fun (u,v,_) => decide (u ∈ g.ids ∧ v ∈ g.ids ∧ (u ∈ g.reachable → v ∈ g.reachable))

def closed (g : Graph) :=
  endpoints g && (let visited := found g; g.reachable.all (fun n => decide (n ∈ visited)))

def required (base : Graph) (e : Edge) :=
  decide (e ∈ base.edges ∧ e.1 ∈ base.reachable)

theorem one (old : ∀ x ∈ seen, Path g x) (hit : y ∈ visit g seen) : Path g y := by
  have yes := Bool.or_eq_true_iff.mp (List.mem_filter.mp hit).2
  rcases yes with easy|more
  · exact old _ (of_decide_eq_true easy)
  · obtain ⟨⟨a,b,k⟩,m,h⟩ := List.any_eq_true.mp more
    have facts : a ∈ seen ∧ b = y := of_decide_eq_true h
    cases facts.2
    exact .edge (old a facts.1) m

theorem reached (old : ∀ x ∈ seen, Path g x) (hit : y ∈ walk g seen n) : Path g y := by
  induction n generalizing seen with
  | zero => exact old _ hit
  | succ k ih =>
    rw [walk] at hit
    split at hit
    · exact old _ hit
    · exact ih (fun _ m => one old m) hit

theorem links (ok : closed g = true) (m : (x,y,k) ∈ g.edges) :
    x ∈ g.ids ∧ y ∈ g.ids ∧ (x ∈ g.reachable → y ∈ g.reachable) :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 (x,y,k) m)

theorem exactSet (ok : closed g = true) : x ∈ g.reachable ↔ Path g x := by
  constructor
  · intro m
    have seen : x ∈ found g :=
      of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 x m)
    exact reached (fun _ h => .root h) seen
  · intro p
    have refs := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    induction p with
    | root m => exact refs.2.2.2.2 _ m
    | edge _ link ih => exact (links ok link).2.2 ih

theorem necessary (ok : closed g = true) : required g (u,v,k) = true ↔
    (u,v,k) ∈ g.edges ∧ Path g u := by simp [required,exactSet ok]

def unrelated : Graph :=
  ⟨0,["root","a","b"],["root"],[("a","b",0),("b","a",0)],["root","a","b"]⟩

theorem unreachableCycle : endpoints unrelated = true ∧ closed unrelated = false := by decide

#print axioms one
#print axioms reached
#print axioms links
#print axioms exactSet
#print axioms necessary
#print axioms unreachableCycle

end Wvn.LockReach
