import LockWitness
import ApprovalDecision

/- PS-WIRE-POL-01, PS-MUT-LAND-01. Refine the canonical graph check
   into Approval.TierTwo. Package identities include exact source and
   pin. Edge identities include their dependency kind. Quantification
   over every index avoids trusting a caller's list of node numbers. -/
namespace Wvn.LockTier
open WireCbor (Data)
open LockEndpoint (Value identifier)
open LockWitness (localIds read readNode pinned union)
open LockReach (Graph Edge Path)
open Approval (TierTwo Locks)

theorem origin {ns : List Data} (ok : ns.mapM readNode = some values) (hit : v ∈ values) :
    ∃ node ∈ ns, readNode node = some v := by
  induction ns generalizing values with
  | nil => cases (show [] = values from Option.some.inj ok); simp at hit
  | cons x xs ih =>
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨a,step,tail,rest,rfl⟩ := ok
    rcases List.mem_cons.mp hit with first|next
    · exact ⟨x,by simp,by rw [first,step]⟩
    · obtain ⟨y,m,res⟩ := ih rest next
      exact ⟨y,List.mem_cons_of_mem _ m,res⟩

theorem identity (ok : read raw = some g) (hit : k ∈ g.ids) :
    ∃ n v, readNode n = some v ∧ identifier v = k ∧
      (∀ key, localIds k v = some key → key ∈ g.localNodes) := by
  simp [LockWitness.read,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,ok⟩ := ok
  unfold LockWitness.parse at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨values,scan,_,_,_,_,_,rfl⟩ := ok
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp hit
    obtain ⟨n,_,valid⟩ := origin scan m
    exact ⟨n,v,valid,rfl,fun _ yes => List.mem_filterMap.mpr ⟨_,m,yes⟩⟩
  · contradiction

def immutable (k : String) := ∃ n v u p,
  identifier (.dependency n v u p) = k ∧ pinned u p = true

theorem external (ok : read raw = some g) (hit : k ∈ g.ids) (outside : k ∉ g.localNodes) :
    immutable k := by
  obtain ⟨n,v,yes,rfl,link⟩ := identity ok hit
  cases v with
  | workspace n v p => exact False.elim (outside (link _ rfl))
  | dependency name version uri pin =>
    refine ⟨name,version,uri,pin,rfl,?_⟩
    unfold readNode at yes
    split at yes <;> try simp at yes
    obtain ⟨pinOk,rfl,rfl,rfl,rfl⟩ := yes
    exact pinOk

inductive Item where
  | node (name : String)
  | link (edge : Edge)

def member (g : Graph) : Item → Prop
  | .node n => n ∈ g.ids
  | .link e => e ∈ g.edges

def required (base : Graph) : Item → Prop
  | .node n => Path base n
  | .link e => e ∈ base.edges ∧ Path base e.1

def supplied (out : Graph) : Item → Prop
  | .node n => n ∈ out.ids ∧ n ∉ out.localNodes
  | .link e => e ∈ out.edges

def manifest (allowed : List String) : Item → Prop
  | .node n => n ∈ allowed
  | .link _ => False

def fixed : Item → Prop
  | .node n => immutable n
  | .link _ => True

structure Cut where
  prior : Graph
  approved : Graph
  base : Graph
  out : Graph
  stable : List String
  changed : Nat → Prop
  regular : Nat → Prop

def obligations (x : Cut) (decode : Nat → Item) : Locks where
  changed := x.changed
  declaredNonExecutableFile := x.regular
  localPackage i := member x.out (decode i) ∧ manifest x.out.localNodes (decode i)
  unmodifiedManifest i := manifest x.stable (decode i)
  externalOrEdge i := supplied x.out (decode i)
  pinnedOrEdge i := fixed (decode i)
  base i := member x.base (decode i)
  approved i := member x.approved (decode i)
  approvedBase i := member x.prior (decode i)
  requiredByBase i := required x.base (decode i)
  output i := member x.out (decode i)

theorem tier (scan : read raw = some x.out) (closed : LockReach.closed x.base = true)
    (ok : union x.stable x.prior x.approved x.base x.out = true)
    (files : ∀ i, x.changed i → x.regular i) (decode : Nat → Item) :
    TierTwo (obligations x decode) := by
  obtain ⟨clean,src,edge,add,more⟩ := LockWitness.obligations ok
  obtain ⟨needed,links⟩ := LockWitness.removals ok closed
  refine ⟨files,?_,?_,?_,?_⟩
  · intro i
    simp only [obligations]
    cases decode i with
    | node n => exact fun m => ⟨clean n m.1 m.2,src n m.1⟩
    | link _ => exact fun m => False.elim m.2
  · intro i
    simp only [obligations]
    cases decode i with
    | node n => exact fun m => ⟨external scan m.1 m.2,src n m.1⟩
    | link e => exact fun m => ⟨trivial,edge e m⟩
  · intro i
    simp only [obligations]
    cases decode i with
    | node n => exact add n
    | link e => exact more e
  · intro i
    simp only [obligations]
    cases decode i with
    | node n => exact fun m miss bad keep => bad (needed n m miss keep)
    | link e => exact fun m miss bad keep => bad (links e m miss keep)

theorem discharged (ok : LockWitness.check stable [a,b,c,d] = true)
    (files : ∀ i : Nat, changed i → regular i) : ∃ w x y z,
    read a = some w ∧ read b = some x ∧ read c = some y ∧ read d = some z ∧
    ∀ index, TierTwo (obligations ⟨w,x,y,z,stable,changed,regular⟩ index) := by
  obtain ⟨w,x,y,z,A,B,C,D,_,_,closed,_,valid⟩ := LockWitness.four ok
  exact ⟨w,x,y,z,A,B,C,D,tier D closed valid files⟩

#print axioms origin
#print axioms identity
#print axioms external
#print axioms tier
#print axioms discharged

end Wvn.LockTier
