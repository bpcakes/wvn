import AdminFrame
import RootProjection
/- sharded WIRE-CTL-06/10 and sharded MUT-00. A GlobalAdmin witness comes
   from the whole control frame. BeginRevoke immediately excludes a
   Sponsor from the count. Finalize does not restore that witness. -/
namespace Wvn.AdminCut
open FrameKeys WireCbor WireAtoms

structure State where
  roots : List Nat
  roles : List Nat
  excluded : List Nat

def member (s : State) (a : Nat) := decide (a ∈ s.roots ∧ a ∈ s.roles ∧ a ∉ s.excluded)

def fromControl (s : RootProjection.State) (unavailable : List Nat) : State :=
  let ids := s.roots.map RootProjection.Root.id
  ⟨ids,ids.filter (fun i => (none,i,0) ∈ s.roles),unavailable⟩

theorem fromLedger :
    member (fromControl s unavailable) a = true ↔
      (∃ r ∈ s.roots, r.id = a) ∧ (none,a,0) ∈ s.roles ∧ a ∉ unavailable := by
  simp [member,fromControl]
  grind

structure Delta where
  keyset : Selection
  add : Option Nat := none
  remove : Option Nat := none
  exclude : Option Nat := none

def role (take : Bool) (x : Selection) (target : Nat) : Delta :=
  if take then {keyset := x,add := some target}
  else {keyset := x,remove := some target}

-- Caller qualifications for the mutation are decisions on the common
-- prefix. For other role types, only the GlobalAdmin slice is observed.
def change (s : State) : Data → Option Delta
  | .array [.nat t,p@(.array [.null,.text id,.nat 0,.text a,_,_])] => do
    guard ((t = 5 ∨ t = 6) ∧ member s (name a) ∧ name id ∈ s.roots)
    return role (t = 5) (← control t p .plain) (name id)
  | .array [.nat 10,p@(.array [_,.array [.nat 1,.text id],_,.text a,_,_])] => do
    guard (member s (name a) ∧ name id ∈ s.roots)
    let active := decide (name id ∈ s.roles)
    return {keyset := ← control 10 p (.beginSponsor active),exclude := some (name id)}
  | _ => none

def grants (ds : List Delta) := ds.filterMap Delta.add
def removed (ds : List Delta) := ds.filterMap Delta.remove
def leaving (ds : List Delta) := ds.filterMap Delta.exclude
def after (s : State) (ds : List Delta) : State :=
  ⟨s.roots,grants ds ++ s.roles.filter (fun a => a ∉ removed ds),leaving ds ++ s.excluded⟩

def ready (s : State) (ds : List Delta) :=
  Footprints.isolated (ds.map fun x => x.keyset.pair) &&
  s.roots.any (member (after s ds))

theorem survives (ok : ready s ds = true) :
    ∃ a ∈ s.roots, (a ∈ grants ds ∨ a ∈ s.roles ∧ a ∉ removed ds) ∧
        a ∉ leaving ds ∧ a ∉ s.excluded := by
  simp only [ready,Bool.and_eq_true] at ok
  have ⟨a,ma,live⟩ := List.any_eq_true.mp ok.2
  simp [member,after] at live
  exact ⟨a,ma,live.2⟩

theorem marked (h : a ∈ leaving ds) : member (after s ds) a = false := by
  simp [member,after,h]

theorem permanent (no : a ∈ s.excluded) : member (after s ds) a = false := by
  simp [member,after,no]

theorem transferred (root : a ∈ s.roots) (new : a ∈ grants ds)
    (active : a ∉ s.excluded) (kept : a ∉ leaving ds)
    (disjoint : Footprints.isolated (ds.map fun x => x.keyset.pair) = true) :
    ready s ds = true := by
  rw [ready,disjoint,Bool.true_and]
  exact List.any_eq_true.mpr ⟨a,root,by simp [member,after,root,new,active,kept]⟩

def evaluate (s : State) (raw : ByteArray) : Option (Bool × Bool) := do
  let .array [_,.array [.nat 0,.array []],_,_,_,_,.array entries] ← ProtocolCbor.read raw | none
  guard (FrameWire.accept raw)
  let ds ← entries.mapM (change s)
  return (Footprints.isolated (ds.map fun x => x.keyset.pair),ready s ds)

theorem decision (ok : evaluate s raw = some (sliced,true)) :
    FrameWire.accept raw = true ∧ sliced = true ∧ ∃ ds, ready s ds = true := by
  unfold evaluate at ok
  obtain ⟨_,_,a⟩ := Option.bind_eq_some_iff.mp ok
  split at a
  · simp [Option.bind_eq_some_iff,guard] at a
    obtain ⟨w,ds,_,rfl,h⟩ := a
    refine ⟨w,?_,ds,h⟩
    simp only [ready,Bool.and_eq_true] at h
    exact h.1
  · contradiction

#print axioms fromLedger
#print axioms survives
#print axioms marked
#print axioms permanent
#print axioms transferred
#print axioms decision
end Wvn.AdminCut
