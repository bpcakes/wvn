import FiniteGraph
import LandingArgs
/- sharded PROJ-04. Compare all successors with their TLA+ action names.
   Compete has three possible winners. The separate operation 97 also
   checks each individual choice, including each disabled choice. -/
namespace Wvn.SweepGraph
open FiniteGraph LandingEdge LandingArgs

def encode (s : State) : Row :=
  [phases.idxOf s.phase,s.boot.toNat,s.now,cells.idxOf s.first,cells.idxOf s.second,s.checked,
   s.held.toNat,cells.idxOf s.seen,cells.idxOf s.outcome,s.retried.toNat,s.captured,s.late.toNat,
   s.cursor,s.decided,s.expiry,s.sampled,s.owner.toNat,s.retries,s.orphan.toNat]

def bool : Nat → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

def decode : Row → Option State
  | [p,b,now,x,y,k,h,read,result,retried,cap,late,cursor,atTime,expiry,sampled,owner,attempts,orphan] =>
    return ⟨← phases[p]?,← bool b,now,← cells[x]?,← cells[y]?,k,← bool h,← cells[read]?,
      ← cells[result]?,← bool retried,cap,← bool late,cursor,atTime,expiry,sampled,← bool owner,
      attempts,← bool orphan⟩
  | _ => none

theorem boolRound (b : Bool) : bool b.toNat = some b := by cases b <;> rfl
theorem roundtrip (s : State) : decode (encode s) = some s := by
  simp [decode,encode,phaseRound,cellRound,boolRound]

def ready := encode ⟨.ready,false,8,.empty,.empty,1,false,.unobserved,.unobserved,false,
  1,false,1,0,0,0,true,0,false⟩

def initial : Rows := ready :: [(false,false),(false,true),(true,false)].flatMap fun flags =>
  [9,10,11].flatMap fun clock => [0,7,8].map fun retries =>
    encode ⟨.held,flags.1,clock,.empty,.empty,1,true,.unobserved,.unobserved,false,1,false,
      1,8,10,8,flags.2,retries,false⟩

def tag : Event → Nat
  | .reserve => 0
  | .crash => 1
  | .loseOwner => 2
  | .tick => 3
  | .compete _ => 4
  | .commit => 5
  | .replay => 6
  | .retry => 7
  | .reject => 8
  -- Tag 9 is PutBeforeBind, enabled only by a negative control.
  | .inspect => 10
  | .staleInspect => 11
  | .decideRead => 12
  | .abort => 13
  | .project => 14
  | .clear => 15
  | .delayed => 16

def moves (s : State) : Rows :=
  events.filterMap fun e => (LandingEdge.step s e).map fun t => tag e :: encode t

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem exact (s t : State) (a : Nat) :
    FiniteGraph.step model (encode s) a (encode t) = some true ↔
      ∃ e ∈ events, tag e = a ∧ LandingEdge.step s e = some t := by
  have one (u : State) : encode u = encode t ↔ u = t :=
    ⟨fun h => Option.some.inj (by rw [←roundtrip u,h,roundtrip]),congrArg encode⟩
  simp [FiniteGraph.step,model,roundtrip,moves,List.mem_filterMap,Option.map_eq_some_iff,one,
    and_left_comm,and_comm]

#print axioms boolRound
#print axioms roundtrip
#print axioms exact
end Wvn.SweepGraph
