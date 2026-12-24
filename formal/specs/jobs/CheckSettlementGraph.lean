import FiniteGraph
import CheckDecision
import EffectJournal

/- PS-PROJ-05. Independent Safe successor relation. Each edge carries
   the action number in Work order and the full destination state. -/
namespace Wvn.CheckSettlementGraph
open FiniteGraph

structure State where
  job : Nat
  stop : Nat
  late : Nat
  index : Nat
  settled : Nat
  qualified : Nat
  repoTaint : Nat
  scopeTaint : Nat
  verdict : Nat
  page : Nat
  dispatched : Nat
  loss : Nat
  terminal : Nat

def encode (s : State) : Row :=
  [s.job, s.stop, s.late, s.index, s.settled, s.qualified, s.repoTaint, s.scopeTaint, s.verdict, s.page, s.dispatched, s.loss, s.terminal]

def decode : Row → Option State
  | [job, stop, late, index, settled, qualified, repoTaint, scopeTaint, verdict, page, dispatched, loss, terminal] => some ⟨job, stop, late, index, settled, qualified, repoTaint, scopeTaint, verdict, page, dispatched, loss, terminal⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

theorem injective (eq : encode a = encode b) : a = b := by
  have h := congrArg decode eq
  simpa only [roundtrip, Option.some.injEq] using h

def edge (n : Nat) (s : State) : Row := n :: encode s

def start : State := ⟨0,0,0,0,0,0,0,0,0,0,0,0,4⟩
def initial : Rows := ((List.range 4).map fun i => encode {start with loss := i}) ++
  (List.range 4).map fun k => encode {start with job := 6, terminal := k}

def reuse (s : State) :=
  let key : CheckDecision.Key := ⟨0,1,2,3,true⟩
  let policy : CheckDecision.Policy := ⟨key,true,true,false,some 1,some 8,[7],[9]⟩
  let snap : CheckDecision.Snapshot :=
    ⟨5,4,10,8,6,s.repoTaint+s.scopeTaint,[11],[],if s.qualified == 1 && s.loss == 0 then [key] else []⟩
  let result : CheckDecision.Row := ⟨key,true,0,true,true,2,11,7,true,8,none,0,9,9,12⟩
  s.index != 0 && s.page == 1 && CheckDecision.satisfied policy snap [result]

def nextJob (s : State) : Rows :=
  match s.job with
  | 0 => [edge 0 {s with job := 1, dispatched := 1}]
  | 1 => [edge 1 {s with job := 2},edge 2 {s with job := 3, stop := 1}]
  | 2 => [edge 3 {s with job := 3, stop := 2}]
  | 3 => [edge 4 {s with job := 4}]
  | 4 => [edge 5 {s with job := 5}]
  | _ => []

-- The ExternalEffect branch is projected onto two synthetic ticket
-- identities for the same operation. The retry predicate is the actual
-- EffectJournal issue decision used for the unbounded prefix proof.
def ticket (n : Nat) : EffectJournal.Ticket :=
  ⟨"r","effect",n,⟨1,ByteArray.empty⟩,ByteArray.empty⟩

def replaceable (s : State) :=
  let prior := [EffectJournal.Event.issue 0 (ticket 1)]
  let xs := if s.index = 2 then .settle 1 (ticket 1) s.terminal :: prior else prior
  s.stop == 1 && EffectJournal.permitted xs (.issue 2 (ticket 2))

def effect (s : State) : Rows :=
  let recovery := if (s.job == 8 || s.job == 9) && s.late == 0 then
    [edge 22 {s with late := 1}] else []
  let retry := if 7 ≤ s.job ∧ s.job ≤ 10 ∧ replaceable s = true then
    [edge 20 {s with job := 11}] else []
  let localEdges := match s.job with
    | 6 => [edge 16 {s with job := 7, dispatched := 1}]
    | 7 => if s.terminal = 3 then [edge 17 {s with job := 8, stop := 1}]
      else [edge 19 {s with job := 10, stop := 2, index := 2}]
    | 8 => [edge 18 {s with job := 9, index := 2}]
    | 10 => [edge 21 {s with job := 12}]
    | _ => []
  localEdges ++ retry ++ recovery

theorem retry (s : State) : replaceable s = true ↔
    s.stop = 1 ∧ s.index = 2 ∧ s.terminal = 3 := by
  by_cases seen : s.index = 2 <;>
    simp [replaceable,EffectJournal.permitted,EffectJournal.covered,EffectJournal.fence,
      EffectJournal.Ticket.identity,EffectJournal.Ticket.effect,ticket,seen]

theorem localOnly (s : State) (before : s.index = 0) : replaceable s = false := by
  simp [Bool.eq_false_iff,retry,before]

def moves (s : State) : Rows :=
  if s.job ≥ 6 then effect s else
  if s.verdict != 0 then [] else
  (if s.settled == 0 then
    nextJob s ++ (if s.job == 2 || s.job == 5 then
      if s.index == 0 then [edge 9 {s with index := 2, settled := 1, page := 1}]
      else if s.page == 1 then [edge 8 {s with settled := 1}] else [] else [])
  else
    (if s.qualified == 0 && s.loss != 1 && s.loss != 2 then [edge 10 {s with qualified := 1}] else []) ++
    (if reuse s then [edge 13 {s with verdict := 1}] else [edge 14 {s with verdict := 2}])) ++
  (if s.job >= 3 && s.late == 0 then [edge 6 {s with late := 1}] else []) ++
  (if s.index == 0 then [edge 7 {s with index := 1}] else []) ++
  (if s.page == 0 then [edge 15 {s with page := 1}] else []) ++
  (if s.repoTaint == 0 then [edge 11 {s with repoTaint := 1}] else []) ++
  (if s.scopeTaint == 0 then [edge 12 {s with scopeTaint := 1}] else [])

theorem versionZero :
    let granted := {start with index := 1, page := 1, qualified := 1, settled := 1}
    reuse granted = true ∧ reuse {granted with repoTaint := 1} = false ∧
    reuse {granted with scopeTaint := 1} = false := by decide

theorem threeCuts (n : Nat) (lost : n = 1 ∨ n = 2 ∨ n = 3) :
    reuse {start with index := 1, page := 1, qualified := 1, settled := 1, loss := n} = false := by
  rcases lost with rfl|rfl|rfl <;> decide

def model : Model := ⟨initial, fun row => (decode row).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms injective
#print axioms retry
#print axioms localOnly
#print axioms versionZero
#print axioms threeCuts
#print axioms onState

end Wvn.CheckSettlementGraph
