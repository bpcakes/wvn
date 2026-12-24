import JobBinding
import JournalFrame
/- §§3.1, 6.4 and 9.4. The Repository log records the target decision
   independently of local settlement. This layer checks journal shape
   and ordering. EffectDecision and EffectJournal connect source evidence
   to the admitted records. Identifiers and evidence references are opaque. -/
namespace Wvn.EffectRecord
open JobBinding JournalFrame

structure Key where
  origin : JobOriginKey
  op : ExternalOp
  env : Nat
  deriving DecidableEq

inductive Decision where
  | applied (obs : Nat)
  | notApplied (absentNow excludesLate : Bool)
  | targetIdempotent
  | unknown
  deriving DecidableEq

inductive Phase where
  | pending
  | halted
  | authorized
  | applied (obs : Nat)
  deriving DecidableEq

structure Resolution where
  approvers : List Nat
  hasReason : Bool
  deriving DecidableEq

structure Source where
  evidence : Nat
  operator : Option Resolution
  deriving DecidableEq

structure Record where
  key : Key
  ordinal : Nat
  decision : Decision
  source : Source
  deriving DecidableEq

def mayFollow : Phase → Decision → Bool
  | .pending, _ | .halted, _ => true
  | .authorized, .unknown => true
  | _, _ => false

def outcome : Decision → Phase
  | .applied obs => .applied obs
  | .notApplied .. | .targetIdempotent => .authorized
  | .unknown => .halted

def validDecision : Decision → Bool
  | .notApplied now excludes => now && excludes
  | _ => true

structure Row where
  key : Key
  issued : Nat
  latest : Option Record
  used : List Nat
  deriving DecidableEq

def Row.cursor (r : Row) := (r.latest.map Record.ordinal).getD r.issued
def Row.phase (r : Row) := (r.latest.map fun e => outcome e.decision).getD .pending
def Row.unresolved (r : Row) := r.phase = .pending ∨ r.phase = .halted

def start (k : Key) (n : Nat) (used : List Nat) : Row :=
  ⟨k,n,none,k.origin.attempt :: used⟩

def replace (old : Row) (k : Key) (n : Nat) : Option Row := do
  guard (old.phase = .authorized ∧ old.cursor < n ∧ n < maxSQL-1 ∧
    k.op = old.key.op ∧ k.env = old.key.env ∧ k.origin.attempt ∉ old.used)
  return start k n old.used

def accept (r : Row) (e : Record) : Option Row := do
  guard (e.key = r.key ∧ r.cursor < e.ordinal ∧ e.ordinal < maxSQL-1 ∧
    mayFollow r.phase e.decision = true ∧ validDecision e.decision = true ∧
    (r.phase = .halted → e.source.operator ≠ none))
  return {r with latest := some e}

abbrev Table := ExternalOp → Option Row

def put (table : Table) (atOp : ExternalOp) (row : Row) : Table :=
  fun op => if op = atOp then some row else table op

-- A bad prefix remains unusable through subsequent projections.
def dispatch (db : Option Table) (q : Request) (n : Nat) : Option Table := do
  let table ← db
  if q.kind ≠ .deployStep then return table
  let op ← q.external
  guard (op.repo = q.binding.repo ∧ op.stepName = q.operation ∧ op.stepName = q.key.1 ∧ n < maxSQL-1)
  let k := Key.mk (origin q) op q.target
  let row ← match table op with
    | none => some (start k n [])
    | some old => replace old k n
  return put table op row

def resolve (db : Option Table) (e : Record) : Option Table := do
  let table ← db
  let old ← table e.key.op
  let row ← accept old e
  return put table e.key.op row

theorem singleUse (ok : replace r k n = some t) :
    r.phase = .authorized ∧ r.cursor < n ∧ k.op = r.key.op ∧ k.env = r.key.env ∧
    k.origin.attempt ∉ r.used ∧ t.used = k.origin.attempt :: r.used ∧
    t.phase = .pending ∧ t.key = k ∧ t.cursor = n := by
  simp [replace,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨auth,later,_,op,env,fresh⟩,rfl⟩ := ok
  exact ⟨auth,later,op,env,fresh,rfl,rfl,rfl,rfl⟩

theorem consumed (ok : replace r k n = some t) : replace t other j = none := by
  simp [replace,guard,(singleUse ok).2.2.2.2.2.2.1]

theorem recorded (ok : accept r e = some t) :
    e.key = r.key ∧ r.cursor < e.ordinal ∧ e.ordinal < maxSQL-1 ∧
    mayFollow r.phase e.decision = true ∧ validDecision e.decision = true ∧
    (r.phase = .halted → e.source.operator ≠ none) ∧ t = {r with latest := some e} := by
  simpa [accept,guard,Option.bind_eq_some_iff,and_assoc,eq_comm (a := t)] using ok

theorem blocked (ok : accept r e = some t) (u : e.decision = .unknown) :
    t.phase = .halted ∧ t.unresolved ∧ replace t k n = none := by
  have phase : t.phase = .halted := by
    rw [(recorded ok).2.2.2.2.2.2]
    simp [Row.phase,u,outcome]
  exact ⟨phase,.inr phase,by simp [replace,guard,phase]⟩

theorem finalApplied (old : r.phase = .applied obs) :
    accept r e = none ∧ replace r k n = none := by
  simp [accept,replace,guard,old,mayFollow]

theorem bad : dispatch none q n = none ∧ resolve none e = none := ⟨rfl,rfl⟩

theorem other (neq : op ≠ x) : put t x row op = t op := if_neg neq

theorem ordinary (notDeploy : q.kind ≠ .deployStep) : dispatch db q n = db := by
  cases db <;> simp [dispatch,notDeploy]

theorem physical (valid : externalBound q op) (bound : n < maxSQL-1)
    (fresh : table op = none) :
    dispatch (some table) q n = some (put table op (start ⟨origin q,op,q.target⟩ n [])) := by
  obtain ⟨kind,logged,repo,step,name⟩ := valid
  simp [dispatch,kind,logged,repo,step,name,bound,fresh,guard]

#print axioms singleUse
#print axioms consumed
#print axioms recorded
#print axioms blocked
#print axioms finalApplied
#print axioms bad
#print axioms other
#print axioms ordinary
#print axioms physical
end Wvn.EffectRecord
