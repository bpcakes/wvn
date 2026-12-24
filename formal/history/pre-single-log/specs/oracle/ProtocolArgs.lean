import OracleArgs
import IdentityBatch
import ActorReplay
import LandingWorker
import ExportCommit
/- Symbolic argument selectors for the typed footprint and retry checks.
   The numbers below are oracle test tags, never JournalEntry tags. -/
namespace Wvn.ProtocolArgs
open OracleCbor OracleArgs Footprints

def selector : Value → Option Key
  | .array [.nat 0,.nat r] => some (.ctl (.roster r))
  | .array [.nat 1] => some (.ctl .rosterAll)
  | .array [.nat 2,.nat p] => some (.ctl (.principal p))
  | .array [.nat 3,r,.nat p,.nat role] => return .ctl (.role (← optional nat r) p role)
  | .array [.nat 4,.nat r,.nat k] => some (.ctl (.signer r k))
  | .array [.nat 5,.nat r] => some (.ctl (.runner r))
  | .array [.nat 6,.nat k] => some (.ctl (.kek k))
  | .array [.nat 7] => some (.ctl .clock)
  | .array [.nat 8,.nat b] => some (.ctl (.backup b))
  | .array [.nat 9,.nat op] => some (.ctl (.revoke op))
  | .array [.nat 10] => some (.ctl .openSet)
  | .array [.nat 11] => some (.ctl .restore)
  | .array [.nat 12,.nat 0,.nat k] => some (.repo (.denial (.signer k)))
  | .array [.nat 12,.nat 1,.nat p] => some (.repo (.denial (.sponsor p)))
  | .array [.nat 12,.nat 2,.nat r] => some (.repo (.denial (.runner r)))
  | .array [.nat 12,.nat 3,.nat t] => some (.repo (.denial (.token t)))
  | .array [.nat 12,.nat 4,.nat k] => some (.repo (.denial (.issuer k)))
  | .array [.nat 13] => some (.repo .barrier)
  | .array [.nat 14,.nat b] => some (.repo (.tip b))
  | .array [.nat 15,.nat b] => some (.repo (.hold b))
  | .array [.nat 16,.nat c] => some (.repo (.change c))
  | .array [.nat 17,.nat b] => some (.repo (.queue b))
  | .array [.nat 18,.nat d] => some (.repo (.taint d))
  | .array [.nat 19,.nat s,.nat k] => some (.repo (.actorIdem s k))
  | .array [.nat 20,.nat s] => some (.repo (.seqHigh s))
  | .array [.nat 21,.nat t] => some (.repo (.claimTask t))
  | .array [.nat 22,.nat e] => some (.repo (.claimEvent e))
  | .array [.nat 23,.nat j,.nat k,.nat t] => some (.repo (.job j k t))
  | .array [.nat 24,.nat d,.nat s,.nat r] => some (.repo (.effect d s r))
  | .array [.nat 25,.nat c,.nat d,.nat p,.nat a] => some (.repo (.scopeQual c d p a))
  | .array [.nat 26,.nat k] => some (.repo (.pack k))
  | .array [.nat 27,.nat i] => some (.ctl (.globalId i))
  | .array [.nat 28,.nat k] => some (.ctl (.globalKey k))
  | .array [.nat 29,.nat k] => some (.ctl (.issuer k))
  | .array [.nat 30,.nat t] => some (.ctl (.token t))
  | .array [.nat 31,.nat a,.nat i] => some (.ctl (.actorIdem a i))
  | .array [.nat 32] => some (.repo .taintAll)
  | .array [.nat 33] => some (.ctl .adminSet)
  | .array [.nat 34,.nat e,.nat g] => some (.repo (.format1 e g))
  | .array [.nat 35,.nat r] => some (.repo (.release r))
  | .array [.nat 36,.nat t] => some (.repo (.track t))
  | .array [.nat 37,e,.nat d,.nat k] => return .repo (.irreversible (← optional nat e) d k)
  | .array [.nat 38,.nat n,.nat k] => some (.repo (.seqKey n k))
  | _ => none

def footprint : Value → Option SetPair
  | .array [reads,writes] => return ⟨← vector selector reads,← vector selector writes⟩
  | _ => none

-- Inverse on typed selectors after the test transport has decoded.
-- The last tag represents only the per-sequence negative control.
def numberOrRoot : Option Nat → Value
  | none => .null
  | some n => .nat n

def view : Key → Value
  | .ctl (.roster r) => .array [.nat 0,.nat r]
  | .ctl .rosterAll => .array [.nat 1]
  | .ctl (.principal p) => .array [.nat 2,.nat p]
  | .ctl (.role r p k) => .array [.nat 3,numberOrRoot r,.nat p,.nat k]
  | .ctl (.signer r k) => .array [.nat 4,.nat r,.nat k]
  | .ctl (.runner r) => .array [.nat 5,.nat r]
  | .ctl (.kek k) => .array [.nat 6,.nat k]
  | .ctl .clock => .array [.nat 7]
  | .ctl (.backup b) => .array [.nat 8,.nat b]
  | .ctl (.revoke op) => .array [.nat 9,.nat op]
  | .ctl .openSet => .array [.nat 10]
  | .ctl .restore => .array [.nat 11]
  | .repo (.denial (.signer k)) => .array [.nat 12,.nat 0,.nat k]
  | .repo (.denial (.sponsor p)) => .array [.nat 12,.nat 1,.nat p]
  | .repo (.denial (.runner r)) => .array [.nat 12,.nat 2,.nat r]
  | .repo (.denial (.token t)) => .array [.nat 12,.nat 3,.nat t]
  | .repo (.denial (.issuer k)) => .array [.nat 12,.nat 4,.nat k]
  | .repo .barrier => .array [.nat 13]
  | .repo (.tip b) => .array [.nat 14,.nat b]
  | .repo (.hold b) => .array [.nat 15,.nat b]
  | .repo (.change c) => .array [.nat 16,.nat c]
  | .repo (.queue b) => .array [.nat 17,.nat b]
  | .repo (.taint d) => .array [.nat 18,.nat d]
  | .repo (.actorIdem a i) => .array [.nat 19,.nat a,.nat i]
  | .repo (.seqHigh s) => .array [.nat 20,.nat s]
  | .repo (.claimTask t) => .array [.nat 21,.nat t]
  | .repo (.claimEvent e) => .array [.nat 22,.nat e]
  | .repo (.job j k t) => .array [.nat 23,.nat j,.nat k,.nat t]
  | .repo (.effect d s r) => .array [.nat 24,.nat d,.nat s,.nat r]
  | .repo (.scopeQual c d p a) => .array [.nat 25,.nat c,.nat d,.nat p,.nat a]
  | .repo (.pack k) => .array [.nat 26,.nat k]
  | .ctl (.globalId i) => .array [.nat 27,.nat i]
  | .ctl (.globalKey k) => .array [.nat 28,.nat k]
  | .ctl (.issuer k) => .array [.nat 29,.nat k]
  | .ctl (.token t) => .array [.nat 30,.nat t]
  | .ctl (.actorIdem a i) => .array [.nat 31,.nat a,.nat i]
  | .repo .taintAll => .array [.nat 32]
  | .ctl .adminSet => .array [.nat 33]
  | .repo (.format1 e g) => .array [.nat 34,.nat e,.nat g]
  | .repo (.release r) => .array [.nat 35,.nat r]
  | .repo (.track t) => .array [.nat 36,.nat t]
  | .repo (.irreversible e d k) => .array [.nat 37,numberOrRoot e,.nat d,.nat k]
  | .repo (.seqKey n k) => .array [.nat 38,.nat n,.nat k]

theorem selectorView (k : Key) : selector (view k) = some k := by
  cases k with
  | ctl c =>
    cases c <;> try rfl
    case role r _ _ => cases r <;> rfl
  | repo r =>
    cases r <;> try rfl
    case denial s => cases s <;> rfl
    case irreversible e _ _ => cases e <;> rfl

theorem noAlias (h : view a = view b) : a = b :=
  Option.some.inj (by rw [← selectorView a,← selectorView b,h])

theorem allSelectors (ks : List Key) :
    (ks.map view).mapM selector = some ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [List.mapM_cons,selectorView,ih]

def project (p : SetPair) :=
  Value.array [.array (p.reads.map view),.array (p.writes.map view)]

theorem pairView (p : SetPair) : footprint (project p) = some p := by
  simp only [project,footprint,vector,allSelectors]
  rfl

def isolation (input : Value) : Option Bool := do
  let pairs ← vector footprint input
  guard (pairs.length ≤ 32)
  return isolated pairs

theorem allPairsDecoded (xs : List SetPair) :
    (xs.map project).mapM footprint = some xs := by
  induction xs with
  | nil => rfl
  | cons k ks ih => simp [List.mapM_cons,pairView,ih]

theorem isolationExact (xs : List SetPair) :
    isolation (.array (xs.map project)) = some true ↔
      xs.length ≤ 32 ∧ xs.Pairwise Independent := by
  simp only [isolation,vector,allPairsDecoded]
  by_cases h : xs.length ≤ 32
  · simp [guard,h,Footprints.allPairs]
  · simp [guard,h]
    exact fun eq => nomatch (show (none : Option Bool) = some true from eq)

def enroll : Value → Option IdentityBatch.Enrollment
  | .array [.nat r,.nat k,.nat u] => some ⟨r,k,u⟩
  | _ => none

def issue : Value → Option ActorReplay.Issue
  | .array [.nat n,.nat a,.nat k,.nat d,.nat v] => some ⟨n,⟨a,k,d⟩,v⟩
  | _ => none

def empty : ActorReplay.Ledger := ⟨fun _ => 0,fun _ => none⟩

def actorResult (rs : List ActorReplay.Issue) (q : ActorReplay.Request) : Value :=
  match ActorReplay.fold empty rs with
  | none => .null
  | some s =>
    match ActorReplay.lookup s q with
    | .fresh => .array [.nat 0]
    | .conflict => .array [.nat 1]
    | .replay n => .array [.nat 2,.nat n]

def worker : Value → Option LandingWorker.Context
  | .array [.flag boot,.flag owner,.nat tried,.nat ceil] =>
    if tried ≤ 8 ∧ ¬(boot = true ∧ owner = true) then some ⟨boot,owner,tried,ceil⟩ else none
  | _ => none

theorem noRootAlias :
    selector (.array [.nat 1]) = some (.ctl .rosterAll) ∧
    selector (.array [.nat 13]) = some (.repo .barrier) := ⟨rfl,rfl⟩

theorem bootDropsOwner (n limit : Nat) :
    worker (.array [.flag true,.flag true,.nat n,.nat limit]) = none := by simp [worker]

theorem noInitialReply : actorResult [] q = .array [.nat 0] := rfl

#print axioms selectorView
#print axioms noAlias
#print axioms allSelectors
#print axioms pairView
#print axioms allPairsDecoded
#print axioms isolationExact
#print axioms noRootAlias
#print axioms bootDropsOwner
#print axioms noInitialReply
end Wvn.ProtocolArgs
