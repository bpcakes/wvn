import Recovery
/- §9.4. Recovery.SafeRetry closes a local attempt. ReconcileTargetOp
   answers a different question about the remote operation. A definitive
   NotApplied rules out late execution. A pending operation is Unknown.
   Driver truthfulness and native target deduplication are assumptions. -/
namespace Wvn.TargetRecovery
open JobBinding JournalProjection

inductive Remote where
  | absent | pending | applied (observation : Nat)
  deriving DecidableEq

inductive Reply where
  | applied (observation : Nat) | notApplied | unknown
  deriving DecidableEq

inductive Action where
  | advance (observation : Nat) | retry | haltUnknown
  deriving DecidableEq

def Sound (state : Remote) : Reply → Prop
  | .applied obs => state = .applied obs
  | .notApplied => state = .absent
  | .unknown => True

def choose (localState : Recovery.Local) (native : Bool) (reply : Reply) : Action :=
  if localState = .never ∨ native = true then .retry else
  match reply with
  | .applied obs => .advance obs
  | .notApplied => .retry
  | .unknown => .haltUnknown

-- Driver observations are evidence, not the physical state. A read
-- showing no effect does not establish that there are no delayed writes.
structure Observation where
  applied : Option Nat
  excludesLate : Bool

def reconcile (readout : Observation) : Reply :=
  match readout.applied with
  | some obs => .applied obs
  | none => if readout.excludesLate then .notApplied else .unknown

def Honest (readout : Observation) (state : Remote) :=
  (∀ obs, readout.applied = some obs → state = .applied obs) ∧
  (readout.applied = none → readout.excludesLate = true → state = .absent)

theorem definitive : reconcile readout = .notApplied ↔
    readout.applied = none ∧ readout.excludesLate = true := by
  cases readout with
  | mk hit clear => cases hit <;> cases clear <;> simp [reconcile]

theorem consistent (contract : Honest readout state) :
    Sound state (reconcile readout) := by
  cases h : readout.applied with
  | some obs => simpa [reconcile,h,Sound] using contract.1 obs h
  | none =>
    cases l : readout.excludesLate with
    | true => simpa [reconcile,h,l,Sound] using contract.2 h l
    | false => simp [reconcile,h,l,Sound]

theorem inconclusive (past : stage ≠ .never) (blank : readout.applied = none)
    (late : readout.excludesLate = false) :
    choose stage false (reconcile readout) = .haltUnknown := by
  simp [choose,reconcile,past,blank,late]

theorem alreadyApplied (found : readout.applied = some obs) :
    reconcile readout = .applied obs := by simp [reconcile,found]

structure Incident where
  request : Request
  op : ExternalOp
  history : Recovery.History
  localState : Recovery.Local
  signed : Request → Recovery.Local → Prop
  native : Bool
  reconcile : ExternalOp → Reply

def action (i : Incident) := choose i.localState i.native (i.reconcile i.op)

structure Ready (db : State) (i : Incident) : Prop where
  logged : Recovery.Uncertain db i.request
  bound : externalBound i.request i.op
  stopped : Recovery.SafeRetry i.history i.request i.localState i.signed

theorem excluded (ok : Ready db i) :
    i.localState ≠ .running ∧ Recovery.receiveLease i.localState ≠ .running :=
  Recovery.exclusion ok.stopped (deploymentLogged ok.bound)

theorem noExit (exit : i.localState = .exited) : ¬ Ready db i := by
  intro ok
  have stop := ok.stopped
  rw [exit] at stop
  exact Recovery.noExitOnly (deploymentLogged ok.bound) stop

theorem authorizedRetry (ok : Ready db i) (retry : action i = .retry) :
    (i.localState = .never ∧ i.signed i.request .never) ∨
    i.native = true ∨ i.reconcile i.op = .notApplied := by
  by_cases never : i.localState = .never
  · have stop := ok.stopped
    simp [Recovery.SafeRetry,deploymentLogged ok.bound,never] at stop
    exact .inl ⟨never,stop⟩
  by_cases native : i.native = true
  · exact .inr (.inl native)
  right; right
  cases result : i.reconcile i.op <;> simp_all [action,choose]

theorem applied (done : action i = .advance obs) :
    i.localState ≠ .never ∧ i.native = false ∧ i.reconcile i.op = .applied obs := by
  cases result : i.reconcile i.op <;> simp [action,choose,result] at done ⊢
    <;> split at done <;> simp_all

theorem unresolved (openOp : i.localState ≠ .never) (single : i.native = false)
    (unknown : i.reconcile i.op = .unknown) : action i = .haltUnknown := by
  simp [action,choose,openOp,single,unknown]

theorem pending (openOp : i.localState ≠ .never) (single : i.native = false)
    (truth : Sound .pending (i.reconcile i.op)) : action i = .haltUnknown := by
  apply unresolved openOp single
  cases result : i.reconcile i.op <;> simp_all [Sound]

-- An operation can be in flight while an observation shows no effect.
-- If an old request will land, a new attempt can apply a second effect.
def committedEventually : Remote → Nat
  | .absent => 0
  | _ => 1

def afterRetry (native : Bool) (state : Remote) :=
  if native then 1 else committedEventually state + 1

theorem absenceOnly :
    choose .clean false .notApplied = .retry ∧
    ¬Sound .pending .notApplied ∧ afterRetry false .pending = 2 := by simp [choose,Sound,afterRetry,committedEventually]

-- For NeverStarted the induction hypothesis covers older attempts of the
-- same operation. The local tombstone applies only to the current attempt.
theorem atMostOnce (ok : Ready db i) (retry : action i = .retry)
    (old : i.localState = .never → i.native = false → state = .absent)
    (truth : i.localState ≠ .never → i.native = false → Sound state (i.reconcile i.op)) :
    afterRetry i.native state = 1 := by
  by_cases native : i.native = true
  · simp [afterRetry,native]
  have no : i.native = false := by simpa using native
  have empty : state = .absent := by
    by_cases never : i.localState = .never
    · exact old never no
    rcases authorizedRetry ok retry with h|h|h
    · exact False.elim (never h.1)
    · contradiction
    · simpa [h,Sound] using truth never no
  simp [empty,afterRetry,committedEventually]

structure Replacement (db : State) (i : Incident) (q : Request) (next : State) : Prop where
  prior : Ready db i
  permitted : action i = .retry
  fresh : q.key.2 ≠ i.request.key.2
  job : q.key.1 = i.request.key.1
  target : q.target = i.request.target
  root : q.binding.root = i.request.binding.root
  same : externalBound q i.op
  dispatched : Recovery.Uncertain next q

theorem stableOperation (r : Replacement db i q next) :
    i.request.external = q.external ∧ q.key.2 ≠ i.request.key.2 ∧
    Recovery.Uncertain next q ∧ duplicateAllowed q = false :=
  ⟨r.prior.bound.2.1.trans r.same.2.1.symm,r.fresh,r.dispatched,deploymentLogged r.same⟩

theorem noReplacement (held : action i = .haltUnknown ∨ action i = .advance obs) :
    ¬Replacement db i q next := by
  intro replace
  rcases held with h|h <;> rw [replace.permitted] at h <;> contradiction

theorem rebound (r : Replacement db i q next) :
    q.operation = i.request.operation ∧ q.key.1 = i.request.key.1 ∧
    q.target = i.request.target ∧ q.binding.root = i.request.binding.root :=
  ⟨r.same.2.2.2.1.trans r.prior.bound.2.2.2.1.symm,r.job,r.target,r.root⟩

-- Model arbitrarily many interrupted attempts of a single operation.
-- A Runner's NeverStarted observation leaves the prior remote state
-- unchanged. Other attempts may leave a pending or applied request.
-- The target contract is stable for the whole sequence.
inductive Series (op : ExternalOp) (native : Bool) :
    Request → List Nat → Remote → Prop where
  | start {q} (first : externalBound q op) : Series op native q [q.key.2] .absent
  | retry {db next i q used state seen} (prior : Series op native i.request used state)
      (sameOp : i.op = op) (sameTarget : i.native = native)
      (never : i.localState = .never → seen = state)
      (truth : i.localState ≠ .never → i.native = false → Sound seen (i.reconcile i.op))
      (retryable : Replacement db i q next) (fresh : q.key.2 ∉ used) :
      Series op native q (q.key.2 :: used) seen

theorem serial (run : Series op native q used state) :
    externalBound q op ∧ used.Nodup ∧ q.key.2 ∈ used ∧ (native = false → state = .absent) := by
  induction run with
  | start first => exact ⟨first,by simp,.head _,fun _ => rfl⟩
  | @retry db next i q used state seen _ sameOp sameTarget never truth retryable fresh ih =>
    refine ⟨sameOp ▸ retryable.same,List.nodup_cons.mpr ⟨fresh,ih.2.1⟩,.head _,?_⟩
    intro single
    have disabled := sameTarget.trans single
    have one := atMostOnce (state := seen) retryable.prior retryable.permitted
      (fun h _ => (never h).trans (ih.2.2.2 single)) truth
    cases seen <;> simp_all [afterRetry,committedEventually]

theorem repeated (history : Series i.op i.native i.request used state)
    (ok : Ready db i) (allowed : action i = .retry)
    (never : i.localState = .never → seen = state)
    (truth : i.localState ≠ .never → i.native = false → Sound seen (i.reconcile i.op)) :
    afterRetry i.native seen = 1 :=
  atMostOnce ok allowed (fun h single => (never h).trans ((serial history).2.2.2 single)) truth

#print axioms definitive
#print axioms consistent
#print axioms inconclusive
#print axioms alreadyApplied
#print axioms excluded
#print axioms noExit
#print axioms authorizedRetry
#print axioms applied
#print axioms unresolved
#print axioms pending
#print axioms absenceOnly
#print axioms atMostOnce
#print axioms stableOperation
#print axioms noReplacement
#print axioms rebound
#print axioms serial
#print axioms repeated
end Wvn.TargetRecovery
