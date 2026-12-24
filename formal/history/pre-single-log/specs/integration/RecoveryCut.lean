import AuthoritySlots
import ClaimReplay
import VerifiedCut
/- This lemma concerns one shard. RestoreVector checks the coordinated cut.
   Candidate refinement across §§3.1, 3.3, 6.3, 7 and 8.
   The observed prefix may be stale. The last condition in Won is the
   outcome of a conditional creation at its atomic effect, never a HEAD
   followed by an unconditional write. Quiescence freezes the ordinals
   already dispatched. An old writer cannot submit at a new ordinal. -/
namespace Wvn.RecoveryCut
open AuthorityLog AuthoritySlots Evidence

structure Won (s : Slots) (scan : Log) : Prop where
  observed : proposal s scan
  free : s scan.length = none

variable {s : Slots} {scan events : Log}

-- Prove that the winner actually saw the whole history, including any
-- successful request whose response was lost before the restart.
theorem complete (h : History s events) (won : Won s scan) : scan = events := by
  rw [(coherent h).1] at won
  have observed := won.observed
  have long : events.length ≤ scan.length := by
    apply Nat.le_of_not_gt
    intro lt
    have free := won.free
    simp [view,lt] at free
  apply List.ext_getElem?
  intro i
  by_cases lt : i < scan.length
  · have eq := List.getElem?_eq_getElem lt
    exact eq.trans (observed i _ eq).symm
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt lt),
        List.getElem?_eq_none (Nat.le_trans long (Nat.le_of_not_gt lt))]

theorem staleScan (h : History s events) (observed : proposal s scan) (stale : scan ≠ events) :
    create s scan.length .barrier = s ∧ ¬ Won s scan := by
  have denied : ¬ Won s scan := fun won => stale (complete h won)
  refine ⟨?_,denied⟩
  cases hit : s scan.length with
  | none => exact False.elim (denied ⟨observed,hit⟩)
  | some _ => exact colliding hit _

abbrev Pending := List (Log × Op)
def old (s : Slots) (ps : Pending) := ∀ p, p ∈ ps → proposal s p.1
def arrive (s : Slots) (ps : Pending) : Slots :=
  ps.foldl (fun store p => create store p.1.length p.2) s

-- Bound neither the number of late PUTs nor the suffix of valid new work.
theorem drain (events more : Log) (ps : Pending) (frozen : old (view events) ps) :
    arrive (view (events ++ .barrier :: more)) ps = view (events ++ .barrier :: more) := by
  induction ps with
  | nil => rfl
  | cons p tail ih =>
    have bound := noHole (frozen p (.head _))
    have lt : p.1.length < (events ++ .barrier :: more).length := by simp; omega
    have hit : view (events ++ .barrier :: more) p.1.length = some _ := List.getElem?_eq_getElem lt
    change arrive (create _ p.1.length p.2) tail = _
    rw [colliding hit]
    exact ih fun q present => frozen q (.tail _ present)

theorem barrier (h : History s events) (won : Won s scan) (ps : Pending) (frozen : old s ps) :
    History (arrive (create s scan.length .barrier) ps) (events ++ [.barrier]) ∧
    (replay (scan ++ [.barrier])).authority.generation = (replay events).authority.generation+1 ∧
    (replay (scan ++ [.barrier])).authority.projection = (replay events).authority.durable ∧
    (∀ later, arrive (view (events ++ .barrier :: later)) ps =
        view (events ++ .barrier :: later)) := by
  have eq := complete h won
  subst scan
  have step := History.complete h events won.observed .barrier
  rw [appendAt,if_pos rfl] at step
  have facts := resumeExact events
  simp only [appendAt,if_pos] at facts
  rw [(coherent h).1] at frozen
  rw [(coherent step).1,drain events [] ps frozen]
  rw [(coherent step).1] at step
  exact ⟨step,facts.1,facts.2.1,fun later => drain events later ps frozen⟩

-- The old database can supply other decision fields. Only the replayed
-- journal supplies counters and signer status. The barrier does not
-- authorize a changed head, unreviewed content or a different policy.
noncomputable def installed (scan later : Log) (d : Land.Decision) :=
  {d with ctx := AuthorityLog.current (AuthorityLog.replay (scan ++ Op.barrier :: later)) d.ctx}

theorem recovery (h : History s events) (won : Won s scan) (later : Log)
    (d : Land.Decision) (tip : Nat) (ok : Land.Allows (installed scan later d) tip) :
    VerifiedCut.qualifying (events ++ .barrier :: later) (installed scan later d) tip ∧
    ¬ Rollback.Allowed (replay (events ++ .barrier :: later)).authority
      (replay events).authority.generation := by
  rw [complete h won] at ok ⊢
  exact ⟨VerifiedCut.bothPolicies ⟨rfl,rfl⟩ ((Land.exact _ _).mp ok),staleGeneration _ _⟩

theorem historicalClaim (h : History s events) (won : Won s scan) (later : Log)
    {id : Nat} (oldEvent : ClaimReplay.seen events id) (owner gen : Nat) :
    let resumed := scan ++ Op.barrier :: later
    ClaimReplay.request resumed owner id gen = resumed := by
  rw [complete h won]
  exact ClaimReplay.historical oldEvent _

theorem allocated (h : History s events) (won : Won s scan) (before rest later : Log)
    (k : Nat) (saved : events = before ++ .issue k :: rest) :
    let assigned := (Coordination.issue (replay before).authority.durable.allocator k).2
    let active := (replay (scan ++ Op.barrier :: later)).authority
    Coordination.issue active.projection.allocator k = (active.durable.allocator,assigned) ∧
    ∀ other, active.projection.allocator.assigned other = some assigned → other = k := by
  rw [complete h won,saved,List.append_assoc,List.cons_append]
  exact stableMapping _ _ _

theorem staleReceipt (h : History s events) (won : Won s scan) (before rest later : Log)
    (d : Land.Decision) (c : Check) (r : Receipt) (w : Binding)
    (affected : Nat → Prop) (saved : events = before ++ .retract w.repo affected :: rest)
    (bound : r.binding = some w) (hit : affected w.scope)
    (issued : w.taintGen ≤ (replay before).scopes w.repo w.scope) :
    ¬Accepts (installed scan later d).ctx c r := by
  rw [complete h won,saved]
  unfold installed
  rw [List.append_assoc,List.cons_append]
  exact noOldReceipt _ _ d.ctx bound hit issued

theorem bannedSigner (h : History s events) (won : Won s scan) (before rest later : Log)
    (d : Land.Decision) (c : Check) (r : Receipt)
    (saved : events = before ++ .revoke d.ctx.repo r.signer :: rest) :
    ¬Accepts (installed scan later d).ctx c r := by
  rw [complete h won,saved]
  unfold installed
  rw [List.append_assoc,List.cons_append]
  exact noOldSigner _ _ c r d.ctx

-- Both required policies have actual witnesses in this decision.
-- The old database alone accepts it. The winning barrier has seen an
-- intervening revert. Neither old Receipt can discharge even the base Check.
def undo : Op := .retract 1 (· = 1)

theorem oneRecord (op : Op) : History (view [op]) [op] ∧ Won (view [op]) [op] := by
  have observed : proposal (view []) [] := fun _ _ => id
  have first := History.complete (s := view []) .start [] observed op
  rw [fresh] at first
  exact ⟨first,fun _ _ => id,rfl⟩

theorem oldCut (later : Log) :
    Land.Allows Witness.land 0 ∧ ¬Land.Allows (installed [undo] later Witness.land) 0 := by
  refine ⟨Witness.allowed,fun ok => ?_⟩
  have j := (Land.exact _ _).mp ok
  obtain ⟨r,inList,accepted⟩ := j.baseChecks (Witness.check 0) (.head _)
  have bound : r.binding = some Witness.bind := by
    change r ∈ [Witness.receipt 0,Witness.receipt 1] at inList
    simp at inList
    rcases inList with rfl | rfl <;> rfl
  obtain ⟨h,won⟩ := oneRecord undo
  exact staleReceipt h won [] [] later Witness.land (Witness.check 0) r Witness.bind
    (· = 1) rfl bound rfl (Nat.le_refl _) accepted

theorem signerLost (later : Log) :
    ¬Land.Allows (installed [.revoke 1 12] later Witness.land) 0 := by
  intro ok
  obtain ⟨r,inList,accepted⟩ := ((Land.exact _ _).mp ok).candidateChecks (Witness.check 1) (.head _)
  have signer : r.signer = 12 := by
    change r ∈ [Witness.receipt 0,Witness.receipt 1] at inList
    simp at inList
    rcases inList with rfl | rfl <;> rfl
  obtain ⟨h,won⟩ := oneRecord (.revoke 1 12)
  exact bannedSigner h won [] [] later Witness.land (Witness.check 1) r (by rw [signer]; rfl) accepted

-- Independently verified reruns settle later and carry generation 1.
-- This is a new observation, with verified and successful facts supplied
-- by the trusted runner boundary. No envelope is modified in storage.
def rerun (env : Nat) : Receipt :=
  ⟨12,13,true,14,15,some 16,18,some { Witness.bind with taintGen := 1 },19,some env,99,11,1⟩

def observed (r : Receipt) := Witness.ctx.verified r ∨ r = rerun 0 ∨ r = rerun 1

noncomputable def retried : Land.Decision :=
  installed [undo] [] {Witness.land with
    ctx := {Witness.ctx with verified := observed, successful := observed}
    receipts := [Witness.receipt 0,Witness.receipt 1,rerun 0,rerun 1]}

theorem fresh (env : Nat) (ok : env = 0 ∨ env = 1) :
    Accepts retried.ctx (Witness.check env) (rerun env) := by
  have signed : observed (rerun env) := .inr (ok.imp (congrArg rerun) (congrArg rerun))
  refine ⟨{Witness.bind with taintGen := 1},signed,⟨⟨rfl,rfl,rfl⟩,rfl⟩,signed,⟨rfl,rfl,rfl⟩,
    ⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,?_⟩,rfl,fun _ => rfl,rfl,rfl,⟨env,rfl,rfl⟩,⟨?_,?_⟩,⟨rfl,by simp [Witness.check,rerun]⟩⟩
  · change 1 = Taint.revert (fun _ _ => 0) 1 (· = 1) 1 1
    simp [Taint.revert]
  · change Timely 100 99 (some 2)
    exact ⟨by decide,by simp⟩
  · exact id

theorem rerunAllowed : Land.Allows retried 0 := by
  refine ⟨Witness.allowed.1,Witness.allowed.2.1,(exactDecision _ _ _ _).mpr ⟨?_,?_⟩⟩
  · intro c member
    have eq : c = Witness.check 0 := List.mem_singleton.mp member
    subst c
    exact ⟨rerun 0,.tail _ (.tail _ (.head _)),fresh _ (.inl rfl)⟩
  · intro c member
    have eq : c = Witness.check 1 := List.mem_singleton.mp member
    subst c
    exact ⟨rerun 1,.tail _ (.tail _ (.tail _ (.head _))),fresh _ (.inr rfl)⟩

theorem laterLanding (digest : PackCatalog.Digest) :
    ServiceExample.H (Service.tip ServiceExample.ready 1 7 1) ∧
    VerifiedCut.qualifying [undo,.barrier] retried 0 ∧
    VerifiedCut.stored (VerifiedCut.table digest) 1 ServiceExample.ready Witness.children 1 ∧
    VerifiedCut.stored (VerifiedCut.table digest) 1 ServiceExample.ready Witness.children 0 := by
  have now : Service.Current id ServiceExample.ready retried 7 0 := ⟨rfl,rfl,rfl,rfl⟩
  have cut := VerifiedCut.landing ServiceExample.submitted now rerunAllowed
    (VerifiedCut.model digest) (log := [undo,.barrier]) ⟨rfl,rfl⟩
  exact ⟨cut.1,cut.2.1,cut.2.2.1,cut.2.2.2.1⟩

#print axioms complete
#print axioms staleScan
#print axioms drain
#print axioms barrier
#print axioms recovery
#print axioms historicalClaim
#print axioms allocated
#print axioms staleReceipt
#print axioms bannedSigner
#print axioms oneRecord
#print axioms oldCut
#print axioms signerLost
#print axioms fresh
#print axioms rerunAllowed
#print axioms laterLanding
end Wvn.RecoveryCut
