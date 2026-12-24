import AttemptLedger
import WireAtoms
import FailureProjection
import WireSettlement
import CheckDecision
/- Composition for sharded WIRE-SFR-01 / sharded MUT-QUE-03 / sharded PROJ-05.
   Relate the nine-field wire value to exact symbolic IDs. Integrity
   of the mapping, signer, issued JobOriginKey and Check execution is
   required at the import boundary. -/
namespace Wvn.AttemptProof
open AttemptLedger

structure Symbols where
  name : String → Nat
  digest : ByteArray → Nat
  names : ∀ a b, name a = name b → a = b
  digests : ∀ a b, digest a = digest b → a = b

def symbols : Symbols := ⟨WireAtoms.name,WireAtoms.octets,WireAtoms.names,WireAtoms.bytes⟩

def project (d : Symbols) (q : WireSettlement.Binding) : FailureSet.Fields :=
  ⟨⟨d.name q.repo,d.name q.branch,d.name q.change,q.admission,d.digest q.expected⟩,
    d.digest q.base,d.name q.check,d.digest q.digest,q.attempt⟩

theorem preserves (d : Symbols) : project d x = project d y ↔ x = y := by
  have n (a b) : d.name a = d.name b ↔ a = b := ⟨d.names _ _,congrArg _⟩
  have z (a b) : d.digest a = d.digest b ↔ a = b := ⟨d.digests _ _,congrArg _⟩
  cases x; cases y
  simp [project,n,z,and_assoc]

theorem concrete : project symbols x = project symbols y ↔ x = y := preserves symbols

def ingestSigned (verify : WireSettlement.Verify) (issued : WireSettlement.Origin)
    (symbols : Symbols) (q : WireSettlement.Binding) (wire : ByteArray)
    (key : Option QueueAdmission.Key) (t : FailureSet.Target) (tip : Nat)
    (baseOK reusable : Bool) (xs : Ledger) :=
  if WireSettlement.eligible verify q wire &&
      (WireSettlement.signed wire).any (fun row => decide (row.1.origin = issued)) then
    deliver key t tip baseOK reusable xs ⟨project symbols q,false⟩
  else (xs,false)

theorem signedEffect (changed :
    ingestSigned v o d q w k t tip b c xs ≠ (xs,false)) :
    WireSettlement.eligible v q w = true ∧
    (∃ r raw sig, WireSettlement.signed w = some (r,raw,sig) ∧ r.origin = o ∧
      r.binding = some q ∧ WireSettlement.Bound o q ∧ q.valid = true ∧ 0 < r.exitCode) ∧
    project d q = FailureSet.bind t q.attempt ∧ k = some t.entry ∧ tip = t.baseRev ∧
    b = true ∧ pass t xs = false ∧ c = false := by
  unfold ingestSigned at changed
  split at changed
  · rename_i h
    obtain ⟨eligible,matchKey⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨r,raw,sig,ok,qb,bound,valid,code⟩ := WireSettlement.boundKey eligible
    simp [ok] at matchKey
    subst o
    let x : Record := ⟨project d q,false⟩
    have current : ¬(k ≠ some t.entry ∨ tip ≠ t.baseRev ∨
        x.fields ≠ FailureSet.bind t x.fields.attempt) := fun h => changed (stale h)
    have veto : ¬(pass t xs = true ∨ c = true) :=
      fun h => changed (lateFailure (r := x) rfl h)
    have freshBase : b = true := by
      cases b
      · exact False.elim (changed (missingBase (r := x) rfl))
      · rfl
    simp [not_or] at current veto
    exact ⟨eligible,⟨r,raw,sig,ok,rfl,qb,bound,valid,code⟩,
      current.2.2,current.1,current.2.1,freshBase,veto⟩
  · exact False.elim (changed rfl)

theorem wrongField (issued : project d expected = FailureSet.bind t expected.attempt)
    (different : actual ≠ expected) (ok : WireSettlement.signed wire = some (r,a,s))
    (seen : r.binding = some actual) :
    project d actual ≠ FailureSet.bind t expected.attempt ∧
    ingestSigned v o d expected wire k t tip b c xs = (xs,false) := by
  rw [← issued]
  exact ⟨fun h => different ((preserves d).mp h),by
    simp [ingestSigned,WireSettlement.independent different ok seen]⟩

def emit (k : Option QueueAdmission.Key) (t : FailureSet.Target) (tip : Nat)
    (b c : Bool) (xs : Ledger) (r : Record)
    (owners : List QueueDependencies.Owner) (entries : List QueueDependencies.Entry) :=
  let (next,fire) := deliver k t tip b c xs r
  if fire then FailureProjection.events k t (select t next) owners entries else some []

theorem ignored (quiet : (deliver k t tip b c xs r).2 = false) :
    emit k t tip b c xs r logs queue = some [] := by simp [emit,quiet]

theorem atomic (unique : Unique xs) (fire : (deliver k t tip b c xs r).2 = true)
    (ordered : QueueDependencies.ready logs [] queue = true)
    (inQueue : t.entry.change ∈ queue.map QueueDependencies.Entry.change) :
    ∃ changes, emit k t tip b c xs r logs queue = some changes ∧
      (changes.map FailureProjection.Event.id).Nodup ∧
      ∀ x, x ∈ changes ↔ x.id ∈ queue.map QueueDependencies.Entry.change ∧
        Graph.Reach (QueueDependencies.dependency logs queue) x.id t.entry.change ∧
        x.repair = decide (x.id = t.entry.change) := by
  have yes : guarded k t tip b c (deliver k t tip b c xs r).1 = true := by
    unfold deliver at *
    split at fire <;> simp_all
  have accepted := ((compiled (AttemptLedger.unique unique)).mp yes).1
  unfold emit
  simp only [fire,if_true]
  have found : ∃ changes, FailureProjection.events k t (select t (deliver k t tip b c xs r).1)
      logs queue = some changes := by
    rw [FailureProjection.events,if_pos accepted,if_pos inQueue,QueueDependencies.cascade,
      if_pos ordered]
    exact ⟨_,rfl⟩
  obtain ⟨values,done⟩ := found
  exact ⟨values,done,FailureProjection.once done,FailureProjection.exact done accepted⟩

-- A previously dispatched Receipt can first become available after
-- dispatch of a new deterministic attempt. No queue admission ID enters
-- the eleven-condition reuse predicate. All inputs are aligned, including
-- the actual base, diff scope, configuration, policy and the signer cut.
def target : FailureSet.Target := ⟨⟨1,4,3,7,30⟩,80,11,17,81,31,1⟩
def policy : CheckDecision.Policy := ⟨⟨1,11,17,10,true⟩,true,true,true,some 1,some 5,[1],[6]⟩
def context : CheckDecision.Snapshot := ⟨31,81,100,12,13,1,[8],[],[policy.key]⟩
def receipt : CheckDecision.Row := ⟨policy.key,true,0,true,true,1,8,1,true,12,some 13,1,6,99,31⟩
def prior (i : Nat) : Record := ⟨FailureSet.bind target i,false⟩
def delivered := [prior 1,prior 2]
def current := some target.entry

theorem sameExecution :
    policy.key.repo = target.entry.repo ∧ policy.key.checkId = target.check ∧
    policy.key.spec = target.digest ∧ context.base = target.baseTree ∧
    context.candidate = target.candidate ∧
    CheckDecision.satisfied policy context [] = false ∧
    CheckDecision.window policy context [receipt] = true ∧
    CheckDecision.Eligible policy context receipt := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,CheckDecision.correct.mp (by decide)⟩

theorem simultaneous :
    Unique delivered ∧ pass target delivered = false ∧
    FailureSet.accept current target (select target delivered) = true ∧
    withoutReuse current target 80 true delivered = true ∧
    CheckDecision.satisfied policy context [receipt] = true ∧
    guarded current target 80 true (CheckDecision.satisfied policy context [receipt]) delivered =
      false := by decide

theorem incompleteGuard :
    ¬∃ evict : Bool, (evict = true ↔ withoutReuse current target 80 true delivered = true) ∧
      (CheckDecision.satisfied policy context [receipt] = true → evict = false) := by
  rintro ⟨evict,iff,veto⟩
  obtain ⟨_,_,_,literalOk,used,_⟩ := simultaneous
  exact Bool.false_ne_true ((veto used).symm.trans (iff.mpr literalOk))

-- A Receipt arriving between two failures vetoes the second write.
-- An independent Pass may still be stored.
theorem vetoPriority :
    deliver current target 80 true false [prior 1] (prior 2) = ([prior 2,prior 1],true) ∧
    deliver current target 80 true true [prior 1] (prior 2) = ([prior 1],false) ∧
    deliver current target 80 true false [prior 1] {prior 2 with passed := true} =
      ([{prior 2 with passed := true},prior 1],false) := by decide

#print axioms preserves
#print axioms concrete
#print axioms signedEffect
#print axioms wrongField
#print axioms ignored
#print axioms atomic
#print axioms sameExecution
#print axioms simultaneous
#print axioms incompleteGuard
#print axioms vetoPriority
end Wvn.AttemptProof
