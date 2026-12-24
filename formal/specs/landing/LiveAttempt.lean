import QueueBinding
import QueueBook
import ConfiguredCheck

/- PS-MUT-QUE-01. A proposed eviction at one decision cut. The inputs
   are a branch's tag 16 history without intervening landings, a complete
   set of potentially reusable passes, the current merged Tree and policy,
   the post-Pass period floor and the authenticated failure witnesses.
   Computing that projection and proving progress are distinct obligations. -/
namespace Wvn.LiveAttempt
open WireCbor (Data)
open QueueEvidence (Key Target Witness admission)
open QueueBinding (Attempt)
open ConfiguredCheck (Decision claims)
open QueueBook (State)
open EvidenceClosure (Reader opened)
open SignatureBinding (Verify)
open ReceiptRule (Policy Spec)
open ReceiptCut (Entry)

structure Proposal where
  live : Target
  first : Nat
  cut : Nat
  history : List ByteArray
  event : ByteArray
  passes : List Entry
  attempts : List Attempt

def landingCheck (cfg : PolicyConfiguration.Config) (k : Key) : Bool :=
  (PolicyConfiguration.lookup cfg.branches k.branch).any fun branch =>
    match branch with
    | .array [_,_,_,_,_,_,_,_,_,.array ids,_] =>
      ids.any (fun x => decide (PolicyConfiguration.str x = some k.checkId))
    | _ => false

def retries (raw : ByteArray) : Option Nat := do
  let .array [_,_,_,_,_,_,_,_,_,_,.nat n] ← RecordCbor.decode raw | none
  return n

def material (r : Reader) (d : Decision) (t : Target) (p : Policy) (s : Spec) :=
  let now := d.snapshot
  let valid := fun root scope =>
    (ScopeMaterial.valid r ⟨root,p.key.spec,scope,!s.strict,d.trees⟩).isSome
  decide (d.repo = t.key.repo ∧ d.checkId = t.key.checkId ∧ p.key.spec = t.key.spec ∧
    now.candidate = t.merged ∧ now.scope = t.key.scope ∧
    ReceiptRule.base s now = t.key.base ∧ now.now < LogBounds.M-100000000) &&
    valid t.merged t.key.scope && t.key.base.all (valid now.base)

def setup (r : Reader) (d : Decision) (a : Proposal) : Option Nat := do
  let cfg ← PolicyConfiguration.read (← opened r d.policy 13)
  guard (PolicyConfiguration.linked cfg && landingCheck cfg a.live.key)
  let p ← PolicyConfiguration.policyAt r d.repo d.policy d.checkId
  let s ← ReceiptRule.configured r.hash p
  guard (material r d a.live p s)
  guard (a.attempts.all fun x => decide (x.report.entry.recorded ≤ d.snapshot.now ∧
    x.report.signer.platform = p.key.platform ∧ x.report.signer.assurance = p.key.assurance))
  retries p.specBytes

def veto (r : Reader) (v : Verify) (d : Decision) (es : List Entry) :=
  es.any fun e => (claims r v d e).isSome

def period (r : Reader) (v : Verify) (d : Decision) (a : Proposal) (n : Nat) :
    QueueOracle.Period :=
  ⟨a.live,a.first,a.cut,n,veto r v d a.passes,d.snapshot.live,a.event⟩

def ready (r : Reader) (v : Verify) (d : Decision) (a : Proposal) :=
  a.passes.all (fun e => decide (e.recorded ≤ d.snapshot.now) && (ReceiptCut.checked r v e).isSome) &&
    (setup r d a).any fun n => QueueBinding.accepts r v (period r v d a n) a.attempts

def replay (a : Proposal) :=
  LogReplay.replay (QueueBook.step a.live.key.repo a.live.key.branch) QueueBook.initial a.history

def evict (r : Reader) (v : Verify) (d : Decision) (a : Proposal) : Option State := do
  let k := a.live.key
  let s ← replay a
  let item ← QueueBook.find s.queue k.change
  guard (item.number = k.admission ∧ item.expected = k.expected)
  guard (ready r v d a)
  QueueBook.step k.repo k.branch s a.event

variable {v : Verify}

theorem admitted (ok : evict r v d a = some t) :
    ready r v d a = true ∧ ∃ s item, replay a = some s ∧
      QueueBook.find s.queue a.live.key.change = some item ∧
      item.number = a.live.key.admission ∧ item.expected = a.live.key.expected ∧
      QueueBook.step a.live.key.repo a.live.key.branch s a.event = some t := by
  simp [evict,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨s,start,x,hit,⟨num,rev⟩,yes,step⟩ := ok
  exact ⟨yes,s,x,start,hit,num,rev,step⟩

theorem configured (h : setup r d a = some n) :
    ∃ cfg p s, (opened r d.policy 13).bind PolicyConfiguration.read = some cfg ∧
      PolicyConfiguration.linked cfg = true ∧ landingCheck cfg a.live.key = true ∧
      PolicyConfiguration.policyAt r d.repo d.policy d.checkId = some p ∧
      ReceiptRule.configured r.hash p = some s ∧ material r d a.live p s = true ∧
      retries p.specBytes = some n := by
  simp [setup,guard,Option.bind_eq_some_iff] at h
  obtain ⟨bs,src,cfg,read,⟨refs,hit⟩,p,id,s,shape,ok,_,n⟩ := h
  exact ⟨_,_,_,by rw [src]; exact read,refs,hit,id,shape,ok,n⟩

theorem bound (ok : ready r v d a = true) :
    ∃ n, setup r d a = some n ∧ QueueBinding.accepts r v (period r v d a n) a.attempts = true :=
  by simpa only [Option.any_eq_true] using (Bool.and_eq_true_iff.mp ok).2

theorem periodProof (ok : evict r v d a = some t) :
    veto r v d a.passes = false ∧ ∃ n ws, setup r d a = some n ∧
      List.length ws = n+1 ∧ (ws.map Witness.settlement).Nodup ∧
      (ws.map fun x => x.target.attempt).Nodup ∧
      QueueOracle.evict a.live.key (ws.map Witness.settlement) a.event = true ∧
      ∀ w ∈ ws, w.target.key = a.live.key ∧ ∃ x ∈ a.attempts,
        a.first ≤ x.report.ordinal ∧ x.report.ordinal < a.cut ∧
        admission r v x.report.signer x.report.entry = some w ∧
        ∃ job, QueueBinding.matched r x = some job := by
  obtain ⟨n,cfg,accepted⟩ := bound (admitted ok).1
  obtain ⟨no,ws,count,ids,distinct,record,rows⟩ := QueueBinding.eviction accepted
  refine ⟨no,n,ws,cfg,count,ids,distinct,record,?_⟩
  intro w m
  obtain ⟨eq,x,mem,yes,h,lease⟩ := rows w m
  obtain ⟨_,lo,hi,_⟩ := QueueOracle.earlier yes
  exact ⟨eq,x,mem,lo,hi,h,lease⟩

theorem livePass (hit : e ∈ a.passes) (proof : claims r v d e = some (s,c)) :
    evict r v d a = none := by
  have yes : veto r v d a.passes = true :=
    List.any_eq_true.mpr ⟨e,hit,by simp [proof]⟩
  cases h : evict r v d a with
  | none => rfl
  | some t => exact False.elim (Bool.false_ne_true ((periodProof h).1.symm.trans yes))

theorem unreadable (hit : e ∈ a.passes) (bad : ReceiptCut.checked r v e = none) :
    evict r v d a = none := by
  cases h : evict r v d a with
  | none => rfl
  | some t =>
    have yes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (admitted h).1).1 e hit
    simp [bad] at yes

theorem matchStep (ok : QueueOracle.evict k ids raw = true)
    (step : QueueBook.step k.repo k.branch s raw = some t) :
    QueueBook.remove s k.change (some k.admission) = some t := by
  obtain ⟨e,bytes,shape,proof⟩ := QueueOracle.committed ok
  unfold QueueOracle.reason at proof
  split at proof
  · simp only [decide_eq_true_eq] at proof
    obtain ⟨rfl,rfl,rfl,rfl,_⟩ := proof
    simpa [QueueBook.step,bytes,shape,QueueBook.apply,QueueBook.callerOnly,guard] using step
  · contradiction

theorem removes (ok : evict r v d a = some t) :
    ∃ s, replay a = some s ∧
      QueueBook.remove s a.live.key.change (some a.live.key.admission) = some t := by
  obtain ⟨_,s,_,start,_,_,_,step⟩ := admitted ok
  obtain ⟨_,_,_,_,_,_,_,decision,_⟩ := periodProof ok
  exact ⟨s,start,matchStep decision step⟩

theorem atomic (ok : evict r v d a = some t) (cut : replay a = some s) :
    t.high = s.high ∧ t.repair = a.live.key.change::s.repair ∧
      t.withdrawn = s.withdrawn ∧
      t.queue = s.queue.filter (QueueBook.reserves a.live.key.change) ∧
      ∀ x ∈ s.queue, x.change ≠ a.live.key.change → x ∈ t.queue := by
  obtain ⟨b,pre,del⟩ := removes ok
  have eq := Option.some.inj (pre.symm.trans cut)
  subst b
  obtain ⟨withdrawn,repair,_⟩ := QueueBook.evicted del
  obtain ⟨high,queue⟩ := QueueBook.noShrink del
  exact ⟨high,repair,withdrawn,queue,fun _ m par => (QueueBook.exactlyOne del).mpr ⟨m,par⟩⟩

#print axioms admitted
#print axioms configured
#print axioms bound
#print axioms periodProof
#print axioms livePass
#print axioms unreadable
#print axioms matchStep
#print axioms removes
#print axioms atomic

end Wvn.LiveAttempt
