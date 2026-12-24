import Queue
import FailureSet
import QueueJournal
import DeliveryExample
/- §§3.3, 6.3 and 7.2. The bisection observation has no authority to
   evict. Read the actual projected BranchTip and queued head again.
   The signed request decoder and the classification of an execution
   failure as deterministic are trusted inputs. -/
namespace Wvn.FailureDecision
open JournalProjection Queue

-- Diagnostics is an opaque authenticated payload. Exit code, cleanup,
-- output and log identity are carried by the settlement outcome.
structure Payload where
  fields : FailureSet.Fields
  diagnostics : Nat

structure Policy where
  check : Nat
  retries : Nat
  config : Nat
  decode : Nat → Option (Nat × Nat × Nat × Nat × Nat)
  issued : Nat → Option QueueAdmission.Key
  signed : JobBinding.Settlement → Payload → Prop
  deterministic : JobBinding.Settlement → Prop

structure Execution where
  request : JobBinding.Request
  settlement : JobBinding.Settlement
  base : Nat
  payload : Payload

def observe (x : Execution) : Trial :=
  ⟨x.settlement.attempt,x.request.checkId,x.base,x.request.binding.root,.signedFailure⟩

def verified (p : Policy) (repo : Nat) (x : Execution) :=
  x.request.kind = .check ∧ x.request.binding.repo = repo ∧
  p.signed x.settlement x.payload ∧ JobBinding.boundTo x.request x.settlement ∧
  p.decode x.request.requestHash =
    some (repo,p.config,x.request.checkId,x.base,x.request.binding.root) ∧
  p.deterministic x.settlement ∧
  ∃ code log, code ≠ 0 ∧ x.settlement.outcome = .failed code log true true

structure Decision where
  branch : Branch
  change : Nat
  expectedHead : Nat
  admission : Nat
  predecessor : Nat
  candidate : Nat
  lower : Nat
  prefixLanding : Option Nat
  policy : Policy
  reports : List Execution

def key (d : Decision) : QueueAdmission.Key :=
  ⟨d.branch.1,d.branch.2,d.change,d.admission,d.expectedHead⟩

structure Snapshot where
  db : State
  head : Nat → Nat → Option Nat
  entry : Branch → Nat → Option QueueAdmission.Key
  tree : Nat → Nat → Nat
  candidateTree : Nat → Nat → Nat → Nat → Option Nat
  currentPolicy : Branch → Policy
  freshPass : Branch → Nat → Prop
  status : QueueState
  parent : Nat → Nat → Prop

def source (s : Snapshot) (d : Decision) :=
  match d.prefixLanding with
  | none => d.lower = 0 ∧ s.freshPass d.branch d.predecessor
  | some id => 0 < d.lower ∧ ∃ c ∈ s.db.commits, c.branch = d.branch ∧
    c.final = d.predecessor ∧ c.id = id ∧ c.revisions.length = d.lower

def target (s : Snapshot) (d : Decision) : FailureSet.Target :=
  ⟨key d,d.predecessor,d.policy.check,d.policy.config,s.tree d.branch.1 d.predecessor,
    d.candidate,d.policy.retries⟩

def ready (s : Snapshot) (d : Decision) :=
  s.db.tips d.branch = some d.predecessor ∧ s.head d.branch.1 d.change = some d.expectedHead ∧
  s.candidateTree d.branch.1 d.change d.expectedHead d.predecessor = some d.candidate ∧
  s.currentPolicy d.branch = d.policy ∧ source s d

def current (s : Snapshot) (d : Decision) :=
  ready s d ∧
  (∀ x ∈ d.reports, x.payload.fields = FailureSet.bind (target s d) x.settlement.attempt) ∧
  s.entry d.branch d.change = some (key d) ∧ QueueAdmission.Valid d.admission ∧
  ∀ x ∈ d.reports, d.policy.issued x.request.requestHash = some (key d)

def failures (s : Snapshot) (d : Decision) :=
  Confirmation (fun t => ∃ x ∈ d.reports, observe x = t ∧ verified d.policy d.branch.1 x)
    d.policy.check (s.tree d.branch.1 d.predecessor)
    d.candidate d.lower d.policy.retries .pass (d.reports.map observe)

open Classical in
noncomputable def update (s : Snapshot) (d : Decision) : QueueState :=
  if current s d ∧ (∀ x ∈ d.reports, verified d.policy d.branch.1 x) ∧ failures s d
    then evict s.status s.parent d.change else s.status

variable {s : Snapshot} {d : Decision} {x : Execution} {w : Window.Request}

theorem confirmed (waiting : s.status d.change = .queued) :
    update s d d.change = .needsRepair ↔
    current s d ∧ (∀ x ∈ d.reports, verified d.policy d.branch.1 x) ∧ failures s d := by
  unfold update
  split <;> simp_all [repair]

theorem staleTip (different : s.db.tips d.branch ≠ some d.predecessor) :
    update s d = s.status := by simp [update,current,ready,different]

theorem changedHead (different : s.head d.branch.1 d.change ≠ some d.expectedHead) :
    update s d = s.status := by simp [update,current,ready,different]

-- A correctly signed failure may arrive after the parent has already
-- left the queue. Its children can still be queued after it landed.
theorem lateReport (gone : s.status d.change ≠ .queued) :
    update s d = s.status := by
  simp [update,noLongerQueued gone]

theorem changeRequiresQueue (effect : update s d ≠ s.status) :
    s.status d.change = .queued ∧ update s d d.change = .needsRepair := by
  have waiting : s.status d.change = .queued := Classical.byContradiction fun gone =>
    effect (lateReport gone)
  refine ⟨waiting,(confirmed waiting).mpr ?_⟩
  unfold update at effect
  split at effect
  · assumption
  · contradiction

theorem onlyParent (changed : s.status i ≠ .needsRepair) (next : update s d i = .needsRepair) :
    i = d.change := by
  by_cases same : i = d.change
  · exact same
  obtain ⟨waiting,removed⟩ := changeRequiresQueue (s := s) (d := d)
    (fun eq => changed (eq ▸ next))
  rw [update,if_pos ((confirmed waiting).mp removed)] at next
  by_cases queued : s.status i = .queued
  · by_cases linked : Graph.Reach s.parent i d.change
    · rw [stack waiting queued same linked] at next
      contradiction
    · rw [unaffected linked] at next
      exact False.elim (changed next)
  · simp [evict,queued,changed] at next

theorem prefixSource (admitted : Window.Admitted before v w) (record : Window.Record w c)
    (effect : LandingFrame.Applied before s.db c) (same : d.branch = (w.repo,w.branch))
    (base : d.predecessor = w.last) (count : d.lower = w.items.length)
    (won : d.prefixLanding = some w.landingId) :
    source s d ∧ s.db.tips d.branch = some d.predecessor := by
  unfold source
  rw [won,same,base,count]
  exact ⟨⟨admitted.nonempty,c,effect.committed,record.target,record.tip,record.id,
    by simp [record.rows]⟩,by rw [← record.target,effect.tip,record.tip]⟩

theorem baseChecked (yes : current s d) (zero : d.lower = 0) :
    s.freshPass d.branch d.predecessor := by
  have prior := yes.1.2.2.2.2
  unfold source at prior
  cases h : d.prefixLanding <;> simp [h,zero] at prior
  exact prior

theorem attributed (waiting : s.status d.change = .queued)
    (removed : update s d d.change = .needsRepair) (hit : x ∈ d.reports) :
    let q := x.request
    let report := x.settlement
    let expected := s.tree d.branch.1 d.predecessor
    s.db.tips d.branch = some d.predecessor ∧
    d.reports.length = d.policy.retries+1 ∧
    d.policy.signed report x.payload ∧ JobBinding.boundTo q report ∧ d.policy.deterministic report ∧
    d.policy.decode q.requestHash = some (d.branch.1,d.policy.config,d.policy.check,expected,d.candidate) ∧
    ∃ code log, code ≠ 0 ∧ report.outcome = .failed code log true true := by
  obtain ⟨live,auth,confirmed⟩ := (confirmed waiting).mp removed
  obtain ⟨_,_,signed,bound,decoded,failure,outcome⟩ := auth x hit
  obtain ⟨_,check,base,root,_⟩ := confirmed.exact (observe x) (List.mem_map_of_mem hit)
  simp only [observe] at check base root
  rw [check,base,root] at decoded
  exact ⟨live.1.1,by simpa using confirmed.exhausted,signed,bound,failure,decoded,outcome⟩

theorem atomicStack (waiting : s.status d.change = .queued)
    (removed : update s d d.change = .needsRepair) :
    (∀ i, s.status i = .queued → i ≠ d.change → Graph.Reach s.parent i d.change →
        update s d i = .approved true) ∧
    (∀ i, ¬Graph.Reach s.parent i d.change → update s d i = s.status i) := by
  have accepted := (confirmed waiting).mp removed
  rw [update,if_pos accepted]
  exact ⟨fun _ h ne dep => stack waiting h ne dep,fun _ no => unaffected no⟩

theorem fewer (ids : List Nat) (member : d.change ∈ ids)
    (waiting : s.status d.change = .queued) (removed : update s d d.change = .needsRepair) :
    (ids.filter (fun i => decide (update s d i = .queued))).length <
      (ids.filter (fun i => decide (s.status i = .queued))).length := by
  let before := fun i => decide (s.status i = .queued)
  let after := fun i => decide (update s d i = .queued)
  have noNew (i : Nat) (remain : after i = true) : before i = true := by
    simp [before,after] at *
    apply Classical.byContradiction
    intro changed
    rw [update,if_pos ((confirmed waiting).mp removed)] at remain
    simp [evict,changed] at remain
  have included : (ids.filter after).Sublist (ids.filter before) :=
    by
      have stable : (ids.filter before).filter after = ids.filter after := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro i _
        cases h : after i
        · simp
        · simp [noNew i h]
      exact stable ▸ (List.filter_sublist (p := after) (l := ids.filter before))
  refine Nat.lt_of_le_of_ne included.length_le ?_
  intro same
  have equality := included.eq_of_length same
  have pre : d.change ∈ ids.filter before := by simp [before,member,waiting]
  rw [← equality] at pre
  simp [after,removed] at pre

-- The two-Change committed window in WindowExample supplies the new
-- predecessor. Two matched attempts then fail on Change 3. Changes 4
-- and 5 are the child and grandchild. The signed observations here
-- are symbolic, as in the passing settlement example.
def run (n : Nat) : Execution :=
  ⟨{DeliveryExample.job with kind := .check, key := (99,n),requestHash := 120, binding := {Witness.bind with root := 3,scope := 3,baseScope := some 1}},
   ⟨.check,1,99,n,0,120,12,.failed 1 551 true true⟩,1,⟨⟨⟨1,4,3,7,3⟩,1,11,17,n⟩,552⟩⟩

def policy : Policy where
  check := 11
  retries := 1
  config := 17
  decode h := if h = 120 then some (1,17,11,1,3) else none
  issued h := if h = 120 then some ⟨1,4,3,7,3⟩ else none
  signed report payload :=
    (report,payload) = ((run 1).settlement,(run 1).payload) ∨
    (report,payload) = ((run 2).settlement,(run 2).payload)
  deterministic report := report.outcome = .failed 1 551 true true

def fault : Decision := ⟨(1,4),3,3,7,1,3,2,some 5,policy,[run 1,run 2]⟩

noncomputable def snapshot : Snapshot where
  db := DeliveryExample.landed
  head _ id := some id
  entry b id := some ⟨b.1,b.2,id,id+4,id⟩
  tree _ rev := rev
  candidateTree r c h rev := if (r,c,h,rev) = (1,3,3,1) then some 3 else none
  currentPolicy _ := policy
  freshPass _ _ := False
  status i := if i < 3 then .landed else .queued
  parent i p := (i,p) = (4,3) ∨ (i,p) = (5,4)

theorem signedAttempt (n : Nat) (one : n = 1 ∨ n = 2) : verified policy 1 (run n) := by
  refine ⟨rfl,rfl,?_,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,1,551,by decide,rfl⟩
  rcases one with rfl|rfl
  · exact .inl rfl
  · exact .inr rfl

theorem confirmedExample : update snapshot fault 3 = .needsRepair := by
  apply (confirmed (s := snapshot) (d := fault) rfl).mpr
  obtain ⟨_,tip,commit,_⟩ := WindowExample.projected
  refine ⟨⟨⟨tip,rfl,rfl,rfl,?_⟩,?_,rfl,by decide,?_⟩,?_,?_⟩
  · exact ⟨by decide,WindowExample.commit,commit,rfl,rfl,rfl,rfl⟩
  · intro x member
    simp [fault] at member
    rcases member with rfl|rfl <;> rfl
  · intro x member
    simp [fault] at member
    rcases member with rfl|rfl <;> rfl
  · intro x member
    simp [fault] at member
    rcases member with rfl|rfl
    · exact signedAttempt 1 (.inl rfl)
    · exact signedAttempt 2 (.inr rfl)
  · refine ⟨by decide,rfl,?_,?_⟩
    · change ([1,2] : List Nat).Nodup
      decide
    · intro t h
      simp [fault] at h
      rcases h with rfl|rfl
      · exact ⟨⟨run 1,.head _,rfl,signedAttempt 1 (.inl rfl)⟩,rfl,rfl,rfl,rfl⟩
      · exact ⟨⟨run 2,.tail _ (.head _),rfl,signedAttempt 2 (.inr rfl)⟩,rfl,rfl,rfl,rfl⟩

theorem stackExample : update snapshot fault 4 = .approved true ∧
    update snapshot fault 5 = .approved true ∧
    update snapshot fault 1 = .landed := by
  obtain ⟨desc,_⟩ := atomicStack (s := snapshot) (d := fault) rfl confirmedExample
  refine ⟨desc 4 rfl (by decide) (.edge .root (.inl rfl)),?_,?_⟩
  · exact desc 5 rfl (by decide) (.edge (.edge .root (.inr rfl)) (.inl rfl))
  · have done : snapshot.status 1 = .landed := rfl
    unfold update
    split
    · simp [evict,done]
    · exact done

-- Admission, head and signed attempts are part of the only update
-- rule. A stale report cannot touch either the parent or the stack.
theorem requeued (other : s.entry d.branch d.change ≠ some (key d)) :
    update s d = s.status := by simp [update,current,other]

theorem sameAdmission (changed : update s d ≠ s.status) :
    s.entry d.branch d.change = some (key d) ∧ QueueAdmission.Valid d.admission ∧
    ∀ x ∈ d.reports, d.policy.issued x.request.requestHash = some (key d) := by
  obtain ⟨queued,failed⟩ := changeRequiresQueue changed
  exact ((confirmed queued).mp failed).1.2.2

theorem lateNoEffect (hit : x ∈ d.reports)
    (stale : d.policy.issued x.request.requestHash ≠ some (key d)) :
    update s d = s.status := by
  exact Classical.byContradiction fun changed => stale ((sameAdmission changed).2.2 _ hit)

theorem corresponds (changed : update s d ≠ s.status) :
    QueueAdmission.matchesLive (s.entry d.branch d.change) (key d)
      (d.reports.map (fun x => (d.policy.issued x.request.requestHash).getD (key d))) = true := by
  obtain ⟨live,small,all⟩ := sameAdmission changed
  obtain ⟨queued,failed⟩ := changeRequiresQueue changed
  have enough := ((confirmed queued).mp failed).2.2.exhausted
  refine QueueAdmission.exact.mpr ⟨live,small,?_,?_⟩
  · intro empty
    have := congrArg List.length empty
    simp only [List.length_map,List.length_nil] at this enough
    omega
  · intro k mem
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
    simp [all x hit]

noncomputable def readmitted : Snapshot :=
  {snapshot with entry := fun b i => some ⟨b.1,b.2,i,8,i⟩}

theorem sameHeadExample :
    readmitted.status 3 = .queued ∧ readmitted.head 1 3 = some 3 ∧
    update snapshot fault 3 = .needsRepair ∧
    update readmitted fault = readmitted.status ∧
    update readmitted {fault with admission := 8} = readmitted.status := by
  refine ⟨rfl,rfl,confirmedExample,requeued ?_,lateNoEffect (x := run 1) (.head _) ?_⟩
  · change some (QueueAdmission.Key.mk 1 4 3 8 3) ≠ some ⟨1,4,3,7,3⟩
    decide
  · change some (QueueAdmission.Key.mk 1 4 3 7 3) ≠ some ⟨1,4,3,8,3⟩
    decide

-- The executable decision takes a finite projection. The true bit
-- means that the enrolled Runner, request, outcome, issued admission
-- and deterministic failure have all been verified for that attempt.
open Classical in
noncomputable def row (d : Decision) (x : Execution) : FailureSet.Row :=
  ⟨x.payload.fields,x.settlement.attempt,x.request.checkId,x.base,x.request.binding.root,
   decide (verified d.policy d.branch.1 x ∧ d.policy.issued x.request.requestHash = some (key d))⟩

theorem rowOK :
    (row d x).verified = true ↔
    verified d.policy d.branch.1 x ∧ d.policy.issued x.request.requestHash = some (key d) := by
  classical
  simp [row]

theorem compiled (waiting : s.status d.change = .queued) :
    update s d d.change = .needsRepair ↔ ready s d ∧
    FailureSet.accept (s.entry d.branch d.change) (target s d) (d.reports.map (row d)) = true := by
  rw [confirmed waiting,FailureSet.exact]
  constructor
  · rintro ⟨⟨ok,signed,entry,valid,issued⟩,auth,fail⟩
    refine ⟨ok,entry,valid,by simpa [target] using fail.exhausted,?_,?_⟩
    · simpa [row,observe,Function.comp_def] using fail.distinct
    · intro r mem
      obtain ⟨y,hit,rfl⟩ := List.mem_map.mp mem
      obtain ⟨_,check,base,root,_⟩ := fail.exact (observe y) (List.mem_map_of_mem hit)
      exact ⟨signed y hit,check,base,root,rowOK.mpr ⟨auth y hit,issued y hit⟩⟩
  · rintro ⟨ok,entry,valid,len,distinct,accepted⟩
    have proof (x) (hit : x ∈ d.reports) := accepted (row d x) (List.mem_map_of_mem hit)
    have auth (x) (hit : x ∈ d.reports) := rowOK.mp (proof x hit).2.2.2.2
    refine ⟨⟨ok,fun y h => (proof y h).1,entry,valid,fun y h => (auth y h).2⟩,
      fun y h => (auth y h).1,fun _ => rfl,by simpa [target] using len,?_,?_⟩
    · simpa [row,observe,Function.comp_def] using distinct
    · intro t h
      obtain ⟨x,hit,rfl⟩ := List.mem_map.mp h
      obtain ⟨_,check,base,root,_⟩ := proof x hit
      exact ⟨⟨x,hit,rfl,(auth x hit).1⟩,check,base,root,rfl⟩

theorem signedFields (effect : update s d ≠ s.status) (hit : x ∈ d.reports) :
    d.policy.signed x.settlement x.payload ∧
    x.payload.fields = ⟨key d,d.predecessor,d.policy.check,d.policy.config,x.settlement.attempt⟩ := by
  obtain ⟨queued,failed⟩ := changeRequiresQueue effect
  obtain ⟨live,v,_⟩ := (confirmed queued).mp failed
  exact ⟨(v x hit).2.2.1, live.2.1 x hit⟩

theorem differentFields (hit : x ∈ d.reports)
    (diff : x.payload.fields ≠ FailureSet.bind (target s d) x.settlement.attempt) :
    update s d = s.status :=
  Classical.byContradiction fun change => diff (signedFields change hit).2

theorem oldAfterRestore {old new : QueueJournal.Row}
    (cut : QueueJournal.replay repo Coordination.initial xs = some counter)
    (logged : old ∈ xs) (replay : QueueJournal.replay repo counter ys = some recovered)
    (admit : QueueJournal.applyRow repo recovered new = some post)
    (hit : x ∈ d.reports) (was : x.payload.fields.entry.admission = old.value)
    (now : d.admission = new.value) :
    update s d = s.status := by
  apply differentFields hit
  intro same
  have eq := congrArg (fun f => f.entry.admission) same
  change x.payload.fields.entry.admission = d.admission at eq
  have later := (QueueJournal.laterAdmission cut logged replay admit).1
  omega

#print axioms confirmed
#print axioms staleTip
#print axioms changedHead
#print axioms lateReport
#print axioms changeRequiresQueue
#print axioms onlyParent
#print axioms prefixSource
#print axioms baseChecked
#print axioms attributed
#print axioms atomicStack
#print axioms fewer
#print axioms signedAttempt
#print axioms confirmedExample
#print axioms stackExample
#print axioms requeued
#print axioms sameAdmission
#print axioms lateNoEffect
#print axioms corresponds
#print axioms sameHeadExample
#print axioms rowOK
#print axioms compiled
#print axioms signedFields
#print axioms differentFields
#print axioms oldAfterRestore
end Wvn.FailureDecision
