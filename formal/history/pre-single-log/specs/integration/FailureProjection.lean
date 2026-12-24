import FailureDecision
import QueueDependencies
/- §7.2. Emit a single ordered list of changes for the atomic update.
   A stale decision is a successful empty list. Invalid queue data
   in an otherwise authorized update is a projection error. -/
namespace Wvn.FailureProjection
open FailureDecision Queue QueueDependencies

structure Event where
  id : Nat
  repair : Bool
  deriving DecidableEq

def events (live : Option QueueAdmission.Key) (t : FailureSet.Target)
    (reports : List FailureSet.Row) (logs : List Owner) (entries : List Entry) :
    Option (List Event) :=
  if FailureSet.accept live t reports then
    if t.entry.change ∈ entries.map Entry.change then do
      let blocked ← cascade logs entries t.entry.change
      return blocked.reverse.map fun i => ⟨i,decide (i = t.entry.change)⟩
    else none
  else some []

theorem ignored (stale : FailureSet.accept live t reports = false) :
    events live t reports logs entries = some [] := by simp [events,stale]

theorem exact (done : events live t reports logs entries = some mutations)
    (ok : FailureSet.accept live t reports = true) :
    ∀ x, x ∈ mutations ↔ x.id ∈ entries.map Entry.change ∧
      Graph.Reach (dependency logs entries) x.id t.entry.change ∧
      x.repair = decide (x.id = t.entry.change) := by
  rw [events,if_pos ok] at done
  split at done
  · obtain ⟨blocked,computed,published⟩ := Option.bind_eq_some_iff.mp done
    cases published
    intro x
    constructor
    · intro hit
      obtain ⟨i,inside,rfl⟩ := List.mem_map.mp hit
      obtain ⟨stored,reach⟩ := (QueueDependencies.exact computed i).mp (List.mem_reverse.mp inside)
      exact ⟨stored,reach,rfl⟩
    · rintro ⟨inside,path,repair⟩
      exact List.mem_map.mpr ⟨x.id,List.mem_reverse.mpr ((QueueDependencies.exact computed _).mpr
        ⟨inside,path⟩),by rw [← repair]⟩
  · contradiction

theorem once (done : events live t reports logs entries = some mutations) :
    (mutations.map Event.id).Nodup := by
  unfold events at done
  split at done
  · split at done
    · obtain ⟨blocked,computed,published⟩ := Option.bind_eq_some_iff.mp done
      cases published
      simp [Function.comp_def]
      exact List.pairwise_reverse.mpr ((QueueDependencies.distinct computed).imp (fun h => Ne.symm h))
    · contradiction
  · cases done
    simp

structure Linked (s : Snapshot) (logs : List Owner) (entries : List Entry) : Prop where
  parent : s.parent = dependency logs entries
  queue : ∀ i, i ∈ entries.map Entry.change ↔ s.status i = .queued

variable {s : Snapshot} {d : Decision}

open Classical in
noncomputable def emit (s : Snapshot) (d : Decision) (logs : List Owner) (entries : List Entry) :=
  if s.status d.change = .queued ∧ ready s d then
    events (s.entry d.branch d.change) (target s d) (d.reports.map (row d)) logs entries
  else some []

theorem noEvents (unchanged : update s d = s.status) : emit s d logs entries = some [] := by
  unfold emit
  split
  · rename_i h
    apply ignored
    apply Bool.eq_false_iff.mpr
    intro allowed
    have hit := (compiled h.1).mpr ⟨h.2,allowed⟩
    rw [unchanged,h.1] at hit
    contradiction
  · rfl

theorem actual (effect : update s d ≠ s.status) (linked : Linked s logs entries)
    (done : emit s d logs entries = some mutations) :
    (⟨d.change,true⟩ : Event) ∈ mutations ∧
    (∀ x ∈ mutations, update s d x.id = if x.repair then .needsRepair else .approved true) ∧
    ∀ i, i ∈ mutations.map Event.id ↔ update s d i ≠ s.status i := by
  obtain ⟨waiting,failed⟩ := changeRequiresQueue effect
  have ok := ((compiled waiting).mp failed).2
  rw [emit,if_pos ⟨waiting,((compiled waiting).mp failed).1⟩] at done
  have changes := exact done ok
  have head : Event.mk d.change true ∈ mutations :=
    (changes _).mpr ⟨(linked.queue _).mpr waiting,.root,by simp [target,key]⟩
  obtain ⟨stackChange,unchanged⟩ := atomicStack waiting failed
  have all (x) (hit : x ∈ mutations) :
      s.status x.id = .queued ∧ update s d x.id = if x.repair then .needsRepair else .approved true := by
    obtain ⟨mem,path,tag⟩ := (changes _).mp hit
    have queued := (linked.queue _).mp mem
    change x.repair = decide (x.id = d.change) at tag
    refine ⟨queued,?_⟩
    by_cases same : x.id = d.change
    · simp [tag,same,failed]
    · have h := stackChange _ queued same (by rw [linked.parent]; exact path)
      simp [tag,same,h]
  refine ⟨head,fun x hit => (all x hit).2,?_⟩
  intro i
  constructor
  · intro mem
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨queued,after⟩ := all x hit
    simp [queued,after]
    split <;> simp
  · intro changed
    have queued : s.status i = .queued := by
      apply Classical.byContradiction
      intro other
      rw [update,if_pos ((confirmed waiting).mp failed)] at changed
      simp [evict,other] at changed
    have path : Graph.Reach s.parent i d.change :=
      Classical.byContradiction fun no => changed (unchanged i no)
    rw [linked.parent] at path
    exact List.mem_map.mpr ⟨⟨i,decide (i = d.change)⟩,(changes _).mpr
      ⟨(linked.queue i).mpr queued,path,rfl⟩,rfl⟩

theorem total (linked : Linked s logs entries) (ordered : QueueDependencies.ready logs [] entries = true) :
    ∃ changes, emit s d logs entries = some changes ∧ (changes.map Event.id).Nodup ∧
      (changes = [] ↔ update s d = s.status) ∧
      ∀ i, i ∈ changes.map Event.id ↔ update s d i ≠ s.status i := by
  by_cases same : update s d = s.status
  · exact ⟨[],noEvents same,by simp,by simp [same],by simp [same]⟩
  obtain ⟨queued,failed⟩ := changeRequiresQueue same
  obtain ⟨currentBase,accepted⟩ := (compiled queued).mp failed
  have hold := (linked.queue _).mpr queued
  have tip : (target s d).entry.change ∈ entries.map Entry.change := hold
  have result : ∃ changes, emit s d logs entries = some changes ∧ (changes.map Event.id).Nodup := by
    rw [emit,if_pos ⟨queued,currentBase⟩]
    have defined : ∃ out, events (s.entry d.branch d.change) (target s d)
        (d.reports.map (row d)) logs entries = some out := by
      rw [events,if_pos accepted,if_pos tip,cascade,if_pos ordered]
      exact ⟨_,rfl⟩
    obtain ⟨out,h⟩ := defined
    exact ⟨out,h,once h⟩
  obtain ⟨updates,ok,unique⟩ := result
  obtain ⟨parent,_,all⟩ := actual same linked ok
  have changed : updates ≠ [] := fun nil => by simp [nil] at parent
  exact ⟨updates,ok,unique,by simp [changed,same],all⟩

theorem witnesses :
    let logs := [Owner.mk 3 30 false,Owner.mk 4 40 false]
    let entries := [Entry.mk 3 20 none,Entry.mk 4 30 (some 3),Entry.mk 5 40 (some 4)]
    let t := FailureSet.Target.mk ⟨1,4,3,7,30⟩ 80 11 17 81 31 1
    let reports := [1,2].map fun i =>
      FailureSet.Row.mk (FailureSet.bind t i) i 11 81 31 true
    events (some t.entry) t reports logs entries = some [⟨3,true⟩,⟨4,false⟩,⟨5,false⟩] ∧
    events (some {t.entry with admission := 8}) t reports logs entries = some [] ∧
    events (some t.entry) t reports logs entries.reverse = none := by decide

#print axioms ignored
#print axioms exact
#print axioms once
#print axioms noEvents
#print axioms actual
#print axioms total
#print axioms witnesses
end Wvn.FailureProjection
