import FrameSelectors

/- PS-MUT-00. Connect the reservation algebra to raw queue-affecting
   entries and arbitrary positions in a successfully admitted frame.
   The automatic landing credential reads survive all selector layers. -/
namespace Wvn.QueueSequence
open WireCbor (Data)
open FrameIndependence SlotAuthority FrameSelectors

def packet (r : String) (t : Nat) (args : List Data) : Data := .array [.text r,.nat t,.array args]

theorem selected (h : select s (packet r t args) = some a)
    (kind : t ∈ [10,11,16,17]) :
    ∃ b, repo s r t args = some b ∧
      (∀ k ∈ b.uses.reads, k ∈ a.uses.reads) ∧
      (∀ k ∈ b.uses.writes, k ∈ a.uses.writes) ∧
      ∀ k ∈ QueueKeys.autoReads s.admissions (packet r t args), k ∈ a.uses.reads := by
  cases known : LogSchemas.inspect (packet r t args) with
  | none => simp [select,core,known] at h
  | some j =>
    have id := (LogSchemas.entryIff.mp known).2.2.2.2
    subst j
    have low : 9 < t := by simp at kind; omega
    have not20 : t ≠ 20 := by simp at kind; omega
    have not21 : t ≠ 21 := by simp at kind; omega
    have plainSlot : LogSchemas.overrideClock (packet r t args) = false := by
      simp at kind
      rcases kind with rfl|rfl|rfl|rfl <;> rfl
    unfold select core at h
    rw [known] at h
    simp [packet] at plainSlot
    simp [packet,show t ≠ 0 by omega,show t ≠ 1 by omega,not20,not21,plainSlot,
      body,show ¬ t ≤ 8 by omega,show t ≠ 9 by omega,SequenceWire.readString,
      QueueKeys.project,Option.bind_eq_some_iff] at h
    obtain ⟨_,⟨step,read,rfl⟩,_,_,rfl⟩ := h
    refine ⟨step,read,?_,?_,?_⟩
    all_goals intro k m; simp [add,plain,packet] at m ⊢; simp [m]

theorem enter (ok : select s (packet r 16
    (.array [.nat 0,.array [n,.text b,.text c,rev,parent,g]]::tail)) = some a) :
    Key.repoQueueSeq r ∈ a.uses.writes := by
  obtain ⟨_,body,_,wr,_⟩ := selected ok (by simp)
  simp [repo,clientStep,WorkAccess.queue,Option.bind_eq_some_iff] at body
  obtain ⟨_,⟨_,_,rfl⟩,_,_,rfl⟩ := body
  exact wr _ (by simp [add,WorkAccess.enqueue,plain])

theorem edit (ok : select s (packet r 10 (.text c::d::x::y::z::u::v::.array ps::tail)) = some a) :
    Key.repoQueueSeq r ∈ a.uses.reads := by
  obtain ⟨_,body,rd,_⟩ := selected ok (by simp)
  change (JobAccess.packs (some r) ps).bind (fun keys => clientStep s r 10
    (.text c::d::x::y::z::u::v::.array ps::tail) (WorkAccess.edited s r c keys true)) = some _ at body
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp body
  simp [clientStep,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,rfl⟩ := hit
  exact rd _ (by simp [add,WorkAccess.edited,plain])

theorem lifecycle (ok : select s (packet r 11 (.text c::.nat act::tail)) = some a)
    (mutated : act = 1 ∨ act = 2) : Key.repoQueueSeq r ∈ a.uses.reads := by
  obtain ⟨_,body,rd,_⟩ := selected ok (by simp)
  rcases mutated with rfl|rfl
  · change clientStep s r 11 (.text c::.nat 1::tail) (WorkAccess.edited s r c [] true) = some _ at body
    simp [clientStep,Option.bind_eq_some_iff] at body
    obtain ⟨_,_,rfl⟩ := body
    exact rd _ (by simp [add,WorkAccess.edited,plain])
  · change clientStep s r 12 (.text c::.nat 2::tail)
      (WorkAccess.edited s r c [.repoApproval r c] true) = some _ at body
    simp [clientStep,Option.bind_eq_some_iff] at body
    obtain ⟨_,_,rfl⟩ := body
    exact rd _ (by simp [add,WorkAccess.edited,plain])

theorem pop (ok : select s (packet r 16
    (.array [.nat 1,.array [.text b,.text c]]::tail)) = some a) :
    Key.repoQueueSeq r ∈ a.uses.reads := by
  obtain ⟨_,body,rd,_⟩ := selected ok (by simp)
  simp [repo,clientStep,WorkAccess.queue,Option.bind_eq_some_iff] at body
  obtain ⟨_,_,rfl⟩ := body
  exact rd _ (by simp [add,plain])

theorem evict (ok : select s (packet r 16
    (.array [.nat 2,.array [.text b,.text c,n,why]]::tail)) = some a) :
    Key.repoQueueSeq r ∈ a.uses.reads := by
  obtain ⟨_,body,rd,_⟩ := selected ok (by simp)
  simp [repo,clientStep,WorkAccess.queue,Option.bind_eq_some_iff] at body
  obtain ⟨_,⟨_,_,rfl⟩,_,_,rfl⟩ := body
  exact rd _ (by simp [add,plain])

theorem land (ok : select s (packet r 17 (group::.array [name,.text b,tip,policyA,policyB,
    .array items,.array refs,.array others,paired,.array pins,votes,undo]::tail)) = some a) :
    Key.repoQueueSeq r ∈ a.uses.reads := by
  obtain ⟨_,body,rd,_⟩ := selected ok (by simp)
  simp [repo,clientStep,WorkAccess.landing,Option.bind_eq_some_iff] at body
  obtain ⟨_,⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩,_,_,rfl⟩ := body
  exact rd _ (by simp [add,plain])

theorem preserve (ok : select s (packet r 17 [group,win,actor,sponsor,token,req,.array [.nat 2,.array []]])
    = some a)
    (present : q ∈ QueueKeys.fromWindow s.admissions
      (packet r 17 [group,win,actor,sponsor,token,req,.array [.nat 2,.array []]]))
    (seen : k ∈ QueueKeys.reservations q) : k ∈ a.uses.reads := by
  obtain ⟨_,_,_,_,read⟩ := selected ok (by simp)
  exact read k (QueueKeys.reserved _ present _ seen rfl)

theorem ordered (ok : batch s (pre ++ e :: (between ++ f :: post)) = some steps) :
    ∃ a b, select s e = some a ∧ select s f = some b ∧ independent a.uses b.uses = true := by
  obtain ⟨seq,_,pw⟩ := independentAtCut ok
  simp [List.mapM_append,List.mapM_cons,Option.bind_eq_some_iff] at seq
  obtain ⟨_,_,_,⟨a,left,_,⟨_,_,_,⟨b,right,_,_,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := seq
  rw [List.map_append,List.pairwise_append] at pw
  have rest := pw.2.1
  rw [List.map_cons,List.pairwise_cons] at rest
  exact ⟨a,b,left,right,rest.1 b.uses (by simp)⟩

def orderedEither (s : Index) (e f : Data) :=
  ∃ pre middle post out, batch s (pre ++ e :: (middle ++ f :: post)) = some out ∨
    batch s (pre ++ f :: (middle ++ e :: post)) = some out

theorem clash (writes : ∀ a, select s e = some a → k ∈ a.uses.writes)
    (reads : ∀ b, select s f = some b → k ∈ b.uses.reads) :
    ¬orderedEither s e f := by
  rintro ⟨_,_,_,_,ok|ok⟩
  · obtain ⟨a,b,left,right,safe⟩ := ordered ok
    exact exclude (Bool.and_eq_true_iff.mp safe).1 (writes a left) (Or.inl (reads b right))
  · obtain ⟨b,a,left,right,safe⟩ := ordered ok
    exact exclude (Bool.and_eq_true_iff.mp safe).2 (writes a right) (Or.inl (reads b left))

theorem separated
    (sibling : ∀ a, select s f = some a → Key.repoQueueSeq r ∈ a.uses.reads) :
    ¬orderedEither s (packet r 16
      (.array [.nat 0,.array [n,.text b,.text c,rev,parent,g]]::tail)) f :=
  clash (fun _ ok => enter ok) sibling

theorem credentialFence {s : Index}
    (present : q ∈ QueueKeys.fromWindow s.admissions
      (packet r 17 [group,win,actor,sponsor,token,req,.array [.nat 2,.array []]]))
    (seen : k ∈ QueueKeys.reservations q)
    (remove : ∀ a, select s e = some a → k ∈ a.uses.writes) :
    ¬orderedEither s e (packet r 17 [group,win,actor,sponsor,token,req,.array [.nat 2,.array []]]) :=
  clash remove (fun _ ok => preserve ok present seen)

#print axioms clash
#print axioms separated
#print axioms credentialFence
#print axioms selected
#print axioms enter
#print axioms edit
#print axioms lifecycle
#print axioms pop
#print axioms evict
#print axioms land
#print axioms preserve
#print axioms ordered

end Wvn.QueueSequence
