import Reaper
/- §3.1. A durable per-key journal. Each physical transmission has a
   fresh attempt number. On ambiguous completion the journal may keep an
   attempt indefinitely. Even hidden transport retries need accounting,
   a provider drain guarantee or a distinct physical incarnation. -/
namespace Wvn.DeleteFence
open Physical

structure Journal where
  cell : Cell
  next : Nat
  due : Nat → Prop        -- durable before dispatch
  traveling : Nat → Prop  -- remote can still apply this request
  replied : Nat → Prop    -- local evidence of definitive completion

def idle (c : Cell) : Journal := ⟨c,0,fun _ => False,fun _ => False,fun _ => False⟩
def add (s : Nat → Prop) (i j : Nat) := s j ∨ j = i
def drop (s : Nat → Prop) (i j : Nat) := s j ∧ j ≠ i

def issue (j : Journal) : Journal :=
  {j with next := j.next+1, due := add j.due j.next, traveling := add j.traveling j.next}

def applyDelete (j : Journal) (i : Nat) : Journal :=
  {j with cell := {j.cell with bytes := False}, traveling := drop j.traveling i,
          replied := add j.replied i}

def record (j : Journal) (i : Nat) : Journal :=
  {j with due := drop j.due i, replied := drop j.replied i}

-- Rechecking an empty list and excluding further dispatch is one
-- serialized decision. A timeout alone cannot discharge an attempt.
inductive Action : Journal → Journal → Prop where
  | ordinary {j : Journal} (c : Cell) (start : ¬ j.cell.deleting)
      (move : Move j.cell c) (finish : ¬ c.deleting) : Action j {j with cell := c}
  | claim {j : Journal} (r : Reaper.Record) (same : j.cell = Reaper.cell r)
      (ok : Reaper.Eligible r) : Action j {j with cell := {j.cell with deleting := True}}
  | send {j : Journal} (held : j.cell.deleting) : Action j (issue j)
  | deliver {j : Journal} {i : Nat} (openIO : j.traveling i) : Action j (applyDelete j i)
  | confirm {j : Journal} {i : Nat} (proof : j.replied i) : Action j (record j i)
  | lose {j : Journal} : Action j {j with replied := fun _ => False}
  | releaseKey {j : Journal} (held : j.cell.deleting) (empty : ∀ i, ¬ j.due i) :
      Action j {j with cell := {j.cell with deleting := False}}

structure Linked (j : Journal) : Prop where
  bounds : ∀ i, j.due i → i < j.next
  fenced : ∀ i, j.due i → j.cell.deleting
  counted : ∀ i, j.traveling i → j.due i
  final : ∀ i, j.replied i → j.due i ∧ ¬ j.traveling i

variable {x y : Journal} {c : Cell}

theorem preservation (h : Linked x) (a : Action x y) :
    Linked y ∧ Move x.cell y.cell := by
  cases a with
  | ordinary c start move _ =>
    exact ⟨⟨h.bounds,fun i d => False.elim (start (h.fenced i d)),h.counted,h.final⟩,move⟩
  | claim r same ok =>
    refine ⟨⟨h.bounds,fun _ _ => True.intro,h.counted,h.final⟩,?_⟩
    change Move x.cell {x.cell with deleting := True}
    rw [same]
    exact Reaper.claim ok
  | send held =>
    refine ⟨⟨?_,fun _ _ => held,?_,?_⟩,.hold _⟩
    · rintro i (old | rfl)
      · exact Nat.lt_succ_of_lt (h.bounds i old)
      · exact Nat.lt_succ_self _
    · rintro i (old | eq)
      · exact .inl (h.counted i old)
      · exact .inr eq
    · intro i proof
      obtain ⟨d,done⟩ := h.final i proof
      exact ⟨.inl d,fun again => again.elim done (Nat.ne_of_lt (h.bounds i d))⟩
  | @deliver i openIO =>
    refine ⟨⟨h.bounds,h.fenced,fun k t => h.counted k t.1,?_⟩,
      .deleteIO (h.fenced i (h.counted i openIO))⟩
    rintro k (prev | rfl)
    · exact ⟨(h.final k prev).1,fun t => (h.final k prev).2 t.1⟩
    · exact ⟨h.counted k openIO,fun t => t.2 rfl⟩
  | @confirm i proof =>
    refine ⟨⟨fun k d => h.bounds k d.1,fun k d => h.fenced k d.1,?_,?_⟩,.hold _⟩
    · intro k t
      exact ⟨h.counted k t,fun eq => (h.final i proof).2 (eq ▸ t)⟩
    · intro k d
      obtain ⟨due,done⟩ := h.final k d.1
      exact ⟨⟨due,d.2⟩,done⟩
  | lose =>
    exact ⟨⟨h.bounds,h.fenced,h.counted,fun _ p => False.elim p⟩,.hold _⟩
  | releaseKey held empty =>
    exact ⟨⟨h.bounds,empty,h.counted,h.final⟩,.drained held⟩

inductive Trace (c : Cell) : Journal → Prop where
  | initial : Trace c (idle c)
  | next {x y : Journal} (h : Trace c x) (a : Action x y) : Trace c y

theorem refinement (start : Safe c) (history : Trace c x) : Linked x ∧ Safe x.cell := by
  induction history with
  | initial => exact ⟨by constructor <;> simp [idle],start⟩
  | next _ action prior =>
    obtain ⟨links,move⟩ := preservation prior.1 action
    exact ⟨links,preserved prior.2 move⟩

theorem noLateDelete (start : Safe c) (history : Trace c x) (i : Nat)
    (openIO : x.traveling i) : ¬ entitled x.cell ∧ ∀ owner, ¬ x.cell.pending owner := by
  obtain ⟨links,ok⟩ := refinement start history
  have deleting := links.fenced i (links.counted i openIO)
  exact ⟨fun owed => ok.excluded owed deleting,fun n pending => ok.reserved n pending deleting⟩

-- Start immediately after a valid claim. Both attempts are sent. The
-- second completes and its reply is recorded. Number zero can have been
-- applied with its reply lost, or still be on the way.
def claimed : Cell := ⟨True,False,False,fun _ => False,fun _ => False,True⟩
def twice := issue (issue (idle claimed))
def delayed := record (applyDelete twice 1) 1
def lost : Journal := {applyDelete delayed 0 with replied := fun _ => False}

theorem twoRuns : Trace claimed delayed ∧ Trace claimed lost := by
  have sendBoth : Trace claimed twice :=
    .next (.next .initial (.send True.intro)) (.send True.intro)
  have late : Trace claimed delayed :=
    .next (.next sendBoth (.deliver (i := 1) (.inr rfl))) (.confirm (.inr rfl))
  exact ⟨late,.next (.next late (.deliver (i := 0) ⟨.inl (.inr rfl),by decide⟩)) .lose⟩

-- The observable local state includes the whole journal and arbitrarily
-- many subsequent HEAD results. The remote queue is hidden.
def observe (j : Journal) (n : Nat) :=
  (j.next,j.due,j.replied,j.cell.deleting,List.replicate n j.cell.bytes)

theorem indistinguishable (n : Nat) :
    observe delayed n = observe lost n ∧ delayed.traveling 0 ∧ (∀ i, ¬ lost.traveling i) := by
  refine ⟨?_,⟨.inl (.inr rfl),by decide⟩,?_⟩
  · have eq : delayed.replied = lost.replied := by
      funext i
      simp [lost,delayed,twice,record,applyDelete,issue,idle,add,drop]
    simp only [observe,eq]
    rfl
  · simp [lost,delayed,twice,record,applyDelete,issue,idle,add,drop]

-- No decision rule using only this observation can allow the drained
-- run while ruling out every in-flight delete in the other run.
theorem cannotInferDrain (n : Nat)
    (permit : (Nat × (Nat → Prop) × (Nat → Prop) × Prop × List Prop) → Prop)
    (accepted : permit (observe lost n)) :
    permit (observe delayed n) ∧ delayed.traveling 0 :=
  ⟨(indistinguishable n).1.symm ▸ accepted,(indistinguishable n).2.1⟩

-- Under the modeled interface a lost completion is permanent. No sequence
-- of fresh retries can discharge its journal entry. This explicitly costs
-- liveness, even where no remote delete can actually arrive.
def Unresolved (j : Journal) (i : Nat) :=
  j.due i ∧ ¬ j.traveling i ∧ ¬ j.replied i

theorem stuck (h : Linked x) (a : Action x y) {i : Nat} (old : Unresolved x i) :
    Unresolved y i ∧ y.cell.deleting := by
  have keep : Unresolved y i := by
    cases a with
    | ordinary | claim => exact old
    | releaseKey _ free => exact False.elim (free i old.1)
    | lose => exact ⟨old.1,old.2.1,id⟩
    | send =>
      exact ⟨.inl old.1,fun t => t.elim old.2.1 (Nat.ne_of_lt (h.bounds i old.1)),old.2.2⟩
    | @deliver k executing =>
      exact ⟨old.1,fun t => old.2.1 t.1,fun r =>
        r.elim old.2.2 (fun eq => old.2.1 (eq.symm ▸ executing))⟩
    | @confirm k done =>
      exact ⟨⟨old.1,fun eq => old.2.2 (eq.symm ▸ done)⟩,old.2.1,fun r => old.2.2 r.1⟩
  exact ⟨keep,(preservation h a).1.fenced i keep.1⟩

theorem lostIsStuck : Unresolved lost 0 := by
  simp [Unresolved,lost,delayed,twice,record,applyDelete,issue,idle,add,drop]

-- A positive execution must be able to return the same key to service
-- when both responses are definitive, including out-of-order settlement.
theorem usableAgain : ∃ j, Trace claimed j ∧ j.cell.active ∧ j.cell.bytes ∧
    ¬ j.cell.deleting ∧ ∀ i, ¬ j.due i := by
  let settled := record (applyDelete delayed 0) 0
  have done : Trace claimed settled :=
    .next (.next twoRuns.1 (.deliver (i := 0) ⟨.inl (.inr rfl),by decide⟩))
      (.confirm (.inr rfl))
  have clear : ∀ i, ¬ settled.due i := by
    simp [settled,delayed,twice,record,applyDelete,issue,idle,add,drop]
  let free := {settled with cell := {settled.cell with deleting := False}}
  have closed : Trace claimed free := .next done (.releaseKey True.intro clear)
  have reserve := Trace.next closed (.ordinary _ id (.reserve 9 id) id)
  have written := Trace.next reserve (.ordinary _ id (.put 9 (.inr rfl)) id)
  have active := Trace.next written (.ordinary _ id (.activate 9 (.inr rfl)) id)
  exact ⟨_,active,True.intro,True.intro,id,clear⟩

-- Alternative contract. A new physical key is outside the range of
-- every older request. All requests name their original incarnation.
def afterDeletes (disk : Nat → Prop) (attempts : List Nat) (k : Nat) :=
  disk k ∧ k ∉ attempts

theorem freshSurvives (fresh : Nat) (attempts : List Nat)
    (older : ∀ k, k ∈ attempts → k < fresh) (disk : Nat → Prop) (put : disk fresh) :
    afterDeletes disk attempts fresh :=
  ⟨put,fun h => Nat.lt_irrefl _ (older fresh h)⟩

theorem reuseFails (disk : Nat → Prop) (key : Nat) :
    ¬ afterDeletes disk [key] key := fun h => h.2 (.head _)

#print axioms preservation
#print axioms refinement
#print axioms noLateDelete
#print axioms twoRuns
#print axioms indistinguishable
#print axioms cannotInferDrain
#print axioms stuck
#print axioms lostIsStuck
#print axioms usableAgain
#print axioms freshSurvives
#print axioms reuseFails
end Wvn.DeleteFence
