import FrameDecision
/- §3.1 items 3 and 6. CursorOnly and Prefix below are the cursor-only
   negative control. They intentionally omit the entry and retry checks.
   The current evaluator enforces both as proved by currentGuard and
   refuses that negative history by rejectsCursorOnly. -/
namespace Wvn.ReserveSchedule
open JournalFrame

inductive CursorOnly : Nat → Nat → Prop where
  | start : CursorOnly 0 0
  | other (prior : CursorOnly n k) (normal : OnlineControl n) : CursorOnly (n+1) k
  | pending (prior : CursorOnly n k) (normal : OnlineControl n) : CursorOnly (n+1) (k+1)

theorem reachable (cap : n ≤ normalMaxControlOrdinal) (begins : k ≤ n) : CursorOnly n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact .start
  | succ n ih =>
    cases k with
    | zero => exact .other (ih (by omega) (by omega)) cap
    | succ k => exact .pending (ih (by omega) (by omega)) cap

theorem weakRefusal :
    CursorOnly normalMaxControlOrdinal recoveryOrdinalReserve ∧
    ¬CanBeginRestore normalMaxControlOrdinal recoveryOrdinalReserve := by
  exact ⟨reachable (Nat.le_refl _) (by decide),
    fun h => (Nat.lt_irrefl _) ((lastOnline _).mp h)⟩

-- A fresh barrier after a crash can consume the last unit of slack.
-- In-place completion and an entirely new installation differ.
theorem weakInterrupted :
    CursorOnly normalMaxControlOrdinal 65535 ∧
    CanBeginRestore normalMaxControlOrdinal 65535 ∧
    ¬CanBeginRestore (normalMaxControlOrdinal+1) 65535 :=
  ⟨reachable (Nat.le_refl _) (by decide),reserveEdge.2.2.1,reserveEdge.2.2.2.2⟩

-- Quantitative part of the current rule. Count entries
-- after the whole proposed frame, at the exact current prefix. Extra
-- is a finite budget for recovery writes beyond the required schedule.
def guarded (n after extra : Nat) :=
  OnlineControl n ∧ n+1+2+after+extra < maxSQL

theorem minimal (n k : Nat) :
    guarded n k 0 ↔ OnlineControl n ∧ CanBeginRestore (n+1) k := by
  simp only [guarded,beginExact,Nat.add_zero]

theorem protectedSchedule (ok : guarded n k extra)
    (used : r ≤ extra) (left : pending ≤ k) :
    CanBeginRestore (n+1+r) pending := by
  rw [beginExact]
  unfold guarded at ok
  omega

theorem exactPost (closed : finished ≤ k + started) :
    guarded n (k+started-finished) extra ↔
      OnlineControl n ∧ n+1+2+k+started+extra < maxSQL + finished := by
  unfold guarded
  apply and_congr_right
  intro _
  omega

theorem fixedCap (normal : OnlineControl n) (less : k < recoveryOrdinalReserve) :
    guarded n k 0 := (minimal _ _).mpr ⟨normal,reserved (onlineCursor normal) less⟩

theorem refusals :
    ¬guarded (normalMaxControlOrdinal-1) recoveryOrdinalReserve 0 ∧
    ¬guarded (normalMaxControlOrdinal-1) (recoveryOrdinalReserve-1) 1 ∧
    guarded (normalMaxControlOrdinal-1) (recoveryOrdinalReserve-1) 0 := by
  unfold guarded OnlineControl normalMaxControlOrdinal recoveryOrdinalReserve maxSQL
  decide

theorem repoStops : CanAppend (maxSQL-2) ∧ ¬CanAppend ((maxSQL-2)+1) := by
  unfold CanAppend maxSQL
  decide

-- Realize CursorOnly as complete contiguous singleton control frames. Use
-- a distinct operation and subject per ordinal. The ordinary qualifier
-- is supplied, as in FrameDecision. No finalization is in this example.
open ControlPrefix Revocation

def fresh (n : Nat) : Op := ⟨n,.signer n,n⟩
def payload (n : Nat) (pending : Bool) : Control :=
  if pending then .beginRevoke (fresh n) else .other n

def row (n : Nat) (pending : Bool) : Batch :=
  ⟨.control,n,0,0,[⟨payload n pending,.control,n,fun _ => False,fun k => k = n⟩]⟩
def snapshot (n : Nat) : View := ⟨fun _ => False,fun _ => n,0,0⟩
def header (n k : Nat) (recovering : Bool) : FrameDecision.Header :=
  ⟨.control,n,0,0,[],n,0,0,recovering,k⟩
def item (n : Nat) (tag : FrameDecision.Tag) : FrameDecision.Item :=
  ⟨tag,.control,n,true,[],[n]⟩

theorem single (ok : OnlineControl n) (b : Bool) :
    FrameShape (snapshot n) (row n b) (fun _ => True) := by
  refine ⟨⟨trivial,rfl,rfl,Nat.le_refl _,by simp [row],by simp [row],?_,?_,?_⟩,
    rfl,?_,?_⟩
  · simp [row]
  · simp [row]
  · unfold OnlineControl normalMaxControlOrdinal at ok
    simp [InRange,row,snapshot,CanAppend,maxSQL] at *
    omega
  · simp [row]
  · cases b <;> simp [facts,row,payload]

def cursorOnly (h : FrameDecision.Header) (es : List FrameDecision.Item) :=
  FrameDecision.validate h es && FrameDecision.phases h es

theorem ordinary (n k : Nat) :
    cursorOnly (header n k false) [item n .control] = true ↔ OnlineControl n := by
  simp [cursorOnly,FrameDecision.validate,FrameDecision.created,FrameDecision.isolated,
    FrameDecision.phases,FrameDecision.phase,header,item,OnlineControl,normalMaxControlOrdinal,maxSQL]
  omega

theorem restore (n k : Nat) :
    FrameDecision.admit (header n k true) [item n .beginRestore] = true ↔ CanBeginRestore n k := by
  rw [beginExact]
  simp [FrameDecision.admit,FrameDecision.cost,RecoveryBudget.fitsExact,FrameDecision.validate,FrameDecision.created,FrameDecision.isolated,
    FrameDecision.phases,FrameDecision.phase,header,item,maxSQL]
  omega

def pendingEntry (x : Nat × Control) : Option Op :=
  match x.2 with
  | .beginRevoke op => some op
  | _ => none

structure Prefix (fs : List Batch) (n k : Nat) : Prop where
  scanned : Replay 0 fs n
  enabled : ∀ f ∈ fs, ∀ prior, cursorOnly (header f.ordinal prior false)
    [item f.ordinal .control] = true
  inputs : ∀ i c, (i,c) ∈ events fs → ∃ b, c = payload i b
  count : ((events fs).filterMap pendingEntry).length = k

theorem snoc (p : Prefix fs n k) (ok : OnlineControl n) (b : Bool) :
    Prefix (fs ++ [row n b]) (n+1) (k + if b then 1 else 0) := by
  have split : events (fs ++ [row n b]) = events fs ++ [(n,payload n b)] := by
    simp [events,facts,row]
  constructor
  · exact join p.scanned (.next (single ok b) rfl (.done _))
  · intro f member prior
    rcases List.mem_append.mp member with hit | hit
    · exact p.enabled f hit prior
    · have eq := List.mem_singleton.mp hit
      subst f
      exact (ordinary _ _).mpr ok
  · intro i c hit
    rw [split] at hit
    rcases List.mem_append.mp hit with old | new
    · exact p.inputs i c old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp new)
      exact ⟨b,rfl⟩
  · rw [split,List.filterMap_append,List.length_append,p.count]
    cases b <;> simp [pendingEntry,payload]

theorem realize (p : CursorOnly n k) : ∃ fs, Prefix fs n k := by
  induction p with
  | start => exact ⟨[],.done _,by simp,by simp [events],rfl⟩
  | other _ h ih =>
    obtain ⟨fs,p⟩ := ih
    exact ⟨_,snoc p h false⟩
  | pending _ h ih =>
    obtain ⟨fs,p⟩ := ih
    exact ⟨_,snoc p h true⟩

theorem exactCount (p : Prefix fs n k) : (unfinalized (events fs) n).length = k := by
  have trunc : before (events fs) n = events fs := by
    apply List.filter_eq_self.mpr
    intro x hit
    exact decide_eq_true (interval p.scanned hit).2
  have absent (i : Nat) (op : Op) :
      ¬ (events fs).any (fun f => decide (i < f.1 ∧ f.2 = .finalizeRevoke op)) = true := by
    intro found
    obtain ⟨⟨j,c⟩,member,yes⟩ := List.any_eq_true.mp found
    obtain ⟨b,rfl⟩ := p.inputs j c member
    cases b <;> simp [payload] at yes
  unfold unfinalized
  rw [trunc]
  apply Eq.trans _ p.count
  apply congrArg List.length
  apply congrArg (fun f => List.filterMap f (events fs))
  funext x
  rcases x with ⟨i,c⟩
  cases c <;> try rfl
  exact if_neg (absent _ _)

theorem cursorOnlyRefusal :
    ∃ fs, Prefix fs normalMaxControlOrdinal recoveryOrdinalReserve ∧
      (unfinalized (events fs) normalMaxControlOrdinal).length = recoveryOrdinalReserve ∧
      ¬BeginDecision fs normalMaxControlOrdinal ∧
      FrameDecision.admit (header normalMaxControlOrdinal recoveryOrdinalReserve true)
        [item normalMaxControlOrdinal .beginRestore] = false := by
  obtain ⟨fs,p⟩ := realize weakRefusal.1
  refine ⟨fs,p,exactCount p,?_,?_⟩
  · intro ok
    have budget := ok.space
    rw [Headroom,exactCount p] at budget
    exact weakRefusal.2 budget
  · exact Bool.eq_false_iff.mpr (fun ok => weakRefusal.2 ((restore _ _).mp ok))

-- Budget for each Repository. sync is a bound on the
-- remaining Repo-specific SyncControl frames. One more slot fences them.
def repoRoom (cursor sync extra : Nat) := cursor + sync + 1 + extra < maxSQL

theorem repoProgress (room : repoRoom n sync extra)
    (work : completed ≤ sync) (retries : lost ≤ extra) :
    CanAppend (n + completed + lost) ∧
      repoRoom (n+completed+lost) (sync-completed) (extra-lost) := by
  unfold repoRoom CanAppend at *
  omega

theorem repoEnd : ¬repoRoom (maxSQL-1) 0 0 ∧ repoRoom (maxSQL-2) 0 0 ∧
    ¬repoRoom (maxSQL-2) 1 0 := by
  unfold repoRoom maxSQL
  decide

open RecoveryBudget

theorem currentGuard (ok : FrameDecision.admit h es = true)
    (control : h.shard = .control) (live : h.recovery = false) :
    let after := h.pending + FrameDecision.starts es - FrameDecision.finishes es
    after ≤ maxOpen ∧ guarded h.ordinal after retryMargin := by
  obtain ⟨ordinalOk,_,_,cap,space⟩ :=
    controlExact.mp (FrameDecision.online ok control live)
  exact ⟨cap,ordinalOk,space⟩

theorem rejectsCursorOnly :
    (∀ n, FrameDecision.admit (header n maxOpen false) [item n .beginRevoke] = false) ∧
    ¬ recoveryOrdinalReserve ≤ maxOpen := by
  refine ⟨fun n => Bool.eq_false_iff.mpr (fun ok => ?_),by decide⟩
  have cap := (currentGuard ok rfl rfl).1
  simp [header,FrameDecision.starts,FrameDecision.finishes,item] at cap
  omega

theorem interruptedControl (ok : FrameDecision.admit h es = true)
    (control : h.shard = .control) (live : h.recovery = false)
    (paid : completed ≤ h.pending + FrameDecision.starts es - FrameDecision.finishes es)
    (crashes : lost ≤ retryMargin) :
    CanBeginRestore (h.ordinal + 1 + completed + lost)
      (h.pending + FrameDecision.starts es - FrameDecision.finishes es - completed) :=
  controlRoom (FrameDecision.online ok control live) paid crashes

theorem interruptedRepo (ok : FrameDecision.admit h es = true)
    (sh : h.shard = .repo r) (live : h.recovery = false)
    (needed : required ≤ maxOpen) (paid : completed ≤ required) (crashes : lost ≤ retryMargin) :
    CanAppend (h.ordinal+1+completed+lost) ∧
    repoRoom (h.ordinal+1+completed+lost) (required-completed) (retryMargin-lost) := by
  apply repoProgress _ paid crashes
  have := FrameDecision.repoOnline ok sh live
  unfold repoRoom
  omega

theorem exactRepo :
    repo n = true ↔ repoRoom (n+1) maxOpen retryMargin := repoExact

#print axioms reachable
#print axioms weakRefusal
#print axioms weakInterrupted
#print axioms minimal
#print axioms protectedSchedule
#print axioms exactPost
#print axioms fixedCap
#print axioms refusals
#print axioms repoStops
#print axioms single
#print axioms ordinary
#print axioms restore
#print axioms snoc
#print axioms realize
#print axioms exactCount
#print axioms cursorOnlyRefusal
#print axioms repoProgress
#print axioms repoEnd
#print axioms currentGuard
#print axioms rejectsCursorOnly
#print axioms interruptedControl
#print axioms interruptedRepo
#print axioms exactRepo
end Wvn.ReserveSchedule
