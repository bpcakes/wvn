import RecoveryBudget
/- §§3.1 and 8. Finite footprints. The input view is the fresh,
   authenticated prefix of this shard. Classification, qualification,
   exact footprint derivation and the count of open revocations are
   independent preconditions, not claims about untrusted bytes. -/
namespace Wvn.FrameDecision
open JournalFrame

inductive Tag where
  | repo | control | create | finalizeRevoke | beginRestore | finalizeRestore | beginRevoke | sync | repoBarrier
  deriving DecidableEq

structure Header where
  shard : Shard
  ordinal : Nat
  generation : Nat
  clock : Nat
  roster : List Nat
  cursor : Nat
  current : Nat
  ceiling : Nat
  recovery : Bool
  pending : Nat

structure Item where
  tag : Tag
  shard : Shard
  checked : Nat
  qualified : Bool
  reads : List Nat
  writes : List Nat

def entry (e : Item) : Entry Item :=
  ⟨e,e.shard,e.checked,fun k => k ∈ e.reads,fun k => k ∈ e.writes⟩
def view (h : Header) : View := ⟨fun r => r ∈ h.roster,fun _ => h.cursor,h.current,h.ceiling⟩
def frame (h : Header) (es : List Item) : Frame Item :=
  ⟨h.shard,h.ordinal,h.generation,h.clock,es.map entry⟩

def unrelated (x y : Item) :=
  (x.writes.all fun k => decide (k ∉ y.writes ∧ k ∉ y.reads)) &&
  (y.writes.all fun k => decide (k ∉ x.reads))

def isolated : List Item → Bool
  | [] => true
  | x :: xs => xs.all (unrelated x) && isolated xs

theorem independent : unrelated a b = true ↔ Independent (entry a) (entry b) := by
  simp only [unrelated,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,Independent,entry]
  exact ⟨fun h k => ⟨h.1 k,h.2 k⟩,fun h => ⟨fun k => (h k).1,fun k => (h k).2⟩⟩

theorem pairwise (es : List Item) :
    isolated es = true ↔ (es.map entry).Pairwise Independent := by
  induction es with
  | nil => simp [isolated]
  | cons x xs ih =>
    simp [isolated,List.all_eq_true,independent,ih]

def created (h : Header) : Bool :=
  match h.shard with
  | .control => true
  | .repo r => decide (r ∈ h.roster)

theorem openIff (h : Header) : created h = true ↔ Open (view h) h.shard := by
  cases hs : h.shard <;> simp [created,hs,Open,view]

def validate (h : Header) (es : List Item) :=
  created h && decide (h.ordinal = h.cursor ∧ h.generation = h.current ∧ h.clock ≤ h.ceiling ∧
    1 ≤ es.length ∧ es.length ≤ 32) &&
  (es.all fun e => decide (e.shard = h.shard ∧ e.checked = h.ordinal ∧ e.qualified = true)) &&
  isolated es &&
  decide (h.ordinal < maxSQL-1 ∧ h.generation < maxSQL ∧ h.ceiling < maxSQL)

theorem validates (h : Header) (es : List Item) :
    validate h es = true ↔ Valid (view h) (frame h es) (fun e => e.qualified = true) := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq,openIff,List.all_eq_true,pairwise]
  constructor
  · rintro ⟨⟨⟨⟨openShard,cursor,gen,time,lo,hi⟩,matchAll⟩,apart⟩,width⟩
    refine ⟨openShard,cursor,gen,time,by simpa [frame] using lo,by simpa [frame] using hi,
      ?_,apart,width⟩
    intro e mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact matchAll x hx
  · intro ok
    exact ⟨⟨⟨⟨ok.created,ok.contiguous,ok.generation,ok.timed,by simpa [frame] using ok.nonempty,
       by simpa [frame] using ok.bounded⟩,fun x hx => ok.checked (entry x) (List.mem_map_of_mem hx)⟩,
       ok.isolated⟩,ok.width⟩

-- A normal control operation cannot consume the reserve. Recovery
-- permits only the barrier protocol and completion of open revocations.
def phase (h : Header) (count : Nat) (t : Tag) : Bool :=
  match h.shard with
  | .repo _ => if h.recovery then
      decide ((t = .sync ∧ 0 < h.pending) ∨ (t = .repoBarrier ∧ h.pending = 0 ∧ count = 1))
    else decide (t = .repo ∨ t = .sync)
  | .control =>
    if h.recovery then
      match t with
      | .beginRestore => decide (count = 1) && RecoveryBudget.fits h.ordinal 2 h.pending
      | .finalizeRestore => decide (h.pending = 0 ∧ count = 1)
      | .finalizeRevoke => decide (count ≤ h.pending)
      | _ => false
    else
      decide (h.ordinal < normalMaxControlOrdinal ∧
        (t = .control ∨ t = .beginRevoke ∨ t = .finalizeRevoke ∨ (t = .create ∧ count = 1)))

def phases (h : Header) (es : List Item) :=
  (es.all fun e => phase h es.length e.tag) &&
  (!(es.any fun e => e.tag == .finalizeRestore) || !(es.any fun e => e.tag == .finalizeRevoke))

def starts (es : List Item) := (es.filter fun e => e.tag == .beginRevoke).length
def finishes (es : List Item) := (es.filter fun e => e.tag == .finalizeRevoke).length

-- pending counts unfinalized operations on control and distinct
-- missing operations on a Repository. The planner checks membership.
def cost (h : Header) (es : List Item) : Bool :=
  match h.shard, h.recovery with
  | .control, false => RecoveryBudget.control h.ordinal h.pending (starts es) (finishes es)
  | .control, true => true
  | .repo _, false => RecoveryBudget.repo h.ordinal
  | .repo _, true => RecoveryBudget.fits h.ordinal 1 h.pending

def admit (h : Header) (es : List Item) := (validate h es && phases h es) && cost h es

def Allowed (h : Header) (es : List Item) :=
  Valid (view h) (frame h es) (fun e => e.qualified = true) ∧
  (∀ e ∈ es, phase h es.length e.tag = true) ∧
  (¬((∃ e ∈ es, e.tag = .finalizeRestore) ∧ ∃ x ∈ es, x.tag = .finalizeRevoke)) ∧
  cost h es = true

theorem admission : admit h es = true ↔ Allowed h es := by
  simp only [admit,phases,Allowed,Bool.and_eq_true,validates,List.all_eq_true,and_assoc]
  have off (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [Bool.or_eq_true,off,
    List.any_eq_true,beq_iff_eq]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  exact ⟨fun h x => h.elim (fun a => a x.1) (fun b => b x.2),
     fun h => by
       by_cases a : ∃ e ∈ es, e.tag = .finalizeRestore
       · exact .inr (fun b => h ⟨a,b⟩)
       · exact .inl a⟩

theorem normal (ok : admit h es = true) (control : h.shard = .control)
    (live : h.recovery = false) : OnlineControl h.ordinal := by
  have someItem := (admission.mp ok).1.nonempty
  have rule := (admission.mp ok).2.1
  cases es with
  | nil => simp [frame] at someItem
  | cons e rest =>
    have pass := rule e (by simp)
    simp [phase,control,live] at pass
    exact pass.1

theorem restore (ok : admit h es = true) (hit : e ∈ es) (begin : e.tag = .beginRestore) :
    es.length = 1 ∧ CanBeginRestore h.ordinal h.pending := by
  have pass := (admission.mp ok).2.1 e hit
  rw [begin] at pass
  cases sh : h.shard <;> cases recov : h.recovery <;>
    simp [phase,sh,recov,beginExact,RecoveryBudget.fitsExact] at pass ⊢
  exact pass

theorem online (ok : admit h es = true) (sh : h.shard = .control) (live : h.recovery = false) :
    RecoveryBudget.control h.ordinal h.pending (starts es) (finishes es) = true := by
  simpa [cost,sh,live] using (admission.mp ok).2.2.2

theorem repoOnline (ok : admit h es = true) (sh : h.shard = .repo r) (live : h.recovery = false) :
    h.ordinal+1+RecoveryBudget.maxOpen+1+RecoveryBudget.retryMargin < maxSQL := by
  simpa [cost,sh,live,RecoveryBudget.repoExact] using (admission.mp ok).2.2.2

theorem repoRecovery (ok : admit h es = true) (sh : h.shard = .repo r) (recov : h.recovery = true) :
    h.ordinal + h.pending + 1 < maxSQL := by
  have room := (admission.mp ok).2.2.2
  simp [cost,sh,recov,RecoveryBudget.fitsExact] at room
  omega

-- Count individual open operations from the projected control records.
-- Contiguity, authentication and correct projection come from the scan.
def budget (n : Nat) (log : Revocation.ControlLog) : Nat × Bool :=
  let k := (ControlPrefix.unfinalized log n).length
  (k,RecoveryBudget.fits n 2 k)

theorem fromPrefix :
    (budget n log).2 = true ↔ ControlPrefix.Headroom log n := by
  simp [budget,ControlPrefix.Headroom,beginExact,RecoveryBudget.fitsExact]

theorem fromScan (scan : ControlPrefix.Replay 0 fs n) :
    (budget n (ControlPrefix.events fs)).2 = true ↔ ControlPrefix.BeginDecision fs n :=
  ⟨fun ok => ⟨scan,fromPrefix.mp ok⟩,fun ok => fromPrefix.mpr ok.space⟩

theorem computedCount (ok : admit h es = true) (hit : e ∈ es) (begin : e.tag = .beginRestore)
    (derived : h.pending = (budget h.ordinal log).1) :
    ControlPrefix.Headroom log h.ordinal := by
  have room := (restore ok hit begin).2
  rw [derived] at room
  exact room

def boundedAdd (x : Int) (delta : Nat) : Option Nat := do
  let a ← JournalFrame.checked x
  let b ← a.add delta
  return b.value

theorem addIff (x : Int) (delta : Nat) :
    (boundedAdd x delta).isSome = true ↔ 0 ≤ x ∧ x.toNat + delta < maxSQL := by
  unfold boundedAdd JournalFrame.checked
  split
  · split
    · simp [BoundedSqlInt.add]; split <;> simp_all <;> omega
    · simp; omega
  · simp; omega

#print axioms independent
#print axioms pairwise
#print axioms openIff
#print axioms validates
#print axioms admission
#print axioms normal
#print axioms restore
#print axioms online
#print axioms repoOnline
#print axioms repoRecovery
#print axioms fromPrefix
#print axioms fromScan
#print axioms computedCount
#print axioms addIff
end Wvn.FrameDecision
