import FrameDecision
import RecoveryRoster
/- §3.1 Step 3b. Combine the authenticated control and Repository
   projections with the actual frame shape and proposed payments.
   A barrier carries no payment. A SyncControl row carries exactly one.
   The caller still owes authentication and the complete footprints. -/
namespace Wvn.RecoveryFrame
open Revocation JournalFrame RecoveryBudget RecoverySet FrameDecision

structure Row where
  item : Item
  payment : Option Op

def tag (x : Row) : Tag := if x.payment.isSome then .sync else .repoBarrier
def batch (rows : List Row) := rows.filterMap Row.payment
def items (rows : List Row) := rows.map Row.item

def check (h : Header) (repo : Nat) (active recorded : List Op) (rows : List Row) :=
  decide (h.shard = .repo repo ∧ h.recovery = true ∧ h.pending = (due active recorded).length) &&
  rows.all (fun r => decide (r.item.tag = tag r)) &&
  offer h.ordinal active recorded (batch rows) &&
  FrameDecision.admit h (items rows)

structure Allowed (h : Header) (repo : Nat) (active recorded : List Op) (rows : List Row) : Prop where
  shard : h.shard = .repo repo
  recovery : h.recovery = true
  count : h.pending = (due active recorded).length
  payload : ∀ r ∈ rows, r.item.tag = tag r
  pays : offer h.ordinal active recorded (batch rows) = true
  frame : FrameDecision.Allowed h (items rows)

variable {repo : Nat}

theorem exact : check h repo active recorded rows = true ↔ Allowed h repo active recorded rows := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,FrameDecision.admission]
  exact ⟨fun ⟨⟨⟨⟨s,r,n⟩,p⟩,a⟩,f⟩ => ⟨s,r,n,p,a,f⟩,
    fun x => ⟨⟨⟨⟨x.shard,x.recovery,x.count⟩,x.payload⟩,x.pays⟩,x.frame⟩⟩

theorem bounded (yes : check h repo active recorded rows = true) :
    h.pending ≤ maxOpen ∧ h.ordinal + h.pending + 1 < maxSQL ∧
    h.ordinal = h.cursor ∧ (items rows).length ≤ 32 ∧
    ((items rows).map entry).Pairwise Independent := by
  have good := exact.mp yes
  obtain ⟨left,planOK,_⟩ := offered.mp good.pays
  have count := (RecoverySet.exact.mp planOK).2.2.1
  refine ⟨by rw [good.count,←count]; exact (planned planOK).2.2.1,
     repoRecovery (FrameDecision.admission.mpr good.frame) good.shard good.recovery,
     good.frame.1.contiguous,?_,good.frame.1.isolated⟩
  simpa [frame] using good.frame.1.bounded

theorem classified (yes : check h repo active recorded rows = true) :
    (h.pending = 0 ∧ due active recorded = [] ∧
       ∃ row, rows = [row] ∧ row.item.tag = .repoBarrier ∧ row.payment = none) ∨
    (0 < h.pending ∧ (batch rows).Nodup ∧ (batch rows).length = rows.length ∧
       ∀ row ∈ rows, row.item.tag = .sync ∧
         ∃ x, row.payment = some x ∧ x ∈ active ∧ x ∉ recorded) := by
  have good := exact.mp yes
  have rule (r) (hit : r ∈ rows) := good.frame.2.1 r.item (List.mem_map_of_mem hit)
  simp only [phase,good.shard,good.recovery,if_true,decide_eq_true_eq] at rule
  cases rows with
  | nil =>
    have := good.frame.1.nonempty
    simp [frame,items] at this
  | cons r rs =>
    have first := rule r (.head _)
    by_cases zero : h.pending = 0
    · simp [items,zero] at first
      have count := good.count
      rw [zero] at count
      refine .inl ⟨zero,List.length_eq_zero_iff.mp count.symm,r,by simp [first.2],first.1,?_⟩
      have eq := good.payload r (.head _)
      cases present : r.payment
      · rfl
      · simp [tag,present,first.1] at eq
    · obtain ⟨left,planOK,_,unique,payment,_⟩ := offered.mp good.pays
      have pay (x) (hit : x ∈ r :: rs) :
          x.item.tag = .sync ∧ ∃ y, x.payment = some y ∧ y ∈ active ∧ y ∉ recorded := by
        have sync := (rule x hit).resolve_right (fun b => zero b.2.1) |>.1
        refine ⟨sync,?_⟩
        cases given : x.payment with
        | none =>
          have eq := good.payload x hit
          simp [tag,given,sync] at eq
        | some y =>
          have member : y ∈ batch (r :: rs) := List.mem_filterMap.mpr ⟨x,hit,given⟩
          exact ⟨y,rfl,((planned planOK).2.2.2 y).mp (payment y member)⟩
      refine .inr ⟨by omega,unique,?_,pay⟩
      have full (xs : List Row) (all : ∀ x ∈ xs, ∃ y, x.payment = some y) :
          (batch xs).length = xs.length := by
        induction xs with
        | nil => rfl
        | cons a rest ih =>
          obtain ⟨v,present⟩ := all a (.head _)
          have old := ih fun x hx => all x (.tail _ hx)
          unfold batch at *
          rw [List.filterMap_cons,present]
          simp [old]
      exact full _ fun x hx => by obtain ⟨y,hit,_⟩ := (pay x hx).2; exact ⟨y,hit⟩

theorem transition (yes : check h repo active recorded rows = true) :
    (h.pending = 0 ∧ (batch rows) = []) ∨
    (0 < h.pending ∧
       (due active (recorded ++ batch rows)).length + 1 ≤ h.pending ∧
       plan (h.ordinal+1) active (recorded ++ batch rows) =
         some (due active (recorded ++ batch rows))) := by
  have ok := exact.mp yes
  rcases classified yes with ⟨zero,_,x,rfl,_,none⟩|⟨pos,_,_,_⟩
  · exact .inl ⟨zero,by simp [batch,none]⟩
  · have payment : batch rows ≠ [] := by
      intro empty
      have clear := barrier.mp (empty ▸ ok.pays)
      have := (RecoverySet.exact.mp clear).2.2.1
      rw [ok.count,←this] at pos
      contradiction
    obtain ⟨left,next,p,q,smaller,_⟩ := progress ok.pays payment
    have old := (RecoverySet.exact.mp p).2.2.1
    have new := (RecoverySet.exact.mp q).2.2.1
    rw [new] at q smaller
    exact .inr ⟨pos,by rw [ok.count,←old]; exact smaller,q⟩

-- The projected movement is one of the transitions used in the
-- roster budget proof. A failed PUT never advances the local state.
def advance (s : RecoveryRounds.State) (rows : List Row) : RecoveryRounds.State :=
  if batch rows = [] then {s with repo := s.repo+1,phase := .fenced}
  else {s with repo := s.repo+1,recorded := s.recorded ++ batch rows}

theorem coupled {s : RecoveryRounds.State} (scan : s.phase = .scanning)
    (same : h.ordinal = s.repo) (ok : check h repo s.active s.recorded rows = true) :
    RecoveryRounds.Step s (advance s rows) := by
  have yes := (exact.mp ok).pays
  rw [same] at yes
  unfold advance
  split
  · rename_i empty
    rw [empty,barrier] at yes
    exact .fence scan (RecoverySet.exact.mp yes).2.2.1.symm
  · rename_i nonempty
    exact .payment scan yes nonempty

theorem preserves {s : RecoveryRounds.State} (safe : RecoveryRounds.Budget s)
    (scan : s.phase = .scanning) (same : h.ordinal = s.repo)
    (ok : check h repo s.active s.recorded rows = true) :
    RecoveryRounds.Budget (advance s rows) :=
  RecoveryRounds.keep safe (coupled scan same ok)

theorem scope {c : CreditedRestore.Cut} (history : CreditedRestore.Valid c)
    (ok : check h c.repo (ControlPrefix.unfinalized c.log c.tip) (c.localOps ++ prior) rows = true)
    (hit : op ∈ batch rows) :
    ¬ CreditedRestore.inherited c op ∧ op ∉ c.localOps ∧ op ∉ prior :=
  noInherited history (exact.mp ok).pays hit

-- Build a singleton payment or barrier from the exact prefix. This
-- suffices for the bound even when no co-framing is possible.
def single (h : Header) (op : Option Op) (reads writes : List Nat) : Row :=
  ⟨⟨if op.isSome then .sync else .repoBarrier,h.shard,h.ordinal,true,reads,writes⟩,op⟩

theorem construct (shard : h.shard = .repo repo) (registered : repo ∈ h.roster)
    (recovery : h.recovery = true) (current : h.ordinal = h.cursor)
    (generation : h.generation = h.current) (bounded : h.generation < maxSQL)
    (time : h.clock ≤ h.ceiling) (ceiling : h.ceiling < maxSQL)
    (pending : h.pending = (due active recorded).length)
    (ok : plan h.ordinal active recorded = some left) (reads writes : List Nat) :
    check h repo active recorded [single h left.head? reads writes] = true := by
  obtain ⟨_,_,all,space⟩ := RecoverySet.exact.mp ok
  have amount := pending.trans (congrArg List.length all.symm)
  have length : h.ordinal < maxSQL-1 := by omega
  have fits : RecoveryBudget.fits h.ordinal 1 h.pending = true :=
    fitsExact.mpr (by omega)
  cases left with
  | nil =>
    have zero : h.pending = 0 := amount
    have allowed := barrier.mpr ok
    have zeroFits := zero ▸ fits
    simp [check,single,items,tag,batch,shard,recovery,pending.symm,allowed,
      FrameDecision.admit,validate,created,registered,current.symm,generation.symm,time,
      bounded,ceiling,length,isolated,phases,phase,cost,zero,zeroFits]
  | cons x xs =>
    have pos : 0 < h.pending := by rw [amount];simp
    have accepted : offer h.ordinal active recorded [x] = true :=
      offered.mpr ⟨_,ok,by simp,by simp,by simp,by simp⟩
    simp [check,single,items,tag,batch,shard,recovery,pending.symm,accepted,
      FrameDecision.admit,validate,created,registered,current.symm,generation.symm,time,
      bounded,ceiling,length,isolated,phases,phase,cost,pos,fits]

#print axioms exact
#print axioms bounded
#print axioms classified
#print axioms transition
#print axioms coupled
#print axioms preserves
#print axioms scope
#print axioms construct
end Wvn.RecoveryFrame
