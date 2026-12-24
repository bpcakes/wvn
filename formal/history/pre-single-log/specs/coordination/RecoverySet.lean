import CreditedRestore
/- §3.1 Step 3b. The executable input is the verified open set and the
   local projection of a single Repository. Count operations before
   packing. The next frame is either a nonempty payment or the fence. -/
namespace Wvn.RecoverySet
open Revocation JournalFrame RecoveryBudget

def due (active recorded : List Op) :=
  active.filter fun x => decide (x ∉ recorded)

theorem member : x ∈ due active recorded ↔ x ∈ active ∧ x ∉ recorded := by
  simp [due]

theorem cut (c : CreditedRestore.Cut) :
    due (ControlPrefix.unfinalized c.log c.tip) c.localOps = CreditedRestore.missing c := rfl

theorem sub (active recorded : List Op) : (due active recorded).Sublist active :=
  List.filter_sublist

theorem later {paid : List Op} :
    due active (recorded ++ paid) = due (due active recorded) paid := by
  simp [due,List.filter_filter]
  grind

theorem retain {x : Op} (hit : x ∈ recorded) :
    x ∉ due active (recorded ++ extra) := by
  simp [member,hit]

def plan (cursor : Nat) (active recorded : List Op) : Option (List Op) := do
  guard (active.length ≤ maxOpen ∧ (active.map Op.id).Nodup)
  let left := due active recorded
  guard (fits cursor 1 left.length = true)
  return left

theorem exact : plan n active recorded = some left ↔
    active.length ≤ maxOpen ∧ (active.map Op.id).Nodup ∧
    left = due active recorded ∧ n+left.length+1 < maxSQL := by
  simp [plan,guard,Option.bind_eq_some_iff,fitsExact]
  grind

theorem planned (ok : plan n active recorded = some left) :
    left.Nodup ∧ left.length ≤ active.length ∧ left.length ≤ maxOpen ∧
    (∀ x, x ∈ left ↔ x ∈ active ∧ x ∉ recorded) := by
  obtain ⟨le,uniq,rfl,_⟩ := exact.mp ok
  have h := sub active recorded
  exact ⟨(ControlHistory.uniqueOps uniq).sublist h,h.length_le,
    Nat.le_trans h.length_le le,fun _ => member⟩

theorem credited {c : CreditedRestore.Cut} (ok : CreditedRestore.Valid c)
    (room : n + (CreditedRestore.missing c).length + 1 < maxSQL) :
    plan n (ControlPrefix.unfinalized c.log c.tip) c.localOps =
      some (CreditedRestore.missing c) := by
  have uniq := ControlHistory.uniqueHistory ok.won
  have sublist := (ControlHistory.subscan c.log c.tip).map Op.id
  exact exact.mpr ⟨(ControlHistory.room ok.won).1,uniq.sublist sublist,rfl,room⟩

-- A recovery sender offers distinct unpaid operations. Its
-- footprint and clock are checked independently by FrameDecision.
def offer (n : Nat) (active recorded batch : List Op) : Bool :=
  match plan n active recorded with
  | none => false
  | some left => decide (batch.length ≤ 32 ∧ batch.Nodup ∧
      (∀ x ∈ batch, x ∈ left) ∧ (batch = [] ↔ left = []))

theorem offered : offer n active recorded batch = true ↔
    ∃ left, plan n active recorded = some left ∧ batch.length ≤ 32 ∧
      batch.Nodup ∧ (∀ x ∈ batch, x ∈ left) ∧ (batch = [] ↔ left = []) := by
  unfold offer
  cases h : plan n active recorded <;> simp

theorem barrier : offer n active recorded [] = true ↔
    plan n active recorded = some [] := by
  simp [offered]

theorem progress (ok : offer n active recorded batch = true) (pay : batch ≠ []) :
    ∃ left next, plan n active recorded = some left ∧
      plan (n+1) active (recorded ++ batch) = some next ∧
      next.length < left.length ∧
      ∀ x, x ∈ next ↔ x ∈ left ∧ x ∉ batch := by
  obtain ⟨left,here,_,_,covered,_⟩ := offered.mp ok
  obtain ⟨cap,nd,eq,bound⟩ := exact.mp here
  have smaller : (due left batch).length < left.length := by
    obtain ⟨x,hit⟩ := List.exists_mem_of_ne_nil batch pay
    exact List.length_filter_lt_length_iff_exists.mpr ⟨x,covered x hit,by simp [hit]⟩
  refine ⟨left,due left batch,here,exact.mpr ⟨cap,nd,?_,by omega⟩,smaller,fun _ => member⟩
  rw [later,eq]

theorem noInherited {c : CreditedRestore.Cut} (valid : CreditedRestore.Valid c)
    (ok : offer n (ControlPrefix.unfinalized c.log c.tip) (c.localOps ++ prior) batch = true)
    (hit : x ∈ batch) : ¬ CreditedRestore.inherited c x ∧ x ∉ c.localOps ∧ x ∉ prior := by
  obtain ⟨_,check,_,_,covered,_⟩ := offered.mp ok
  obtain ⟨opened,fresh⟩ := ((planned check).2.2.2 x).mp (covered x hit)
  have old := fun h => fresh (List.mem_append_left prior h)
  have owed := (CreditedRestore.exact valid).mp (member.mpr ⟨opened,old⟩)
  exact ⟨owed.2.1,old,fun h => fresh (List.mem_append_right _ h)⟩

-- Arbitrary successful batches and retry scans, including a winner
-- installed by another writer. No old snapshot replaces the prefix.
inductive Run (active : List Op) : Nat → List Op → Nat → List Op → Prop where
  | start : Run active n init n init
  | win (past : Run active n init m db)
      (admitted : offer m active db batch = true) (paid : batch ≠ []) :
      Run active n init (m+1) (db ++ batch)
  | rescan (past : Run active n init m db) : Run active n init m db

theorem join (first : Run active n init m db) (next : Run active m db last out) :
    Run active n init last out := by
  induction next with
  | start => exact first
  | rescan _ done => exact .rescan done
  | win _ ok paid done => exact .win done ok paid

theorem remaining (valid : plan n active init = some left)
    (h : Run active n init m db) :
    ∃ rest, plan m active db = some rest ∧ m + rest.length ≤ n + left.length ∧
      init <+: db := by
  induction h with
  | start => exact ⟨_,valid,by omega,List.prefix_rfl⟩
  | rescan _ ih => exact ih
  | win _ ok pay ih =>
    obtain ⟨_,old,le,prior⟩ := ih
    obtain ⟨_,next,now,after,lt,_⟩ := progress ok pay
    obtain rfl := Option.some.inj (now.symm.trans old)
    exact ⟨next,after,by omega,prior.trans (List.prefix_append _ _)⟩

theorem finish (h : plan n active db = some left) :
    ∃ m out, Run active n db m out ∧ offer m active out [] = true ∧
      m ≤ n + left.length ∧ ∀ x ∈ active, x ∈ out := by
  induction len : left.length using Nat.strongRecOn generalizing n db left with
  | ind len ih =>
    cases left with
    | nil =>
      refine ⟨n,db,.start,barrier.mpr h,by simp,?_⟩
      intro x mem
      have := (planned h).2.2.2 x
      simp [mem] at this
      exact this
    | cons x xs =>
      have yes : offer n active db [x] = true :=
        offered.mpr ⟨_,h,by simp,by simp,by simp,by simp⟩
      obtain ⟨l,next,old,check,lt,_⟩ := progress yes (by simp)
      obtain rfl := Option.some.inj (old.symm.trans h)
      obtain ⟨m,out,steps,stop,bound,full⟩ := ih next.length (by omega) check rfl
      have fromHere : Run active n db (n+1) (db++[x]) := .win .start yes (by simp)
      exact ⟨m,out,join fromHere steps,stop,by omega,full⟩

#print axioms member
#print axioms cut
#print axioms sub
#print axioms later
#print axioms retain
#print axioms exact
#print axioms planned
#print axioms credited
#print axioms offered
#print axioms barrier
#print axioms progress
#print axioms noInherited
#print axioms join
#print axioms remaining
#print axioms finish
end Wvn.RecoverySet
