import LogBounds
import LogReplay

/- PS-WIRE-JF-01 and PS-WIRE-LOG-01. The commitment is opaque. This
   component checks the ordering of already root-verified frame headers.
   Winning an absent ordinal is the only linearization point. -/
namespace Wvn.LogOrder
open LogBounds LogReplay

abbrev Id := List UInt8
structure Cursor where
  len : Nat
  epoch : Nat
  clock : Nat
  last : Option Id
  deriving DecidableEq, Repr

def genesis : Cursor := ⟨0,0,0,none⟩

structure Header where
  ordinal : Nat
  prev : Option Id
  epoch : Nat
  clock : Nat
  tags : List Nat
  claimed : Option Nat
  id : Id
  deriving DecidableEq, Repr

def wellFormed (h : Header) :=
  decide (0 < h.tags.length ∧ h.tags.length ≤ 64) &&
  h.tags.all (fun n => decide (n < 22 ∧ (n = 0 ∨ n = 1 ∨ n = 20 → h.tags.length = 1)))

def epochRule (s : Cursor) (h : Header) :=
  if s.len = 0 then decide (h.tags = [0] ∧ h.epoch = 1 ∧ h.claimed = none)
  else if h.tags = [1] then
    decide (h.claimed = some h.epoch) && claimOK s.epoch s.clock h.epoch h.clock
  else decide (0 ∉ h.tags ∧ 1 ∉ h.tags ∧ h.claimed = none ∧ h.epoch = s.epoch)

def check (s : Cursor) (h : Header) :=
  wellFormed h && epochRule s h && clockOK h.clock &&
    decide (h.ordinal = s.len ∧ h.ordinal < M-2 ∧ h.prev = s.last ∧
      0 < h.epoch ∧ h.epoch < M ∧ s.clock ≤ h.clock ∧
      (s.len ≠ 0 → (h.clock ≤ s.clock + 86400000 ∨ h.tags = [9]) ∧ s.clock < M-100010000))

def step (s : Cursor) (h : Header) : Option Cursor :=
  if check s h then some ⟨s.len+1,h.epoch,h.clock,some h.id⟩ else none

theorem stepIff : step s h = some t ↔
    check s h = true ∧ t = ⟨s.len+1,h.epoch,h.clock,some h.id⟩ := by
  unfold step
  cases hc : check s h <;> simp [eq_comm]

theorem onTip (ok : step s h = some t) :
    h.ordinal = s.len ∧ h.prev = s.last ∧ t.len = s.len+1 ∧ t.len < M-1 ∧
      t.last = some h.id ∧ t.epoch = h.epoch ∧ t.epoch < M ∧
      t.clock = h.clock ∧ s.clock ≤ t.clock ∧ t.clock+100000000 < M := by
  obtain ⟨good,rfl⟩ := stepIff.mp ok
  simp only [check, Bool.and_eq_true, clockOK, exactAdd, decide_eq_true_eq] at good
  obtain ⟨⟨_,cap⟩,ord,le,prev,_,ep,time,_⟩ := good
  exact ⟨ord,prev,rfl,show s.len + 1 < M-1 by omega,rfl,rfl,ep,rfl,time,cap⟩

theorem daily (ok : step s h = some t) (live : 0 < s.len) :
    openForAppend s.len s.clock = true ∧ (t.clock ≤ s.clock + 86400000 ∨ h.tags = [9]) := by
  obtain ⟨good,rfl⟩ := stepIff.mp ok
  have limits := of_decide_eq_true (Bool.and_eq_true_iff.mp good).2
  obtain ⟨ord,cap,_,_,_,_,advance⟩ := limits
  obtain ⟨bound,safe⟩ := advance (Nat.ne_of_gt live)
  exact ⟨by simp [openForAppend]; omega,bound⟩

theorem handover (ok : step s h = some t) (live : 0 < s.len) :
    (h.tags = [1] ∧ h.claimed = some t.epoch ∧ t.epoch = s.epoch+1 ∧
      s.clock+10000 ≤ t.clock) ∨
    (1 ∉ h.tags ∧ 0 ∉ h.tags ∧ t.epoch = s.epoch) := by
  obtain ⟨good,rfl⟩ := stepIff.mp ok
  have rule := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp good).1).1).2
  simp only [epochRule,if_neg (Nat.ne_of_gt live)] at rule
  split at rule
  · rename_i eq
    simp only [Bool.and_eq_true,decide_eq_true_eq,claimIff] at rule
    exact .inl ⟨eq,rule.1,rule.2.1,rule.2.2.2.1⟩
  · simp only [decide_eq_true_eq] at rule
    exact .inr ⟨rule.2.1,rule.1,rule.2.2.2⟩

theorem monotone (ok : step s h = some t) (init : s.len = 0 → s.epoch = 0) :
    s.epoch ≤ t.epoch := by
  by_cases z : s.len = 0
  · rw [init z]; exact Nat.zero_le _
  · rcases handover ok (Nat.pos_of_ne_zero z) with ⟨_,_,e,_⟩ | ⟨_,_,e⟩ <;> omega

theorem collision (one : step s a = some t) (same : b.ordinal = a.ordinal) :
    step t b = none := by
  cases hb : step t b with
  | none => rfl
  | some _ =>
    have h := (onTip one).2.2.1
    have d := (onTip one).1
    have e := (onTip hb).1
    omega

theorem oldWriterFenced (ok : step s claim = some t) (live : 0 < s.len)
    (tags : claim.tags = [1]) (old : h.epoch = s.epoch) : step t h = none := by
  cases accepted : step t h with
  | none => rfl
  | some u =>
    have inc : t.epoch = s.epoch+1 := by
      rcases handover ok live with ⟨_,_,eq,_⟩ | ⟨no,_,_⟩
      · exact eq
      · simp [tags] at no
    have ne := (onTip ok).2.2.1
    have ge := monotone accepted (by omega)
    have ee := (onTip accepted).2.2.2.2.2.1
    omega

theorem cursorLength (fs : List Header) (ok : replay step s fs = some t) :
    t.len = s.len + fs.length := by
  induction fs generalizing s with
  | nil => simp [replay] at ok; simp [ok]
  | cons a xs ih =>
    obtain ⟨mid,hd,tl⟩ := committedPrefixes step s t (before := [a]) (after := xs) ok
    have first : step s a = some mid := hd
    rw [ih tl,List.length_cons,(onTip first).2.2.1]
    omega

-- Store prefix and fork exclusion are cardinal facts about the provider
-- contract. The comparison below refers to exact stored frame bytes.
def Stored (objects : Nat → Option ByteArray) (log : List ByteArray) :=
  ∀ i, i < log.length → objects i = log[i]?

theorem samePrefix (a : Stored objects xs) (b : Stored objects ys) (n : xs.length ≤ ys.length) :
    xs = ys.take xs.length := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take]
  split
  · rename_i le
    exact (a i le).symm.trans (b i (by omega))
  · exact List.getElem?_eq_none (by omega)

#print axioms stepIff
#print axioms onTip
#print axioms daily
#print axioms handover
#print axioms monotone
#print axioms collision
#print axioms oldWriterFenced
#print axioms cursorLength
#print axioms samePrefix

end Wvn.LogOrder
