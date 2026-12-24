import EffectJournal

/- PS-MUT-00, PS-MUT-CHK-01. Proposed repair. At each ordinal test
   the complete projection onto JobKind 3 against the pre-frame prefix.
   Keep the attempt key and reserve the logical operation on both issue
   and settlement. Their values come from the authenticated lease, even
   for a settlement. Slot ordering within a frame cannot supply the prior
   tombstone. This proof concerns decisions, not a change to the signed
   slot order. -/
namespace Wvn.EffectBatch
open EffectJournal

def request : Event → Ticket
  | .issue _ a | .settle _ a _ => a

def time : Event → Nat
  | .issue i _ | .settle i _ _ => i

def separate (x y : Event) :=
  (request x).identity ≠ (request y).identity ∧ (request x).effect ≠ (request y).effect

def independent (xs : List Event) : Bool :=
  decide ((xs.map (fun x => (request x).identity)).Nodup ∧
          (xs.map (fun x => (request x).effect)).Nodup)

theorem exactKeys : independent xs = true ↔ xs.Pairwise separate := by
  simp only [independent,decide_eq_true_eq,List.Nodup,List.pairwise_map]
  exact (List.pairwise_and_iff
    (R := fun x y => (request x).identity ≠ (request y).identity)
    (S := fun x y => (request x).effect ≠ (request y).effect)).symm

theorem symmetric (h : separate a b) : separate b a := ⟨Ne.symm h.1,Ne.symm h.2⟩

theorem distinct (h : separate a b) : request a ≠ request b :=
  fun eq => h.1 (congrArg Ticket.identity eq)

theorem prior (h : (request b).effect ≠ a.effect) :
    covered (b :: s) n a e = covered s n a e := by
  cases e with
  | settle => rfl
  | issue i old =>
    by_cases same : old.effect = a.effect
    · have diff : old ≠ request b := fun eq => h ((congrArg Ticket.effect eq).symm.trans same)
      cases b <;> simp only [request] at diff <;> simp [covered,fence,diff]
    · simp [covered,same]

theorem stable (h : separate b e) : permitted (b :: s) e = permitted s e := by
  have neq := distinct h
  obtain ⟨id,op⟩ := h
  cases e with
  | issue i a =>
    have prev : covered (b :: s) i a = covered s i a :=
      funext fun _ => prior op
    rw [permitted,List.all_cons,prev]
    cases b <;> simp only [request] at id op <;> simp [covered,id,op,permitted]
  | settle n a k =>
    cases b <;> simp only [request] at neq <;> simp [permitted,closed,Ne.symm neq]

def check (s : List Event) (n : Nat) (xs : List Event) :=
  independent xs && xs.all fun e => decide (time e = n) && permitted s e

theorem checked : check s n xs = true ↔
    xs.Pairwise separate ∧ ∀ e ∈ xs, time e = n ∧ permitted s e = true := by
  simp only [check,Bool.and_eq_true,exactKeys,List.all_eq_true,decide_eq_true_eq]

theorem permute (h : xs.Perm ys) : check s n xs = check s n ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [checked,h.pairwise_iff symmetric,h.mem_iff]

theorem serial (valid : check s n xs = true) :
    replay s xs = some (xs.reverse ++ s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨pw,all⟩ := checked.mp valid
    obtain ⟨left,right⟩ := List.pairwise_cons.mp pw
    have issued : step s a = some (a::s) := if_pos (all a (by simp)).2
    have rest : check (a::s) n xs = true := by
      apply checked.mpr
      refine ⟨right,fun e m => ?_⟩
      rw [stable (left e m)]
      exact all e (.tail _ m)
    rw [show a::xs = [a] ++ xs by rfl,replay,LogReplay.append]
    change (step s a).bind (fun t => replay t xs) = _
    rw [issued,Option.bind_some,ih rest]
    simp

theorem serialOrder (valid : check s n xs = true) (order : xs.Perm ys) :
    ∃ t, replay s ys = some t ∧ t.Perm (xs.reverse ++ s) := by
  rw [permute order] at valid
  refine ⟨_,serial valid,?_⟩
  exact ((List.reverse_perm ys).trans (order.symm.trans (List.reverse_perm xs).symm)).append_right s

-- Different orders give the same answer to the next dispatch or settlement.
theorem anyOrder {xs ys : List Event} (h : xs.Perm ys) (p : Event → Bool) : xs.any p = ys.any p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,h.mem_iff]

theorem sameDecision (h : xs.Perm ys) (e : Event) : permitted xs e = permitted ys e := by
  cases e with
  | issue n a =>
    have applies : covered xs n a = covered ys n a := by
      funext t
      cases t <;> simp only [covered,anyOrder h]
    simp only [permitted,applies]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,h.mem_iff]
  | settle => simp only [permitted,anyOrder h]

theorem future (valid : check s n xs = true) (order : xs.Perm ys)
    (out : replay s ys = some t) (e : Event) :
    permitted t e = permitted (xs.reverse ++ s) e := by
  obtain ⟨z,ok,same⟩ := serialOrder valid order
  rw [out] at ok
  exact sameDecision ((Option.some.inj ok).symm ▸ same) _

-- The projection below can skip frames without external jobs. Ordinals
-- strictly increase even on a retry after a handover.
structure State where
  lower : Nat
  prior : List Event
  deriving DecidableEq

abbrev Frame := Nat × List Event
def start : State := ⟨0,[]⟩

def commit (s : State) (f : Frame) : Option State :=
  if s.lower ≤ f.1 ∧ f.1 < LogBounds.M-2 ∧ f.2.length ≤ 64 ∧ check s.prior f.1 f.2 = true then
    some ⟨f.1+1,f.2.reverse ++ s.prior⟩
  else none

def safe (s : State) :=
  (∀ e ∈ s.prior, time e < s.lower) ∧
  (∀ j a k, Event.settle j a k ∈ s.prior → ∃ i < j, Event.issue i a ∈ s.prior) ∧
  (∀ a i j, Event.issue i a ∈ s.prior → ∀ k, Event.settle j a k ∈ s.prior → i < j)

theorem atCut (ok : commit s f = some t) (mem : e ∈ f.2) :
    step s.prior e = some (e::s.prior) := by
  simp [commit] at ok
  exact if_pos ((checked.mp ok.1.2.2.2).2 e mem).2

theorem excluded (ok : commit s f = some t)
    (left : x ∈ f.2) (right : y ∈ f.2) (distinctEvents : x ≠ y) :
    separate x y := by
  simp [commit] at ok
  have pairs := (checked.mp ok.1.2.2.2).1
  obtain ⟨i,u⟩ := List.mem_iff_getElem?.mp left
  obtain ⟨j,v⟩ := List.mem_iff_getElem?.mp right
  obtain ⟨p,hx⟩ := List.getElem?_eq_some_iff.mp u
  obtain ⟨q,hy⟩ := List.getElem?_eq_some_iff.mp v
  subst x y
  rcases Nat.lt_trichotomy i j with l | e | r
  · exact List.pairwise_iff_getElem.mp pairs i j p q l
  · subst j; contradiction
  · exact symmetric (List.pairwise_iff_getElem.mp pairs j i q p r)

theorem preserved (before : safe s) (ok : commit s f = some t) : safe t := by
  have fine := ok
  simp [commit] at fine
  obtain ⟨⟨low,_,_,ready⟩,rfl⟩ := fine
  have ord (e) (m : e ∈ f.2) := ((checked.mp ready).2 e m).1
  simp only [safe,List.mem_append,List.mem_reverse]
  constructor
  · rintro e (new | old)
    · rw [ord _ new]; omega
    · have := before.1 _ old; omega
  constructor
  · rintro j a k (current | past)
    · obtain ⟨i,lt,x⟩ := (confirmed (atCut ok current)).1
      exact ⟨i,lt,Or.inr x⟩
    · obtain ⟨i,lt,x⟩ := before.2.1 _ _ _ past
      exact ⟨i,lt,Or.inr x⟩
  · rintro a i j (issued | issued) k (settled | settled)
    · exact (distinct (excluded ok issued settled (by simp)) rfl).elim
    · obtain ⟨l,_,posted⟩ := before.2.1 _ _ _ settled
      exact ((issuedOnce (atCut ok issued) posted) rfl).elim
    · have prev : i < s.lower := before.1 _ issued
      have current : j = f.1 := ord _ settled
      omega
    · exact before.2.2 a i j issued k settled


theorem reachable (before : safe s) (ok : LogReplay.replay commit s fs = some t) : safe t := by
  induction fs generalizing s with
  | nil => cases ok; exact before
  | cons f fs ih =>
    obtain ⟨m,left,right⟩ :=
      LogReplay.committedPrefixes _ s t (before:=[f]) (after:=fs) ok
    exact ih (preserved before left) right

theorem restart (restored : LogReplay.checkedRestore commit start fs checkpoint = some s)
    (ok : commit s f = some t) (issued : Event.issue i a ∈ s.prior)
    (retry : Event.issue n b ∈ f.2) (same : a.effect = b.effect) :
    ∃ j, i < j ∧ j < n ∧ Event.settle j a 3 ∈ s.prior := by
  rw [LogReplay.checkedRestoreExact] at restored
  have invariant := reachable (by simp [safe,start]) restored
  obtain ⟨j,before,settled⟩ := (replacement (atCut ok retry) issued same).2
  exact ⟨j,invariant.2.2 _ _ _ issued _ settled,before,settled⟩

#print axioms exactKeys
#print axioms symmetric
#print axioms distinct
#print axioms prior
#print axioms stable
#print axioms checked
#print axioms permute
#print axioms serial
#print axioms serialOrder
#print axioms anyOrder
#print axioms sameDecision
#print axioms future
#print axioms atCut
#print axioms excluded
#print axioms preserved
#print axioms reachable
#print axioms restart

end Wvn.EffectBatch
