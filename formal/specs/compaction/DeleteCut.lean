import IncarnationCode

/- A candidate refinement of PS-MUT-GC-01. Model one immutable object
   with an arbitrary number of submitted but unresolved Pack PUTs and
   JournalFrame publications. A disposition is durable only after the
   actual conditional write is known. A stale local timer is not a result.
   Unknown operations remain outstanding on restart. -/
namespace Wvn.DeleteCut
open LogBounds LogReplay

structure State where
  puts : Nat
  offers : Nat
  present : Bool
  active : Bool
  intent : Bool
  done : Bool
  deriving DecidableEq

def initial (requests : Nat) : State := ⟨requests,0,false,false,false,false⟩

inductive Op where
  | delivered
  | drained
  | offer
  | win
  | lose
  | retire
  | mark
  | remove
  | answer (outcome : Nat)
  | crash
  deriving DecidableEq

-- The per-object preconditions for Mark also include an age or retirement
-- decision which is independent of the two drains proved here.
structure Rule where
  checkPuts : Bool
  checkOffers : Bool

def both : Rule := ⟨true,true⟩
def drained (policy : Rule) (s : State) :=
  (!policy.checkPuts || s.puts == 0) && (!policy.checkOffers || s.offers == 0)

def step (policy : Rule) (s : State) : Op → Option State
  | .delivered => if 0 < s.puts then some { s with puts := s.puts-1, present := true } else none
  | .drained => if 0 < s.puts then some { s with puts := s.puts-1 } else none
  | .offer => if !s.intent && !s.active && s.present && canAdd s.offers 1
      then some { s with offers := s.offers+1 } else none
  | .win => if 0 < s.offers then some { s with offers := s.offers-1, active := true } else none
  | .lose => if 0 < s.offers then some { s with offers := s.offers-1 } else none
  | .retire => if s.active then some { s with active := false } else none
  | .mark => if !s.active && !s.intent && drained policy s then some { s with intent := true } else none
  | .remove => if s.intent && !s.done then some { s with present := false } else none
  | .answer outcome => if s.intent ∧ s.present = false ∧ outcome ≤ 1
      then some { s with done := true } else none
  | .crash => some s

def safe (s : State) :=
  (s.active = true → s.present = true) ∧ (0 < s.offers → s.present = true) ∧
  (s.intent = true → s.puts = 0 ∧ s.offers = 0 ∧ s.active = false) ∧
  (s.done = true → s.intent = true ∧ s.present = false)

theorem beginSafe (n : Nat) : safe (initial n) := by simp [safe,initial]

theorem invariant (was : safe s) (action : step both s op = some t) : safe t := by
  cases op <;> simp [step,both,drained] at action
  all_goals first | (obtain ⟨guard,rfl⟩ := action) | subst t
  all_goals simp only [safe] at *
  all_goals grind

theorem arbitrary (h : replay (step both) s xs = some t) (was : safe s) : safe t := by
  induction xs generalizing s with
  | nil => simp [replay] at h; exact h ▸ was
  | cons op xs ih =>
    obtain ⟨m,left,right⟩ := committedPrefixes (step both) s t (before := [op]) (after := xs) h
    exact ih right (invariant was (show step both s op = some m from left))

theorem removal (h : replay (step both) (initial n) xs = some t)
    (confirmed : t.done = true) : t.present = false ∧ t.offers = 0 ∧ t.puts = 0 ∧ t.active = false := by
  obtain ⟨_,_,pending,concluded⟩ := arbitrary h (beginSafe _)
  have f := concluded confirmed
  have x := pending f.1
  exact ⟨f.2,x.2.1,x.1,x.2.2⟩

theorem stable (h : step both s op = some t) (known : s.done = true) : t.done = true := by
  cases op <;> simp [step] at h
  all_goals first | (obtain ⟨_,rfl⟩ := h) | subst t
  all_goals first | exact known | rfl

theorem protectedForever (h : replay (step both) (initial n) xs = some s)
    (known : s.done = true) (next : replay (step both) s ys = some t) :
    t.done = true ∧ t.present = false := by
  have forever : ∀ s, s.done = true → replay (step both) s ys = some t → t.done = true := by
    clear h known next
    induction ys with
    | nil => intro p yes eq; simp [replay] at eq; exact eq ▸ yes
    | cons a xs ih =>
      intro p yes steps
      obtain ⟨m,left,right⟩ := committedPrefixes (step both) p t (before := [a]) (after := xs) steps
      exact ih m (stable (show step both p a = some m from left) yes) right
  have done := forever s known next
  exact ⟨done,((arbitrary next (arbitrary h (beginSafe n))).2.2.2 done).2⟩

theorem noPending (h : step both s .mark = some t) : s.offers = 0 ∧ s.puts = 0 ∧ s.active = false := by
  simp [step,drained,both] at h
  grind

theorem lostResponse : step both ⟨1,0,true,false,false,false⟩ .mark = none ∧
    step both ⟨0,1,true,false,false,false⟩ .mark = none := by decide

theorem latePut :
    replay (step ⟨false,true⟩) (initial 2)
      [.delivered,.mark,.remove,.answer 0,.crash,.delivered] =
        some ⟨0,0,true,false,true,true⟩ ∧ ¬safe ⟨0,0,true,false,true,true⟩ := by unfold safe; decide

theorem lateWin :
    replay (step ⟨true,false⟩) (initial 1)
      [.delivered,.offer,.crash,.mark,.remove,.answer 0,.win] =
        some ⟨0,0,false,true,true,true⟩ ∧ ¬safe ⟨0,0,false,true,true,true⟩ := by unfold safe; decide

theorem leaseGap : PackLifecycle.live 0 1800000 100 = true ∧
    PackLifecycle.old 1 86400002 = true ∧ PackLifecycle.live 0 1800000 86400002 = false := by decide

#print axioms beginSafe
#print axioms invariant
#print axioms arbitrary
#print axioms removal
#print axioms stable
#print axioms protectedForever
#print axioms noPending
#print axioms lostResponse
#print axioms latePut
#print axioms lateWin
#print axioms leaseGap

end Wvn.DeleteCut
