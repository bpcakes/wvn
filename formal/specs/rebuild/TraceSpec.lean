/- §11.2. Safety for a single projected event stream. The total
   projection, faithful event capture and the simulation proof must be
   supplied by each concrete machine. Finite traces imply no fairness. -/
namespace Wvn.TraceSpec

inductive Reason where
  | cacheHit | telemetryFlush | idleHeartbeat | readOnlyQuery | ignoredNoOpInput
  deriving DecidableEq

inductive Tag (A : Type) where
  | action (a : A)
  | stutter (reason : Reason)

def name : Reason → String
  | .cacheHit => "CacheHit"
  | .telemetryFlush => "TelemetryFlush"
  | .idleHeartbeat => "IdleHeartbeat"
  | .readOnlyQuery => "ReadOnlyQuery"
  | .ignoredNoOpInput => "IgnoredNoOpInput"

theorem names (a b : Reason) : name a = name b ↔ a = b := by
  cases a <;> cases b <;> decide

structure Event (S A : Type) where
  before : S
  tag : Tag A
  after : S

structure Machine (S A : Type) where
  init : S → Prop
  step : S → A → S → Prop

variable {S C A : Type}

def allowed (m : Machine S A) (s : S) (tag : Tag A) (t : S) :=
  match tag with
  | .action a => s ≠ t ∧ m.step s a t
  | .stutter _ => s = t

inductive Path (m : Machine S A) : S → List (Event S A) → S → Prop where
  | empty : Path m s [] s
  | next (edge : allowed m s tag t) (tail : Path m t xs u) :
      Path m s (⟨s,tag,t⟩ :: xs) u

def Accepts (m : Machine S A) (s : S) (xs : List (Event S A)) (t : S) :=
  m.init s ∧ Path m s xs t

theorem join (left : Path m s xs t) (right : Path m t ys u) :
    Path m s (xs ++ ys) u := by
  induction left with
  | empty => exact right
  | next edge _ ih => exact .next edge (ih right)

theorem split (path : Path m s (xs ++ ys) u) : ∃ t, Path m s xs t ∧ Path m t ys u := by
  induction xs generalizing s with
  | nil => exact ⟨_,.empty,path⟩
  | cons e es ih =>
    cases path with
    | next edge tail =>
      obtain ⟨t,left,right⟩ := ih tail
      exact ⟨t,.next edge left,right⟩

theorem prefixSafety {m : Machine S A} {inv : S → Prop} (ok : Accepts m s (xs ++ ys) u)
    (start : ∀ i, m.init i → inv i)
    (preserved : ∀ i a j, inv i → m.step i a j → inv j) :
    ∃ t, inv t ∧ Path m s xs t ∧ Path m t ys u := by
  obtain ⟨t,earlier,later⟩ := split ok.2
  refine ⟨t,?_,earlier,later⟩
  have running : ∀ i es j, Path m i es j → inv i → inv j := by
    intro i es j h
    induction h with
    | empty => exact id
    | @next a tag b _ _ edge _ ih =>
      intro valid
      apply ih
      cases tag with
      | action k => exact preserved a k b valid edge.2
      | stutter _ => exact (show a = b from edge) ▸ valid
  exact running _ _ _ earlier (start _ ok.1)

theorem hiddenOnly (ok : allowed m s tag s) : ∃ r, tag = .stutter r := by
  cases tag with
  | stutter why => exact ⟨why,rfl⟩
  | action a => exact (ok.1 rfl).elim

theorem actionOnly (ok : allowed m s tag t) (diff : s ≠ t) :
    ∃ a, tag = .action a ∧ m.step s a t := by
  cases tag with
  | stutter _ => exact False.elim (diff ok)
  | action a => exact ⟨a,rfl,ok.2⟩

theorem unchanged (m : Machine S A) (s : S) (why : Reason) :
    allowed m s (.stutter why) s := rfl

-- This relation does not infer concrete identity from a digest.
structure Refinement (m : Machine S A) (C : Type) where
  alpha : C → S
  initial : C → Prop
  step : C → Tag A → C → Prop
  starts : ∀ c, initial c → m.init (alpha c)
  simulates : ∀ c tag d, step c tag d → allowed m (alpha c) tag (alpha d)

inductive Run {m : Machine S A} (r : Refinement m C) : C → List (Event C A) → C → Prop where
  | empty : Run r c [] c
  | next (taken : r.step c tag d) (rest : Run r d es e) :
      Run r c (⟨c,tag,d⟩ :: es) e

def project (alpha : C → S) (e : Event C A) : Event S A :=
  ⟨alpha e.before,e.tag,alpha e.after⟩

theorem simulate (r : Refinement m C) (ok : Run r c es d) :
    Path m (r.alpha c) (es.map (project r.alpha)) (r.alpha d) := by
  induction ok with
  | empty => exact .empty
  | next taken _ ih => exact .next (r.simulates _ _ _ taken) ih

theorem reverse (r : Refinement m C) (initial : r.initial c) (ok : Run r c es d) :
    Accepts m (r.alpha c) (es.map (project r.alpha)) (r.alpha d) :=
  ⟨r.starts _ initial,simulate r ok⟩

theorem forward (r : Refinement m C)
    (realize : ∀ c tag t, allowed m (r.alpha c) tag t →
      ∃ d, r.step c tag d ∧ r.alpha d = t)
    (path : Path m s es t) (same : r.alpha c = s) :
    ∃ events d, Run r c events d ∧ events.map (project r.alpha) = es ∧ r.alpha d = t := by
  induction path generalizing c with
  | empty => exact ⟨[],c,.empty,rfl,same⟩
  | @next s tag u _ _ edge _ ih =>
    obtain ⟨d,taken,eq⟩ := realize c tag u (same.symm ▸ edge)
    obtain ⟨events,e,h,rest,last⟩ := ih eq
    exact ⟨_,e,.next taken h,by simp [project,rest,same,eq],last⟩

#print axioms names
#print axioms join
#print axioms split
#print axioms prefixSafety
#print axioms hiddenOnly
#print axioms actionOnly
#print axioms unchanged
#print axioms simulate
#print axioms reverse
#print axioms forward

end Wvn.TraceSpec
