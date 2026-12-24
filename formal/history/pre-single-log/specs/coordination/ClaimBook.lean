import ReplayDomain
/- sharded WIRE-REP-06, sharded PROJ-06. One Repository. Retain every confirmed
   event, including releases, and index the imported subrelation in
   both directions. No assumption of an existing Format-1 bijection. -/
namespace Wvn.ClaimBook
open Coordination ClaimReplay WireCbor WireAtoms

structure Event where
  id : Nat
  source : Option (ExternalId × Claim)
  deriving DecidableEq

def read : Data → Option Event
  | .array [.nat tag,p@(.array (.text id::rest))] => do
    guard (FrameWire.repository tag p)
    match tag,rest with
    | 5,[_,_,.text thread,_,_,_,_,.nat g,.nat fence,.text ext] =>
      return ⟨name id,some ((name ext,g),⟨name thread,name id,g,fence⟩)⟩
    | 5,_ | 6,_ | 7,_ => return ⟨name id,none⟩
    | _,_ => none
  | _ => none

structure Index where
  seen : Nat → Bool
  byId : ExternalId → Option Claim
  byClaim : Claim → Option ExternalId

def empty : Index := ⟨fun _ => false, fun _ => none, fun _ => none⟩
def valid (s : Index) :=
  ∀ c i, (s.byClaim c = some i ↔ s.byId i = some c) ∧ (s.byId i = some c → s.seen c.event = true)

theorem base : valid empty := by simp [valid,empty]

def mapping (s : Index) (ok : valid s) : Mapping :=
  ⟨s.byId,s.byClaim,fun c i => (ok c i).1.mp⟩

def insert (s : Index) (e : Event) : Option Index := do
  guard (s.seen e.id = false)
  let ids := fun k => decide (k = e.id) || s.seen k
  match e.source with
  | none => some {s with seen := ids}
  | some (i,c) =>
    guard (c.event = e.id ∧ c.generation = i.2 ∧ s.byId i = none ∧ s.byClaim c = none)
    return ⟨ids,fun key => if key = i then some c else s.byId key,
                fun owner => if owner = c then some i else s.byClaim owner⟩

structure Grows (a b : Index) : Prop where
  events : ∀ id, a.seen id = true → b.seen id = true
  legacy : ∀ i c, a.byId i = some c → b.byId i = some c

theorem one (good : valid s) (h : insert s e = some t) :
    valid t ∧ Grows s t ∧ t.seen e.id = true := by
  unfold insert at h
  by_cases unusedId : s.seen e.id = false
  case neg => simp [guard,unusedId,Option.bind_eq_some_iff] at h
  simp [guard,unusedId] at h
  cases hs : e.source with
  | none =>
    rw [hs] at h
    cases Option.some.inj h
    exact ⟨fun c i => ⟨(good c i).1,fun found => by simp [(good c i).2 found]⟩,
      ⟨fun id hit => by simp [hit],fun _ _ h => h⟩,by simp⟩
  | some p =>
    obtain ⟨i,c⟩ := p
    rw [hs] at h
    simp [Option.bind_eq_some_iff] at h
    obtain ⟨⟨eid,_,free,unused⟩,rfl⟩ := h
    refine ⟨?_,⟨fun _ found => by simp [found],?_⟩,by simp⟩
    · intro d j
      by_cases source : j = i
      · subst j
        by_cases dest : d = c
        · subst d; simp [eid]
        · have miss : s.byClaim d ≠ some i := by unfold Ne; rw [(good d i).1,free]; simp
          simp [dest,Ne.symm dest,miss]
      · by_cases dest : d = c
        · subst d
          have miss : s.byId j ≠ some c := by unfold Ne; rw [← (good c j).1,unused]; simp
          simp [source,Ne.symm source,miss]
        · simp [source,dest,(good d j).1]
          intro hit
          exact Or.inr ((good d j).2 hit)
    · intro j d found
      have ne : j ≠ i := fun same => by subst j; simp [free] at found
      simp [ne,found]

def replay (s : Index) : List Event → Option Index
  | [] => some s
  | e::es => (insert s e).bind (fun t => replay t es)

theorem all (good : valid s) (ok : replay s es = some t) : valid t ∧ Grows s t := by
  induction es generalizing s with
  | nil =>
    cases Option.some.inj ok
    exact ⟨good,⟨fun _ h => h,fun _ _ h => h⟩⟩
  | cons e es ih =>
    rw [replay,Option.bind_eq_some_iff] at ok
    obtain ⟨u,first,tail⟩ := ok
    obtain ⟨gu,more,_⟩ := one good first
    obtain ⟨gt,last⟩ := ih gu tail
    exact ⟨gt,⟨fun id h => last.events _ (more.events id h),
      fun i c h => last.legacy _ _ (more.legacy i c h)⟩⟩

theorem cut : replay s (a ++ b) = (replay s a).bind (fun x => replay x b) := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih => simp [replay,ih,Option.bind_assoc]

theorem permanent (ok : replay empty es = some s)
    (accepted : replay s later = some t) (prior : s.byClaim c = some i) :
    t.byId i = some c ∧ t.byClaim c = some i := by
  have good := (all base ok).1
  obtain ⟨validT,ext⟩ := all good accepted
  have same := ext.legacy i c ((good c i).1.mp prior)
  exact ⟨same,(validT c i).1.mpr same⟩

theorem noAlias (ok : replay empty es = some s)
    (left : s.byClaim c = some i) (right : s.byClaim d = some i) : c = d :=
  mapped (mapping s (all base ok).1) left right

theorem noDuplicate (prior : s.seen e.id = true) : insert s e = none := by
  simp [insert,guard,prior]

def inspect (rows : List Data) (ext : String) (gen : Nat) (id : String) : Option (Bool × Bool) := do
  let s ← replay empty (← rows.mapM read)
  let key := (name ext,gen)
  return (s.seen (name id),(s.byId key).any fun c =>
    decide (c.event = name id ∧ s.byClaim c = some key))

#print axioms base
#print axioms one
#print axioms all
#print axioms cut
#print axioms permanent
#print axioms noAlias
#print axioms noDuplicate
end Wvn.ClaimBook
