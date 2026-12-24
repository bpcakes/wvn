import Service
/- Observe a request or a positive have_check at time t. A suffix may include
   other sessions, publications, SeedPacks, failures and Landings.
   Disaster restore is outside this same-lineage theorem. -/
namespace Wvn.Continuity
open Service Store Graph Publication

variable {P : Type} {edge : Nat → Nat → Prop} {inside : P → Nat → Prop}
variable {tree : Nat → Nat} {s t u : State P}

inductive Suffix (edge : Nat → Nat → Prop) (inside : P → Nat → Prop)
    (tree : Nat → Nat) (s : State P) : State P → Prop where
  | start : Suffix edge inside tree s s
  | step {x y : State P} (h : Suffix edge inside tree s x) (a : Action edge inside tree x y) :
      Suffix edge inside tree s y

structure Preserved (s t : State P) : Prop where
  roots : ∀ b, s.world.idx.roots b → t.world.idx.roots b
  records : ∀ k pair, s.db.records k = some pair → t.db.records k = some pair
  sessions : Session.Later s.ledger t.ledger

theorem advance (before : Preserved s t) (step : Action edge inside tree t u) : Preserved s u := by
  cases step with
  | hold => exact before
  | storage _ same _ _ =>
    exact ⟨by simp only [same]; exact before.roots,before.records,before.sessions⟩
  | seed | bootstrap | land =>
    exact ⟨before.roots,before.records,before.sessions⟩
  | session move =>
    exact ⟨before.roots,before.records,.next before.sessions move⟩
  | publish req _ _ _ unused _ _ _ _ _ =>
    refine ⟨fun _ h => .inl (before.roots _ h),?_,.next before.sessions (.consumeRow _ _)⟩
    intro k pair row
    have old := before.records k pair row
    have diff : k ≠ req.key := by
      intro eq
      rw [eq,unused] at old
      contradiction
    simp [commit,Publication.insert,old,diff]

theorem continuous (history : Service.History edge inside tree s)
    (later : Suffix edge inside tree s t) :
    Service.History edge inside tree t ∧ Preserved s t := by
  induction later with
  | start => exact ⟨history,fun _ h => h,fun _ _ h => h,.start⟩
  | step _ a ih => exact ⟨.step ih.1 a,advance ih.2 a⟩

theorem replay (history : Service.History edge inside tree s)
    (later : Suffix edge inside tree s t) {q : Publication.Input}
    (admitted : q.authorized) {digest bytes : Nat}
    (original : s.db.records q.req.key = some (digest,bytes)) :
    Publication.decide t.db q =
      (t.db, if digest = q.req.hash then .accepted bytes else .conflict) ∧
    ∃ r, (q.req.key,r) ∈ t.db.log ∧ Decision.Bytes edge inside t.world (tree r) := by
  obtain ⟨new,inv⟩ := continuous history later
  have row := inv.records _ _ original
  exact ⟨Publication.retryFirst admitted row,Joint.recordedReadable (always new).publications row⟩

theorem active (later : Suffix edge inside tree s t) (present : s.world.idx.active p) :
    t.world.idx.active p := by
  induction later with
  | start => exact present
  | step _ a ih => exact appendOnly a ih

-- Membership is filtered by the published Repository base and by a
-- currently readable path witnessing this BlobId. The result is a pure
-- observation. It conveys no subsequent authority to read or mutate.
def haveCheck (s : State P) (inside : P → Nat → Prop)
    (allowed : Nat → Nat → Prop) (atPath : Nat → Nat → Nat → Prop)
    (repo base blob : Nat) :=
  logged s.db repo base ∧ (∃ p, allowed repo p ∧ atPath repo p blob) ∧
  Index.Has inside s.world.idx.active blob

theorem filtered {allow paths : Nat → Nat → Prop} {repo base b : Nat}
    (hidden : ∀ p, paths p b → ¬allow repo p) :
    ¬haveCheck s inside allow (fun _ => paths) repo base b := by
  rintro ⟨_,⟨p,yes,hit⟩,_⟩
  exact hidden p hit yes

theorem stateless (history : Service.History edge inside tree s)
    (later : Suffix edge inside tree s t)
    (yes : haveCheck s inside allowed atPath repo base b) :
    ReadableAt inside t.world b := by
  obtain ⟨_,_,p,present,hit⟩ := yes
  have inv := (Joint.joint (always (continuous history later).1).publications).history
  have ok := (allHistories inv).physical p
  have kept := active later present
  exact ⟨p,kept,hit,ok.durable (.inl kept),ok.excluded (.inl kept)⟩

theorem noReopen (history : Service.History edge inside tree s)
    (later : Suffix edge inside tree s t) {i : Nat} (used : s.ledger.used i)
    (gone : s.ledger.rows i = none) : ¬ t.db.sessions i ∧ ¬ ∃ r, Session.live t.ledger i r := by
  obtain ⟨new,inv⟩ := continuous history later
  have absent := (Session.consumptionFinal inv.sessions used gone).2
  rw [(always new).rows]
  simp [Session.live,tracked,absent]

#print axioms advance
#print axioms continuous
#print axioms replay
#print axioms active
#print axioms filtered
#print axioms stateless
#print axioms noReopen
end Wvn.Continuity
