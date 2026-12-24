import ClockAuthority
import ScopeDisclosure

/- PS-CORE-03. Only a full store can classify every slot. A hidden
   Repository action cannot be an AdvanceClock quorum (global singleton).
   Keep the 24-hour bound and carry the present interval to the next
   step even when the consecutive-jump test was skipped here. -/
namespace Wvn.FilteredClock
open ClockCut (Authority Point append longJump)
open ScopeDisclosure (Cell)

structure Cursor where
  prior : Point
  hidden : Bool
  deriving DecidableEq

def withheld : Cell → Bool
  | .stub _ => true
  | .openEntry _ => false

def point (s : Cursor) (hidden : Bool) : Point :=
  {s.prior with long := s.prior.long && !s.hidden && !hidden}

def step (s : Cursor) (now : Nat) (hidden : Bool) (authority : Authority) :
    Option Cursor := do
  guard (hidden = false ∨ authority ≠ .advance)
  let current ← append (point s hidden) now (if hidden then .client else authority)
  return ⟨current,hidden⟩

def observe (s : Cursor) (now : Nat) (slots : List Cell) (auth : Authority) :=
  step s now (slots.any withheld) auth

theorem full (s : Point) :
    step ⟨s,false⟩ t false a = (append s t a).map fun v => ⟨v,false⟩ := by
  simp [step,point,guard]
  cases append s t a <;> rfl

theorem retained (ok : step s t b k = some u) :
    u.hidden = b ∧ u.prior.long = longJump s.prior t ∧
    u.prior.len = s.prior.len+1 ∧ u.prior.clock = t ∧ s.prior.clock ≤ t := by
  simp [step,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,x,h,rfl⟩ := ok
  have monotone := (ClockCut.bounds h).2.2.2.1
  cases (ClockCut.commit.mp h).2
  exact ⟨rfl,rfl,rfl,rfl,monotone⟩

theorem limit (ok : step s t true k = some u) (live : s.prior.len ≠ 0) :
    t ≤ s.prior.clock+86400000 ∧ k ≠ .advance := by
  simp [step,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨no,x,h,_⟩ := ok
  exact ⟨(ClockCut.ordinary h live (by decide)).1,no⟩

theorem automatic (ok : step s t false .automatic = some u) (live : s.prior.len ≠ 0) :
    t ≤ s.prior.clock+3600000 := by
  simp [step,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨x,h,_⟩ := ok
  exact (ClockCut.ordinary h live (by decide)).2.1 rfl

theorem included (ok : append s t a = some u) (global : a = .advance → nowHidden = false) :
    step ⟨s,priorHidden⟩ t nowHidden a = some ⟨u,nowHidden⟩ := by
  obtain ⟨good,rfl⟩ := ClockCut.commit.mp ok
  have yes : ClockCut.allowed (point ⟨s,priorHidden⟩ nowHidden) t
      (if nowHidden then .client else a) = true := by
    cases nowHidden <;> cases priorHidden <;> cases a <;>
      simp_all [point,ClockCut.allowed,longJump,ClockCut.signedAdmin] <;> grind
  have g : nowHidden = false ∨ a ≠ .advance :=
    if h : a = .advance then .inl (global h) else .inr h
  simp [step,guard,g,append,yes]
  rfl

theorem resumes :
    step ⟨⟨1,0,false⟩,false⟩ 50000000 true .client =
      some ⟨⟨2,50000000,true⟩,true⟩ ∧
    step ⟨⟨2,50000000,true⟩,true⟩ 100000000 false .client =
      some ⟨⟨3,100000000,true⟩,false⟩ ∧
    step ⟨⟨3,100000000,true⟩,false⟩ 150000000 false .client = none := by decide

def entries (xs : List Cell) :=
  xs.filterMap fun
    | .openEntry e => some e.body
    | .stub _ => none

-- Admin is evidence of a live GlobalAdmin command verified at this
-- clock. The full command verifier handles votes and covered prefixes.
def classified (xs : List Cell) (admin : Bool) : Option Authority := do
  guard (0 < xs.length ∧ xs.length ≤ 64)
  let es := entries xs
  if es.any LogSchemas.overrideClock then
    guard (admin ∧ xs.length = 1 ∧ (ClockAuthority.votes es).isSome)
    return .advance
  if xs.any withheld then return .client
  if es.all ClockAuthority.automatic then return .automatic
  if admin && !(es.flatMap ClockAuthority.rootSlots).isEmpty then return .admin
  return .client

def project (s : Cursor) (now : Nat) (slots : List Cell) (admin : Bool) : Option Cursor := do
  let tier ← classified slots admin
  observe s now slots tier

theorem visibleOnly (es : List EntryMerkle.Item) :
    entries (es.map .openEntry) = es.map (·.body) ∧
    ((es.map .openEntry : List Cell).any withheld) = false := by
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    simp only [entries,List.map_cons,List.filterMap_cons,List.any_cons,withheld]
    exact ⟨congrArg (List.cons e.body) ih.1,ih.2⟩

theorem derives (ok : project s t slots admin = some u) :
    u.hidden = slots.any withheld ∧ u.prior.long = longJump s.prior t ∧
    u.prior.len = s.prior.len+1 ∧ u.prior.clock = t ∧ s.prior.clock ≤ t := by
  obtain ⟨k,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  exact retained ok

#print axioms full
#print axioms retained
#print axioms limit
#print axioms automatic
#print axioms included
#print axioms resumes
#print axioms visibleOnly
#print axioms derives

end Wvn.FilteredClock
