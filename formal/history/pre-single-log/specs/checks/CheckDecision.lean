import Regression
/- §§6.3, 7.2 and 9.1. A finite, executable projection of one decision
   snapshot. Digests, the eligible signer set, verification bits and live
   QualifyScope keys are supplied by their respective earlier checks.
   Each row carries the outcome fields. Never join parts of two rows. -/
namespace Wvn.CheckDecision
open Evidence

structure Key where
  repo : Nat
  checkId : Nat
  spec : Nat
  platform : Nat
  assurance : Bool
  deriving DecidableEq

structure Policy where
  key : Key
  strict : Bool
  narrow : Bool
  diffRelative : Bool
  minimum : Option Nat
  maxAge : Option Nat
  variants : List Nat
  environments : List Nat

structure Snapshot where
  candidate : Nat
  base : Nat
  now : Nat
  scope : Nat
  baseScope : Nat
  generation : Nat
  enrolled : List Nat
  tainted : List Nat
  live : List Key

structure Row where
  key : Key
  verified : Bool
  exit : Nat
  clean : Bool
  complete : Bool
  discovered : Nat
  signer : Nat
  variant : Nat
  strict : Bool
  scope : Nat
  baseScope : Option Nat
  generation : Nat
  env : Nat
  settled : Nat
  root : Nat

def baseDigest (s : Snapshot) :=
  if s.base = s.candidate then s.scope else s.baseScope

def expected (p : Policy) (s : Snapshot) : Option Nat :=
  if p.diffRelative then some (baseDigest s) else none

def under (n : Nat) (bound : Option Nat) : Bool :=
  match bound with
  | none => true
  | some cap => decide (n ≤ cap)

theorem underIff (n : Nat) (bound : Option Nat) :
    under n bound = true ↔ ∀ m, bound = some m → n ≤ m := by
  cases bound <;> simp [under]

theorem minimumIff (n : Nat) (bound : Option Nat) :
    bound.getD 0 ≤ n ↔ ∀ m, bound = some m → m ≤ n := by
  cases bound <;> simp

-- Numbered to match §6.3. Conditions 1–10 apply even at the exact root.
def firstTen (p : Policy) (s : Snapshot) (r : Row) : Bool :=
  decide (r.verified = true ∧ r.exit = 0 ∧ r.clean = true ∧ r.complete = true ∧
          p.minimum.getD 0 ≤ r.discovered) &&
  decide (r.signer ∈ s.enrolled ∧ r.signer ∉ s.tainted) &&
  decide (r.key.repo = p.key.repo ∧ r.key.checkId = p.key.checkId ∧ r.key.spec = p.key.spec) &&
  decide (r.key.assurance = p.key.assurance ∧ r.key.platform = p.key.platform ∧ r.variant ∈ p.variants) &&
  decide (r.strict = p.strict) &&
  decide (r.scope = s.scope) &&
  decide (r.baseScope = expected p s) &&
  decide (r.generation = s.generation) &&
  decide (r.env ∈ p.environments) &&
  decide (r.settled ≤ s.now) && under (s.now - r.settled) p.maxAge

def accepts (p : Policy) (s : Snapshot) (r : Row) :=
  firstTen p s r && decide (r.root = s.candidate ∨ (p.strict = true ∧ p.key ∈ s.live))

def satisfied (p : Policy) (s : Snapshot) (rows : List Row) := rows.any (accepts p s)
def window (p : Policy) (s : Snapshot) (rows : List Row) :=
  p.narrow && p.strict && satisfied p s rows

def elide (p : Policy) (a b : Snapshot) (rows : List Row) :=
  p.narrow && p.strict && decide (p.key ∈ a.live ∧ p.key ∈ b.live) &&
    rows.any fun r => accepts p a r && accepts p b r

-- Interpret the native projection in Evidence. The legacy derived
-- execution facts (project, operation, recipe, staging) are fixed to
-- the same normalized values. They are not fields of ReceiptPayload.
def check (p : Policy) : Check :=
  ⟨p.key.checkId,0,p.key.platform,fun x => x ∈ p.variants,0,0,p.strict,p.key.spec,
   p.diffRelative,0,fun x => x ∈ p.environments,p.maxAge,p.key.assurance,p.minimum⟩

def binding (r : Row) : Binding :=
  ⟨r.key.repo,r.strict,r.key.spec,r.scope,r.root,r.baseScope,r.generation⟩

def receipt (r : Row) : Receipt :=
  ⟨r.signer,0,r.key.assurance,r.key.platform,r.variant,some 0,0,some (binding r),0,
   some r.env,r.settled,r.key.checkId,r.discovered⟩

def context (p : Policy) (s : Snapshot) (r : Row) : Context :=
  ⟨p.key.repo,s.candidate,s.base,s.now,fun _ => r.verified = true,
   fun _ _ _ signer => signer ∈ s.enrolled,
   fun _ => r.exit = 0 ∧ r.clean = true ∧ r.complete = true,
   fun t _ => if t = s.candidate then s.scope else s.baseScope,
   fun _ _ _ => 0,fun _ _ => s.generation,fun _ signer => signer ∈ s.tainted⟩

def Eligible (p : Policy) (s : Snapshot) (r : Row) :=
  Matches (context p s r) (check p) (receipt r) (binding r) ∧
  (r.root ≠ s.candidate → p.key ∈ s.live)

variable {p : Policy} {a b s : Snapshot} {r : Row} {rows : List Row}

theorem correct : accepts p s r = true ↔ Eligible p s r := by
  simp only [accepts,firstTen,Bool.and_eq_true,decide_eq_true_eq,minimumIff,underIff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sig,exit,clean,full,min⟩,signer,clear⟩,repo,uuid,spec⟩,tier,plat,variant⟩,
                strict⟩,scope⟩,base⟩,generation⟩,env⟩,past⟩,age⟩,qual⟩
    refine ⟨⟨sig,⟨signer,rfl⟩,⟨exit,clean,full⟩,⟨tier,plat,variant⟩,⟨rfl,rfl⟩,
      ⟨rfl,repo,strict,spec,generation⟩,?_,?_,base,rfl,⟨_,rfl,env⟩,⟨⟨past,age⟩,clear⟩,⟨uuid,min⟩⟩,?_⟩
    · simpa [context,check,binding] using scope
    · intro h
      change p.strict = false at h
      exact qual.resolve_right (fun k => Bool.false_ne_true (h.symm.trans k.1))
    · exact fun away => (qual.resolve_left away).2
  · rintro ⟨m,live⟩
    obtain ⟨f,same,env⟩ := m.env
    obtain rfl : r.env = f := Option.some.inj same
    obtain ⟨_,repo,strict,spec,generation⟩ := m.bound
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m.signed,m.execution.1,m.execution.2.1,m.execution.2.2,m.native.2⟩,
      m.signer.1,m.timely.2⟩,repo,m.native.1,spec⟩,m.platform⟩,strict⟩,?_⟩,m.base⟩,generation⟩,
      env⟩,m.timely.1.1⟩,m.timely.1.2⟩,?_⟩
    · simpa [context,check,binding] using m.scope
    · by_cases same : r.root = s.candidate
      · exact .inl same
      refine .inr ⟨?_,live same⟩
      cases h : p.strict with
      | false => exact False.elim (same (m.full h))
      | true => rfl

theorem anyRow : satisfied p s rows = true ↔ ∃ r ∈ rows, Eligible p s r := by
  simp [satisfied,correct]

theorem reuse : window p s rows = true ↔
    p.narrow = true ∧ p.strict = true ∧ ∃ r ∈ rows, Eligible p s r := by
  simp [window,anyRow,and_assoc]

theorem singleRow : elide p a b rows = true ↔
    p.narrow = true ∧ p.strict = true ∧ p.key ∈ a.live ∧ p.key ∈ b.live ∧
      ∃ r ∈ rows, Eligible p a r ∧ Eligible p b r := by
  simp [elide,List.any_eq_true,correct,and_assoc]

theorem sameInputs (ok : elide p a b rows = true) :
    a.scope = b.scope ∧ expected p a = expected p b ∧ a.generation = b.generation := by
  obtain ⟨_,_,_,_,r,_,first,last⟩ := singleRow.mp ok
  have l : r.scope = a.scope := by simpa [context,binding] using first.1.scope
  have t : r.scope = b.scope := by simpa [context,binding] using last.1.scope
  have ba : r.baseScope = expected p a := first.1.base
  have bb : r.baseScope = expected p b := last.1.base
  have ga : r.generation = a.generation := first.1.bound.2.2.2.2
  have gb : r.generation = b.generation := last.1.bound.2.2.2.2
  exact ⟨l.symm.trans t,ba.symm.trans bb,ga.symm.trans gb⟩

-- The snapshot's qualified key set is a projection of actual retained
-- parity evidence. Introduction and driver checks remain policy obligations.
def Registered (g : QualifiedLanding.Registry) (n : Nat) (p : Policy) (s : Snapshot) :=
  let v := g.configuration n (check p)
  QualifiedLanding.driver g v ∧ v.repo = p.key.repo ∧ v.spec = p.key.spec ∧
  (g.scopeRun v).id = p.key.checkId ∧ (g.scopeRun v).platform = p.key.platform ∧
  (g.scopeRun v).protectedRun = p.key.assurance ∧
  (p.key ∈ s.live ↔ ∃ pair, QualifiedLanding.Passed g v pair) ∧
  (g.introduced n (check p) → p.key ∈ s.live)

theorem selection (reg : Registered g n p s) :
    accepts p s r = true ↔
    QualifiedLanding.selected g n (context p s r) (check p) (receipt r) := by
  obtain ⟨driver,repo,spec,id,plat,tier,live,intro⟩ := reg
  rw [correct]
  constructor
  · rintro ⟨m,cross⟩
    exact ⟨driver,repo,spec,id,plat,tier,_,m,fun h => live.mp (h.elim cross intro)⟩
  · rintro ⟨_,_,_,_,_,_,w,m,need⟩
    have same : binding r = w := Option.some.inj m.bound.1
    subst w
    exact ⟨m,fun h => live.mpr (need (.inl h))⟩

theorem regression (left : Registered g n p a) (right : Registered g n p b)
    (ok : elide p a b rows = true) :
    ∃ r ∈ rows, Regression.Elide g n (fun c => c = check p ∧ p.narrow = true)
      (check p) (receipt r) (context p a r) (context p b r) := by
  obtain ⟨narrow,strict,live,_,r,member,x,y⟩ := singleRow.mp ok
  exact ⟨r,member,strict,⟨rfl,narrow⟩,left.2.2.2.2.2.2.1.mp live,
    (selection left).mp (correct.mpr x),(selection right).mp (correct.mpr y)⟩

#print axioms underIff
#print axioms minimumIff
#print axioms correct
#print axioms anyRow
#print axioms reuse
#print axioms singleRow
#print axioms sameInputs
#print axioms selection
#print axioms regression
end Wvn.CheckDecision
