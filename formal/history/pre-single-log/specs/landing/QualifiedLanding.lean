import PolicyCut
/- §§6.1–6.3 and 7.3. Qualification of scope reuse is a condition on
   the particular Receipt selected by each policy. The policy's chosen
   Version, the global Revision to Tree map, the recorded execution
   contexts, discovery counts and diagnostic observations are inputs.
   A whole-Tree run is the designated full, non-strict Check for that
   version. A policy Revision may keep an older unchanged version. -/
namespace Wvn.QualifiedLanding
open Evidence ScopeInputs PolicyCut

structure Run where
  revision : Nat
  receipt : Receipt

structure Pair where
  version : Version
  narrow : Run
  whole : Run
  negativeSettlement : Nat

structure Control where
  version : Version
  knownFailure : Bool
  exit : Nat
  expectedLocation : Nat
  location : Nat
  settlement : Nat
  verifiedFailure : Bool
  cleanupVerified : Bool
  completeOutput : Bool

structure Registry where
  configuration : Nat → Check → Version
  transition : Version → Context
  tree : Nat → Nat → Nat
  scopeRun : Version → Check
  fullRun : Version → Check
  introduced : Nat → Check → Prop
  negative : Version → Control
  retained : List Pair  -- live QualifyScope records in the replayed journal prefix

def driver (reg : Registry) (v : Version) :=
  let sample := reg.negative v
  sample.version = v ∧ sample.knownFailure = true ∧ sample.exit ≠ 0 ∧
  sample.location = sample.expectedLocation ∧ sample.verifiedFailure = true ∧
  sample.cleanupVerified = true ∧ sample.completeOutput = true

structure Passed (reg : Registry) (v : Version) (p : Pair) : Prop where
  diagnostic : driver reg v
  negative : p.negativeSettlement = (reg.negative v).settlement
  retained : p ∈ reg.retained
  definition : p.version = v
  revisions : p.narrow.revision = v.revision ∧ p.whole.revision = v.revision
  repo : (reg.transition v).repo = v.repo
  root : (reg.transition v).candidate = reg.tree v.repo v.revision
  strict : (reg.scopeRun v).strict = true
  spec : (reg.scopeRun v).spec = v.spec
  entire : (reg.fullRun v).strict = false
  sameCheck : (reg.fullRun v).id = (reg.scopeRun v).id
  platform : (reg.fullRun v).platform = (reg.scopeRun v).platform
  assurance : (reg.fullRun v).protectedRun = (reg.scopeRun v).protectedRun
  narrow : ∃ w, Matches (reg.transition v) (reg.scopeRun v) p.narrow.receipt w ∧
    w.root = (reg.transition v).candidate
  whole : Accepts (reg.transition v) (reg.fullRun v) p.whole.receipt
  count : v.requireTests = true → 0 < p.narrow.receipt.discovered

variable {reg : Registry} {v : Version} {p : Pair} {r : Receipt}
variable {c : Check} {ctx : Context} {policy : Nat} {w : Binding}

theorem sameTransition (pass : Passed reg v p) :
    p.narrow.revision = p.whole.revision ∧
    ∃ a b, p.narrow.receipt.binding = some a ∧ p.whole.receipt.binding = some b ∧
      a.root = reg.tree v.repo v.revision ∧ b.root = reg.tree v.repo v.revision ∧
      a.strict = true ∧ b.strict = false ∧ p.narrow.receipt ≠ p.whole.receipt := by
  obtain ⟨a,n,atRoot⟩ := pass.narrow
  obtain ⟨b,h⟩ := pass.whole
  have yes := n.bound.2.2.1.trans pass.strict
  have no := h.bound.2.2.1.trans pass.entire
  refine ⟨pass.revisions.1.trans pass.revisions.2.symm,a,b,n.bound.1,h.bound.1,
     atRoot.trans pass.root,(h.full pass.entire).trans pass.root,yes,no,?_⟩
  intro same
  have hit := n.bound.1
  rw [same,h.bound.1] at hit
  cases Option.some.inj hit
  exact Bool.false_ne_true (no.symm.trans yes)

def summary (reg : Registry) (p : Pair) : Qualification :=
  let control := reg.negative p.version
  ⟨p.version,true,true,(reg.scopeRun p.version).strict,p.narrow.receipt.discovered,
    decide (control.knownFailure = true ∧ control.exit ≠ 0),
    decide (control.location = control.expectedLocation)⟩

theorem qualified (pass : Passed reg v p) : ready v (summary reg p) :=
  by
    obtain ⟨_,bad,nonzero,location,_⟩ := pass.diagnostic
    simp only [summary,ready,pass.definition,decide_eq_true_eq]
    exact ⟨True.intro,True.intro,True.intro,pass.strict,pass.count,⟨bad,nonzero⟩,location⟩

def selected (reg : Registry) (policy : Nat) (ctx : Context) (c : Check) (r : Receipt) :=
  let v := reg.configuration policy c
  driver reg v ∧ v.repo = ctx.repo ∧ v.spec = c.spec ∧ (reg.scopeRun v).id = c.id ∧
  (reg.scopeRun v).platform = c.platform ∧ (reg.scopeRun v).protectedRun = c.protectedRun ∧
  ∃ w, Matches ctx c r w ∧
    ((w.root ≠ ctx.candidate ∨ reg.introduced policy c) → ∃ p, Passed reg v p)

theorem evidence (ok : selected reg policy ctx c r) : Accepts ctx c r := by
  obtain ⟨_,_,_,_,_,_,x,matched,_⟩ := ok
  exact ⟨x,matched⟩

theorem crossing (ok : selected reg policy ctx c r) (binding : r.binding = some w)
    (other : w.root ≠ ctx.candidate) :
    c.strict = true ∧ ∃ p, Passed reg (reg.configuration policy c) p ∧
      usable ctx c r (reg.configuration policy c) (summary reg p) := by
  obtain ⟨_,repo,spec,_,_,_,x,matched,needed⟩ := ok
  obtain rfl := Option.some.inj (binding.symm.trans matched.bound.1)
  obtain ⟨pair,pass⟩ := needed (.inl other)
  have safe : usable ctx c r (reg.configuration policy c) (summary reg pair) :=
    ⟨_,matched,fun _ => ⟨repo,spec,qualified pass⟩⟩
  exact ⟨(requalified safe binding other).1,pair,pass,safe⟩

-- Qualification is also mandatory on the transition Tree itself.
theorem transition (ok : selected reg policy ctx c r) (changed : reg.introduced policy c) :
    ∃ p, Passed reg (reg.configuration policy c) p := by
  obtain ⟨_,_,_,_,_,_,_,_,needed⟩ := ok
  exact needed (.inr changed)

theorem qualificationKey (ok : selected reg policy ctx c r) :
    let v := reg.configuration policy c
    v.repo = ctx.repo ∧ v.spec = c.spec ∧ (reg.scopeRun v).id = c.id ∧
    (reg.scopeRun v).platform = c.platform ∧ (reg.scopeRun v).protectedRun = c.protectedRun := by
  obtain ⟨_,a,b,i,p,k,_⟩ := ok
  exact ⟨a,b,i,p,k⟩

theorem missing (binding : r.binding = some w) (other : w.root ≠ ctx.candidate)
    (none : ∀ p, p ∈ reg.retained → p.version ≠ reg.configuration policy c) :
    ¬ selected reg policy ctx c r := by
  intro ok
  obtain ⟨_,p,pass,_⟩ := crossing ok binding other
  exact none p pass.retained pass.definition

theorem badControl (vEq : v = reg.configuration policy c)
    (wrong : (reg.negative v).version ≠ v ∨ (reg.negative v).knownFailure = false ∨
      (reg.negative v).exit = 0 ∨ (reg.negative v).location ≠ (reg.negative v).expectedLocation) :
    ¬ selected reg policy ctx c r := by
  subst v
  intro ok
  obtain ⟨version,known,failure,loc,_⟩ := ok.1
  rcases wrong with h | h | h | h
  · exact h version
  · exact Bool.false_ne_true (h.symm.trans known)
  · exact failure h
  · exact h loc

theorem acceptedControl (ok : Passed reg v p) :
    let sample := reg.negative v
    p.negativeSettlement = sample.settlement ∧ sample.verifiedFailure = true ∧
    sample.cleanupVerified = true ∧ sample.completeOutput = true ∧
    sample.exit ≠ 0 ∧ sample.location = sample.expectedLocation := by
  obtain ⟨_,_,failed,location,verified,cleanup,complete⟩ := ok.diagnostic
  exact ⟨ok.negative,verified,cleanup,complete,failed,location⟩

theorem wrongControl (other : p.negativeSettlement ≠ (reg.negative v).settlement) :
    ¬ Passed reg v p := fun ok => other ok.negative

theorem zeroDiscovery (configured : v.requireTests = true)
    (empty : p.narrow.receipt.discovered = 0) : ¬Passed reg v p :=
  fun pass => Nat.ne_of_gt (pass.count configured) empty

theorem splitRuns (mixed : p.narrow.revision ≠ p.whole.revision) : ¬Passed reg v p :=
  fun pass => mixed (sameTransition pass).1

-- The same Receipt must satisfy selection and all eleven conditions.
-- In particular, two separate existential tests on one evidence pool
-- would allow different Receipts to discharge the two obligations.
def requirements (reg : Registry) (policy : Nat) (ctx : Context)
    (rules : List Check) (rs : List Receipt) :=
  ∀ c, c ∈ rules → ∃ r, r ∈ rs ∧ selected reg policy ctx c r

theorem required {cs : List Check} {rs : List Receipt}
    (pass : requirements reg policy ctx cs rs) : Required ctx cs rs := by
  intro c needed
  obtain ⟨r,present,ok⟩ := pass c needed
  exact ⟨r,present,evidence ok⟩

-- New scopes can be declared before being required for Landing.
def Transitions (reg : Registry) (d : Land.Decision) (b : Policy) :=
  ∀ c ∈ b.definitions, reg.introduced d.final c →
    ∃ p, Passed reg (reg.configuration d.final c) p ∧
      reg.tree d.ctx.repo (reg.configuration d.final c).revision = d.ctx.candidate ∧
      (reg.configuration d.final c).repo = d.ctx.repo ∧
      (reg.configuration d.final c).spec = c.spec ∧
      reg.scopeRun (reg.configuration d.final c) = c

structure Admission (reg : Registry) (d : Land.Decision) (tip digest : Nat)
    (a b : Policy) (approve : Signoff) : Prop where
  current : Land.Current d tip
  review : Approval.Authorized d.facts d.final
  active : a.digest = digest
  base : d.policy tip = a.landing
  candidate : d.policy d.final = b.landing
  owners : noWeaker a b ∨ approve a.owners d.facts.repo d.facts.change d.final
  baseChecks : requirements reg tip d.ctx a.landing d.receipts
  candidateChecks : requirements reg d.final d.ctx b.landing d.receipts
  introduced : Transitions reg d b

variable {d : Land.Decision} {tip digest : Nat} {a b : Policy} {sign : Signoff}

theorem guarded (pass : Admission reg d tip digest a b sign) :
    Guarded d tip digest a b sign := by
  refine ⟨pass.active,pass.base,pass.candidate,pass.owners,pass.current,pass.review,?_⟩
  rw [pass.base,pass.candidate]
  exact (exactDecision _ _ _ _).mpr ⟨required pass.baseChecks,required pass.candidateChecks⟩

theorem chosen (pass : Admission reg d tip digest a b sign)
    (needed : (policy = tip ∧ c ∈ a.landing) ∨ (policy = d.final ∧ c ∈ b.landing)) :
    ∃ r w, r ∈ d.receipts ∧ Matches d.ctx c r w ∧
      driver reg (reg.configuration policy c) ∧
      (w.root ≠ d.ctx.candidate → ∃ pair, Passed reg (reg.configuration policy c) pair) := by
  have item : ∃ r, r ∈ d.receipts ∧ selected reg policy d.ctx c r := by
    rcases needed with ⟨rfl,mem⟩ | ⟨rfl,mem⟩
    · exact pass.baseChecks c mem
    · exact pass.candidateChecks c mem
  obtain ⟨r,present,driverOK,_,_,_,_,_,x,checked,qualified⟩ := item
  exact ⟨r,x,present,checked,driverOK,fun h => qualified (.inl h)⟩

theorem committed {P : Type} {edge : Nat → Nat → Prop} {inside : P → Nat → Prop}
    {s : Service.State P} {tree : Nat → Nat} {branch : Nat}
    (h : Service.History edge inside tree s) (now : Service.Current tree s d branch tip)
    (pass : Admission reg d tip digest a b sign)
    {log : List AuthorityLog.Op} {catalog : VerifiedCut.Catalog P}
    (files : VerifiedCut.refines catalog d.ctx.repo s inside)
    (sync : VerifiedCut.synchronized log d.ctx) :
    Service.History edge inside tree (Service.tip s d.ctx.repo branch d.final) ∧
    VerifiedCut.qualifying log d tip ∧
    VerifiedCut.stored catalog d.ctx.repo s edge d.ctx.candidate ∧
    VerifiedCut.stored catalog d.ctx.repo s edge d.ctx.base ∧
    (¬noWeaker a b → sign a.owners d.facts.repo d.facts.change d.final) := by
  have rules := guarded pass
  obtain ⟨after,both,newFiles,oldFiles,_⟩ := VerifiedCut.landing h now rules.allowed files sync
  exact ⟨after,both,newFiles,oldFiles,ownerRequired rules⟩

-- One unchanged narrow scope on two different Trees. The two
-- transition runs are both on Revision 0. Only the narrow observation
-- is proposed for cross-Tree reuse on Revision 1.
def version : Version := ⟨1,0,17,20,21,22,true⟩
def small : Check := { Witness.check 0 with strict := true, diffRelative := false }
def whole : Check :=
  { Witness.check 0 with spec := 18, scope := 9, diffRelative := false }
def nBinding : Binding := ⟨1,true,17,1,0,none,0⟩
def wBinding : Binding := ⟨1,false,18,0,0,none,0⟩
def nResult := { Witness.receipt 0 with binding := some nBinding }
def wResult := { Witness.receipt 0 with binding := some wBinding, source := 20 }
def observed (root : Nat) : Context :=
  {Witness.ctx with candidate := root
                    digest := fun tree scope => if scope = 9 then tree else 1
                    staging := fun rule _ _ => if rule.strict then 19 else 20
                    verified := fun r => r = nResult ∨ r = wResult
                    successful := fun r => r = nResult ∨ r = wResult}
def pair : Pair := ⟨version,⟨0,nResult⟩,⟨0,wResult⟩,42⟩
def registry (pairs : List Pair) : Registry :=
  ⟨fun _ _ => version,fun _ => observed 0,fun _ i => i,fun _ => small,fun _ => whole,
   fun _ _ => False,fun v => ⟨v,true,1,13,13,42,true,true,true⟩,pairs⟩

theorem narrowValid (tree : Nat) : Matches (observed tree) small nResult nBinding := by
  refine ⟨.inl rfl,⟨⟨rfl,rfl,rfl⟩,rfl⟩,.inl rfl,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,
    ⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,?_,rfl,rfl,⟨0,rfl,rfl⟩,⟨?_,id⟩,⟨rfl,by intro n h; have eq : (1:Nat) = n := Option.some.inj h; subst n; exact Nat.le_refl 1⟩⟩
  · intro yes
    exact False.elim (Bool.false_ne_true (Eq.symm yes))
  · change Timely 100 98 (some 2)
    exact ⟨by decide,by simp⟩

theorem fullValid : Matches (observed 0) whole wResult wBinding := by
  refine ⟨.inr rfl,⟨⟨rfl,rfl,rfl⟩,rfl⟩,.inr rfl,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,
    ⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,fun _ => rfl,rfl,rfl,⟨0,rfl,rfl⟩,⟨?_,id⟩,⟨rfl,by intro n h; have eq : (1:Nat) = n := Option.some.inj h; subst n; exact Nat.le_refl 1⟩⟩
  change Timely 100 98 (some 2)
  exact ⟨by decide,by simp⟩

theorem successful : Passed (registry [pair]) version pair :=
  ⟨⟨rfl,rfl,by change (1:Nat) ≠ 0; decide,rfl,rfl,rfl,rfl⟩,rfl,.head _,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,
   rfl,rfl,⟨nBinding,narrowValid 0,rfl⟩,⟨wBinding,fullValid⟩,fun _ => by decide⟩

theorem independentRecord (rev : Nat) :
    Accepts (observed 1) small nResult ∧
    ¬selected (registry []) rev (observed 1) small nResult ∧
    selected (registry [pair]) rev (observed 1) small nResult := by
  refine ⟨⟨_,narrowValid _⟩,missing (w := nBinding) rfl (by decide) ?_,?_⟩
  · intro p absent
    cases absent
  · exact ⟨⟨rfl,rfl,by change (1:Nat) ≠ 0; decide,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,nBinding,narrowValid _,fun _ => ⟨pair,successful⟩⟩

noncomputable def decision : Land.Decision :=
  {Witness.land with ctx := observed 1, policy := fun _ => [small], receipts := [nResult]}
def rules : Policy := ⟨31,[2],0,21,[],[small],[],[small],0⟩
def owner : Signoff := fun owners repo change revision =>
  owners = [2] ∧ repo = 1 ∧ change = 1 ∧ revision = 1

theorem granted : Admission (registry [pair]) decision 0 31 rules rules owner := by
  refine ⟨Witness.allowed.1,Witness.allowed.2.1,rfl,rfl,rfl,.inr ⟨rfl,rfl,rfl,rfl⟩,?_,?_,fun _ _ h => False.elim h⟩
  · intro x member
    have eq : x = small := List.mem_singleton.mp member
    subst x
    exact ⟨_,.head _,(independentRecord 0).2.2⟩
  · intro x member
    have eq : x = small := List.mem_singleton.mp member
    subst x
    exact ⟨_,.head _,(independentRecord 1).2.2⟩

theorem transitionNeedsParity :
    let changed := {(registry []) with introduced := fun _ _ => True}
    Accepts (observed 0) small nResult ∧
      ¬selected changed 0 (observed 0) small nResult := by
  refine ⟨⟨_,narrowValid _⟩,fun h => ?_⟩
  obtain ⟨_,pass⟩ := transition h True.intro
  cases pass.retained

theorem minimumRequired :
    ¬Accepts (observed 1) {small with minimum := some 2} nResult := by
  intro ok
  have n := Evidence.discovery ok (n := 2) rfl
  exact (by decide : ¬2 ≤ 1) n

theorem beforeParity :
    Land.Allows decision 0 ∧ ¬Admission (registry []) decision 0 31 rules rules owner := by
  refine ⟨(guarded granted).allowed,fun pass => ?_⟩
  obtain ⟨r,present,ok⟩ := pass.baseChecks small (.head _)
  have same : r = nResult := List.mem_singleton.mp present
  subst r
  exact (independentRecord 0).2.1 ok

theorem afterParity (digest : PackCatalog.Digest) :
    ServiceExample.H (Service.tip ServiceExample.ready 1 7 1) ∧
    VerifiedCut.qualifying [] decision 0 ∧
    VerifiedCut.stored (VerifiedCut.table digest) 1 ServiceExample.ready Witness.children 1 ∧
    VerifiedCut.stored (VerifiedCut.table digest) 1 ServiceExample.ready Witness.children 0 := by
  have now : Service.Current id ServiceExample.ready decision 7 0 := ⟨rfl,rfl,rfl,rfl⟩
  have cut := committed ServiceExample.submitted now granted
    (VerifiedCut.model digest) (log := []) ⟨rfl,rfl⟩
  exact ⟨cut.1,cut.2.1,cut.2.2.1,cut.2.2.2.1⟩

#print axioms sameTransition
#print axioms qualified
#print axioms evidence
#print axioms crossing
#print axioms transition
#print axioms qualificationKey
#print axioms missing
#print axioms badControl
#print axioms acceptedControl
#print axioms wrongControl
#print axioms zeroDiscovery
#print axioms splitRuns
#print axioms required
#print axioms guarded
#print axioms chosen
#print axioms committed
#print axioms narrowValid
#print axioms fullValid
#print axioms successful
#print axioms independentRecord
#print axioms granted
#print axioms transitionNeedsParity
#print axioms minimumRequired
#print axioms beforeParity
#print axioms afterParity
end Wvn.QualifiedLanding
