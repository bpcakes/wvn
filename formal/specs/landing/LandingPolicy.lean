import QualifiedLanding
import PolicyDecision
/- PS-CORE-04, PS-WIRE-POL-02 and PS-MUT-LAND-01. In the actual
   approval slot use both branch policies, the prior
   policy's owners and effective roles of the signed approver at the
   decision cut. A new owner set cannot authorize its own adoption. -/
namespace Wvn.LandingPolicy
open PolicyConfiguration (Config lookup)
open EvidenceClosure (Reader opened)
open QualifiedLanding (Plan)
open SequenceWire (Digest)
open WireCbor (Data)

structure Limits where
  approvers : List Nat
  human : Bool
  independent : Bool
  deriving DecidableEq

def limits (cfg : Config) (branch : String) : Option Limits := do
  let .array [_,_,_,_,_,.array allowed,.flag human,.flag independent,_,_,_] ←
    FirstLanding.resolved cfg branch | none
  return ⟨← allowed.mapM PolicyConfiguration.number,human,independent⟩

def member (required actual : List Nat) := required.any fun i => decide (i ∈ actual)

def passes (cfg : Config) (branch : String) (rs : List Nat) (kind : Nat) (separate : Bool) :=
  (limits cfg branch).any fun l =>
    member l.approvers rs && (!l.human || kind == 0) && (!l.independent || separate)

def authorizeAt (baseRequired : Bool) (a b : Config) (branch : String)
    (rs : List Nat) (kind : Nat) (separate : Bool) :=
  member (RoleMatrix.required 12) rs && FirstLanding.permits a b rs &&
    (!baseRequired || passes a branch rs kind separate) && passes b branch rs kind separate

def authorize := authorizeAt true

def requiresPrior (existsTip : Bool) (a : Config) (branch : String) :=
  existsTip || decide (FirstLanding.defaults a branch ≠ some true)

theorem fork (real : FirstLanding.defaults a branch ≠ some true) :
    requiresPrior false a branch = true := by simp [requiresPrior,real]

theorem absent (missing : PolicyConfiguration.lookup cfg.branches branch = none)
    (real : FirstLanding.defaults cfg branch ≠ some true) :
    passes cfg branch rs kind separate = false := by
  simp [passes,limits,FirstLanding.absent missing real]

theorem dual (ok : authorizeAt required a b branch rs kind separate = true) :
    FirstLanding.permits a b rs = true ∧ member (RoleMatrix.required 12) rs = true ∧
      (required = true → passes a branch rs kind separate = true) ∧
      passes b branch rs kind separate = true := by
  simp [authorizeAt] at ok
  obtain ⟨⟨⟨roles,consent⟩,left⟩,right⟩ := ok
  exact ⟨consent,roles,by grind,right⟩

-- Exact bytes in the pinned genesis vectors. The default branch
-- fallback is shared with the bootstrap decision.
def initial : Data :=
  .array [.nat 1,.array [.nat 0],.nat 1,.array [],.array [],.map [],.map [],
    .map [(.text "main",FirstLanding.branchTemplate)],.map [],.array [],.array []]

def prior (r : Reader) : Option Digest → Option Config
  | none => PolicyConfiguration.parse initial
  | some d => do PolicyConfiguration.read (← opened r d 13)

def effective (who : String) (roles : List (String × Nat)) :=
  roles.filterMap fun (s,i) => if s = who then some i else none

def check (r : Reader) (p : Plan) (issued : PairedApproval.Prior)
    (x : LandingGroup.Row) (hasTip separate : Bool) : Option (Config × Config) := do
  let a ← prior r p.prior
  let b ← PolicyConfiguration.read (← opened r p.current 13)
  let header ← RevisionBasis.fetch r.hash x.revision issued.landed.header
  guard (RevisionBasis.ended x header)
  let sponsor := x.approval.sponsor
  let rs := effective sponsor issued.live.roles
  guard (authorizeAt (requiresPrior hasTip a p.branch.2) a b p.branch.2 rs x.approval.kind separate)
  return (a,b)

theorem role (ok : member xs ys = true) : ∃ k ∈ xs, k ∈ ys := by simpa [member] using ok

theorem coverage (ok : authorize a b branch rs kind separate = true) :
    FirstLanding.permits a b rs = true ∧ (∃ i ∈ RoleMatrix.required 12, i ∈ rs) ∧
    ∃ l, limits b branch = some l ∧ (∃ i ∈ l.approvers, i ∈ rs) ∧
      (l.human = true → kind = 0) ∧ (l.independent = true → separate = true) := by
  obtain ⟨consent,m,_,right⟩ := dual ok
  simp [passes,Option.any_eq_true] at right
  obtain ⟨l,hit,⟨n,human⟩,ind⟩ := right
  exact ⟨consent,role m,l,hit,role n,by grind,by grind⟩

theorem oldOwners (ok : authorize a b branch rs kind separate = true)
    (no : PolicyDecision.allowed a b = false) : ∃ i ∈ a.roles, i ∈ rs :=
  FirstLanding.ownerRequired (coverage ok).1 no

theorem bootstrap (ok : prior r none = some a) :
    a.roles = [0] ∧ a.quorum = 1 ∧ a.checks = [] := by
  simp [prior,initial,PolicyConfiguration.parse,PolicyConfiguration.number,guard] at ok
  subst a
  exact ⟨rfl,rfl,rfl⟩

theorem signedCut (ok : check r p issued x hasTip separate = some (a,b)) :
    prior r p.prior = some a ∧
    (∃ raw, opened r p.current 13 = some raw ∧ PolicyConfiguration.read raw = some b) ∧
    ∃ header, RevisionBasis.fetch r.hash x.revision issued.landed.header = some header ∧
      RevisionBasis.ended x header = true ∧
      authorizeAt (requiresPrior hasTip a p.branch.2) a b p.branch.2
        (effective x.approval.sponsor issued.live.roles) x.approval.kind separate = true := by
  simp [check,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,before,raw,seen,_,cfg,header,issued',match',valid,rfl,rfl⟩ := ok
  exact ⟨before,⟨_,seen,cfg⟩,header,issued',match',by simpa using valid⟩

theorem required (ok : check r p issued x hasTip separate = some (a,b)) (no : PolicyDecision.allowed a b = false) :
    ∃ i ∈ a.roles, (x.approval.sponsor,i) ∈ issued.live.roles := by
  obtain ⟨_,_,_,_,_,valid⟩ := signedCut ok
  obtain ⟨i,owner,mem⟩ := FirstLanding.ownerRequired (dual valid).1 no
  simp [effective,List.mem_filterMap] at mem
  exact ⟨i,owner,by simpa using mem⟩

theorem initialAdministrator (ok : check r p issued x hasTip separate = some (a,b)) (root : p.prior = none)
    (no : PolicyDecision.allowed a b = false) : (x.approval.sponsor,0) ∈ issued.live.roles := by
  have cfg := (signedCut ok).1
  rw [root] at cfg
  obtain ⟨i,member',live⟩ := required ok no
  simp [(bootstrap cfg).1] at member'
  exact member' ▸ live

#print axioms fork
#print axioms absent
#print axioms dual
#print axioms role
#print axioms coverage
#print axioms oldOwners
#print axioms bootstrap
#print axioms signedCut
#print axioms required
#print axioms initialAdministrator

end Wvn.LandingPolicy
