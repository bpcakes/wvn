import ResidualFiles
import ConfiguredCheck
/- PS-WIRE-POL-02 and PS-MUT-LAND-01. A candidate binding from the
   branch carry_forward list to the generator and its protected job.
   Assume that the Check projection has validated the prior dispatch.
   This conservative interpretation binds the job to the projected
   Tree and matches complete InternalBlob descriptors for the outputs. -/
namespace Wvn.RegeneratedCut
open WireCbor (Data)
open PolicyConfiguration (Config lookup)
open EvidenceClosure (Reader opened)
open SignatureBinding (Verify)
open ConfiguredCheck (Decision claims)
open ReceiptBytes (Artifact Slot Claim)
open RepositoryAccess (Path)
open ReceiptCut (Entry)

structure Rule where
  checkId : String
  paths : List String
  format : Option Nat

def onBranch (id : String) : Data → Bool
  | .array [_,_,_,_,_,_,_,_,_,_,.array allowed] =>
    allowed.any fun val => decide (PolicyConfiguration.str val = some id)
  | _ => false

def parse : Data → Option Rule
  | .array [.nat tier,.text checkId,.array paths,fmt] => do
    let level ← PolicyConfiguration.opt fmt
    guard ((tier = 1 ∧ level = none) ∨ (tier = 2 ∧ level.isSome = true))
    return ⟨checkId,← paths.mapM PolicyConfiguration.str,level⟩
  | _ => none

def rule (cfg : Config) (branch gen : String) : Option Rule := do
  guard (PolicyConfiguration.linked cfg)
  guard (onBranch gen (← lookup cfg.branches branch))
  parse (← lookup cfg.generators gen)

def kind : Data → Bool
  | .array [_,.nat 1,_,_,_,_,_,_] => true
  | _ => false

structure Evidence where
  branch : String
  generator : String
  check : Decision
  settlement : Entry

structure Attestation where
  policy : Rule
  record : Claim

def resolve (r : Reader) (v : Verify) (e : Evidence) : Option Attestation := do
  let cfg ← PolicyConfiguration.read (← opened r e.check.policy 13)
  let valid ← rule cfg e.branch e.generator
  guard (valid.checkId = e.check.checkId)
  let (s,c) ← claims r v e.check e.settlement
  guard (kind s.origin = true ∧ c.assurance = 1 ∧ c.root = e.check.snapshot.candidate)
  return ⟨valid,c⟩

def tier : Option Nat → Path → Bool
  | none,".sqlx"::_::_ => true
  | some 0,p => decide (p.getLast? = some "Cargo.lock")
  | some 1,p => decide (p.getLast? = some "bun.lock")
  | _,_ => false

def allowed (policy : Rule) (artifacts : List (String × Artifact)) (p : Path) (file : Artifact) :=
  tier policy.format p && ScopeGlob.selected false policy.paths p && decide ((ScopeMaterial.path p,file) ∈ artifacts)

def covers (cert : Attestation) (p : Path) (file : Artifact) :=
  allowed cert.policy cert.record.members p file

variable {v : Verify}

theorem generator (accepted : rule cfg branch id' = some result) :
    PolicyConfiguration.linked cfg = true ∧
    ∃ b g, lookup cfg.branches branch = some b ∧ onBranch id' b = true ∧
      lookup cfg.generators id' = some g ∧ parse g = some result := by
  simp [rule,Option.bind_eq_some_iff,guard] at accepted
  obtain ⟨linked,b,bread,ok,g,gread,r⟩ := accepted
  exact ⟨linked,b,g,bread,ok,gread,r⟩

theorem protectedJob (ok : resolve r v e = some a) :
    ∃ raw cfg s, opened r e.check.policy 13 = some raw ∧
      PolicyConfiguration.read raw = some cfg ∧ rule cfg e.branch e.generator = some a.policy ∧
      a.policy.checkId = e.check.checkId ∧ claims r v e.check e.settlement = some (s,a.record) ∧
      kind s.origin = true ∧ a.record.assurance = 1 ∧ a.record.root = e.check.snapshot.candidate := by
  simp [resolve,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨raw,hit,cfg,read,g,linked,job,s,c,proof,⟨regen,yes,root⟩,rfl⟩ := ok
  exact ⟨_,_,_,hit,read,linked,job,proof,regen,yes,root⟩

theorem output (ok : covers cert p file = true) :
    tier cert.policy.format p = true ∧ ScopeGlob.selected false cert.policy.paths p = true ∧
    (ScopeMaterial.path p,file) ∈ cert.record.members := by
  simpa [covers,allowed,and_assoc] using ok

theorem differentName {cert : Attestation} (miss : (ScopeMaterial.path p,file) ∉ cert.record.members) :
    covers cert p file = false := Bool.eq_false_iff.mpr fun ok => miss (output ok).2.2

theorem complete (ok : resolve r v e = some a) (hit : covers a p file = true) :
    file ∈ a.record.internal ∧ ∃ x policy spec env,
      ReceiptCut.checked r v e.settlement = some (x,a.record) ∧
      PolicyConfiguration.policyAt r e.check.repo e.check.policy e.check.checkId = some policy ∧
      ReceiptRule.configured r.hash policy = some spec ∧
      ReceiptRule.Eligible r policy (ConfiguredCheck.atCut r v e.check) spec env x a.record := by
  obtain ⟨_,_,x,_,_,_,_,use,_⟩ := protectedJob ok
  obtain ⟨pol,spec,env,policy,shape,actual,_,_,_,_,elig⟩ := ConfiguredCheck.singleRow use
  exact ⟨ReceiptBytes.named (output hit).2.2,_,_,_,_,actual,policy,shape,elig⟩

#print axioms generator
#print axioms protectedJob
#print axioms output
#print axioms differentName
#print axioms complete

end Wvn.RegeneratedCut
