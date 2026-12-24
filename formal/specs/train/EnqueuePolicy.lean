import QueueProjection
import PolicyAdmission
import LandingPolicy

/- PS-WIRE-LOG-05, PS-WIRE-POL-02. At live Enqueue the active branch
   and the candidate Revision have independent policies. A bootstrap
   fallback on one side cannot supply the other side's missing branch.
   The reader is the authoritative pre-frame Repository cut. -/
namespace Wvn.EnqueuePolicy
open PolicyConfiguration (Config lookup)
open EvidenceClosure (Reader opened)
open WireCbor (Data)
open SequenceWire (Digest)
open QueueProjection (Row)

def names (c : Config) (br : String) := (FirstLanding.resolved c br).isSome

def both (active candidate : Config) (br : String) :=
  names active br && names candidate br

theorem required (ok : names c br = true) (ordinary : FirstLanding.defaults c br ≠ some true) :
    ∃ row, lookup c.branches br = some row := by
  cases h : lookup c.branches br with
  | none => simp [names,FirstLanding.absent h ordinary] at ok
  | some value => exact ⟨value,rfl⟩

theorem dual (ok : both a c br = true) :
    (FirstLanding.defaults a br ≠ some true → ∃ row, lookup a.branches br = some row) ∧
    (FirstLanding.defaults c br ≠ some true → ∃ row, lookup c.branches br = some row) := by
  have pair := Bool.and_eq_true_iff.mp ok
  exact ⟨required pair.1,required pair.2⟩

theorem bootstrap (boot : FirstLanding.defaults a br = some true) : names a br = true := by
  unfold names FirstLanding.resolved
  cases lookup a.branches br <;> simp [boot]

theorem mismatch (boot : FirstLanding.defaults a br = some true)
    (real : FirstLanding.defaults c br ≠ some true) (absent : lookup c.branches br = none) :
    names a br = true ∧ both a c br = false ∧ both c a br = false := by
  simp [both,bootstrap boot,show names c br = false by simp [names,FirstLanding.absent absent real]]

def leaf (name : String) (data : Option Data) : TreeSplice.Leaves :=
  data.toList.map fun row => (BonsaiCommit.path name,row)

-- Only these two children are needed for policy lookup. Every step
-- still opens a checked kind 1 member, starting at the kind 6 root.
def files (r : Reader) (root : Digest) : Option TreeSplice.Leaves := do
  let raw ← opened r root 1
  match ← FirstLanding.entry r.hash root raw ".wvn" with
  | none => return []
  | some (.array [.nat 2,.array [k,_,_]]) =>
    let dir ← Digest.read k
    guard (dir.alg = root.alg)
    let bytes ← opened r dir 1
    let src ← FirstLanding.entry r.hash dir bytes "policy.toml"
    let cfg ← FirstLanding.entry r.hash dir bytes "policy.cbor"
    return leaf "policy.toml" src ++ leaf "policy.cbor" cfg
  | some (.array [.nat k,_]) => guard (k ≠ 2); return []
  | _ => none

def candidate (parse : PolicyAdmission.Parse) (r : Reader) (x : Row) : Option Config := do
  let raw ← opened r x.expected 6
  let hdr ← RevisionBasis.fetch r.hash x.expected raw
  guard (hdr.repo = x.repo ∧ hdr.change = x.change ∧ hdr.root.alg = x.expected.alg)
  let xs ← files r hdr.root
  let p ← BonsaiCommit.checkpoint r hdr.root.alg xs
  guard (PolicyAdmission.validate parse r hdr.root.alg xs p)
  LandingPolicy.prior r p

-- Absence at the branch cut is represented by none. Failure to open
-- an existing digest, a source file or a required CheckSpec is fatal.
def observe (parse : PolicyAdmission.Parse) (r : Reader) (x : Row) (d : Option Digest) :
    Option (Bool × Bool) := do
  let a ← LandingPolicy.prior r d
  let c ← candidate parse r x
  return (names a x.branch,both a c x.branch)

theorem anchored (ok : candidate parse r x = some c) :
    ∃ raw hdr xs p, opened r x.expected 6 = some raw ∧
      RevisionBasis.fetch r.hash x.expected raw = some hdr ∧
      hdr.repo = x.repo ∧ hdr.change = x.change ∧ hdr.root.alg = x.expected.alg ∧
      files r hdr.root = some xs ∧ BonsaiCommit.checkpoint r hdr.root.alg xs = some p ∧
      PolicyAdmission.validate parse r hdr.root.alg xs p = true ∧ LandingPolicy.prior r p = some c := by
  simp [candidate,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨raw,h,header,f,⟨a,b,d⟩,xs,t,p,cfg,v,l⟩ := ok
  exact ⟨raw,header,xs,p,h,f,a,b,d,t,cfg,v,l⟩

theorem checked (ok : observe parse r x d = some (seen,true)) :
    seen = true ∧ ∃ a c, LandingPolicy.prior r d = some a ∧ candidate parse r x = some c ∧
      both a c x.branch = true := by
  simp [observe,Option.bind_eq_some_iff] at ok
  obtain ⟨a,h,c,u,rfl,k⟩ := ok
  exact ⟨(Bool.and_eq_true_iff.mp k).1,a,c,h,u,k⟩

theorem rejected (found : LandingPolicy.prior r d = some a) (read : candidate parse r x = some c)
    (boot : FirstLanding.defaults a x.branch = some true)
    (real : FirstLanding.defaults c x.branch ≠ some true) (absent : lookup c.branches x.branch = none) :
    observe parse r x d = some (true,false) := by
  have split := mismatch boot real absent
  simp [observe,found,read,split.1,split.2.1]

#print axioms required
#print axioms dual
#print axioms bootstrap
#print axioms mismatch
#print axioms anchored
#print axioms checked
#print axioms rejected
end Wvn.EnqueuePolicy
