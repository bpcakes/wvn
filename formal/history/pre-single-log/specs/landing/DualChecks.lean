import PolicyProjection
import OwnerVotes
import CheckProjection
/- sharded MUT-POL-02. Both driver cuts use their own signed inputs.
   The resolved branch lists, current driver and signer projections,
   owner approval and unrunnable classification remain explicit. -/
namespace Wvn.DualChecks
open WireCbor WireAtoms

structure Position where
  generation : Nat
  repo : String
  branch : String
  expected : Option ByteArray
  candidate : ByteArray
  baseTree : ByteArray
  finalTree : ByteArray
  ceiling : Nat
  now : Nat
  window : Nat
  owner : Bool

structure Probe where
  spec : ByteArray
  narrow : Bool
  cut : CheckProjection.Cut
  evidence : List OwnerVotes.Input

structure Side where
  input : PolicyProjection.Input
  probes : List Probe

structure Waiver where
  data : OwnerVotes.Cut
  checks : List String
  reason : String
  votes : List OwnerVotes.Input

structure Decision where
  atCut : Position
  base : Side
  candidate : Side
  unrunnable : List String
  waiver : Option Waiver

def valid (s : Position) :=
  WireFields.positive s.generation && WireFields.identifier true s.repo &&
    WireFields.identifier false s.branch && decide (s.now ≤ s.ceiling ∧ s.ceiling < JournalFrame.maxSQL) &&
    ([s.candidate,s.baseTree,s.finalTree] ++ s.expected.toList).all (fun k => decide (k.size = 32))

def policyId (d : CheckProjection.Digest) (x : Side) := d (preimage .policy x.input.policy)

def bound (pos : Position) (p : Probe) :=
  decide (p.cut.now = pos.now ∧ p.cut.ceiling = pos.ceiling ∧
    p.cut.tree = pos.finalTree ∧ p.cut.base = pos.baseTree)

def policy (d : CheckProjection.Digest) (pos : Position)
    (side : Side) (k : String) (p : Probe) : Option CheckDecision.Policy := do
  let config ← PolicyProjection.read side.input.policy
  let r ← PolicyProjection.find config k
  let spec ← CheckProjection.definition d pos.repo p.narrow p.spec r.entry
  guard (spec.key.checkId = name k)
  return spec

def passing (d : CheckProjection.Digest) (pos : Position) (side : Side) (k : String) :=
  side.probes.any fun p => bound pos p &&
    (policy d pos side k p).any fun spec => CheckProjection.evaluate spec p.cut p.evidence

theorem single (ok : passing d pos side k = true) :
    ∃ p ∈ side.probes, ∃ spec, policy d pos side k p = some spec ∧
    p.cut.now = pos.now ∧ p.cut.ceiling = pos.ceiling ∧
    p.cut.tree = pos.finalTree ∧ p.cut.base = pos.baseTree ∧
    ∃ pair ∈ p.evidence, ∃ r, CheckProjection.signedRow pair.2 pair.1 = some r ∧
        CheckDecision.Eligible spec (CheckProjection.snapshot spec p.cut) r := by
  obtain ⟨p,h,atCut⟩ := List.any_eq_true.mp ok
  simp only [bound,Bool.and_eq_true,decide_eq_true_eq] at atCut
  cases eq : policy d pos side k p with
  | none => simp [eq] at atCut
  | some spec =>
    simp only [eq,Option.any_some] at atCut
    obtain ⟨⟨a,b,c,e⟩,done⟩ := atCut
    exact ⟨_,h,spec,eq,a,b,c,e,(CheckProjection.one done).2⟩

def waived (q : Decision) := (q.waiver.map Waiver.checks).getD []

def command (d : CheckProjection.Digest) (q : Decision) (w : Waiver) :=
  let p := q.atCut
  Data.array [.text p.repo,.text p.branch,field (p.expected.map Data.bytes),
    .bytes (policyId d q.base),.bytes (policyId d q.candidate),.bytes p.candidate,
    .array (w.checks.map Data.text),.text w.reason]

def approved (d : CheckProjection.Digest) (q : Decision) (w : Waiver) :=
  (PolicyProjection.read q.base.input.policy).any fun base =>
    decide (w.data.roles = base.roles ∧ w.data.threshold = base.threshold ∧
      w.data.generation = q.atCut.generation ∧ w.data.now = q.atCut.now ∧
      w.checks.Nodup ∧ encodeAt 16 (command d q w) = some w.data.expected) &&
    (w.checks.all fun k => decide (k ∈ q.base.input.lists.landing ∧ k ∈ q.unrunnable)) &&
    (OwnerVotes.validate w.data w.votes).isSome

def accept (d : CheckProjection.Digest) (q : Decision) :=
  valid q.atCut && decide (PolicyProjection.authorize q.base.input q.candidate.input
    q.atCut.window q.atCut.owner = some true) &&
  q.waiver.all (approved d q) &&
  (q.base.input.lists.landing.all fun k => decide (k ∈ waived q) || passing d q.atCut q.base k) &&
  q.candidate.input.lists.landing.all (passing d q.atCut q.candidate)

theorem candidate (ok : accept d q = true) (check : k ∈ q.candidate.input.lists.landing) :
    passing d q.atCut q.candidate k = true := by
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 k check

theorem cannotWaive (bad : passing d q.atCut q.candidate k = false)
    (check : k ∈ q.candidate.input.lists.landing) : accept d q = false :=
  Bool.eq_false_iff.mpr (fun ok => Bool.false_ne_true (bad.symm.trans (candidate ok check)))

theorem solo (ok : accept d q = true)
    (changed : PolicyProjection.changed q.base.input q.candidate.input = true) :
    q.atCut.window = 1 := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact (PolicyProjection.guarded ok.1.1.1.2).2.2.1 changed

theorem exceptionOnly (ok : accept d q = true) (needed : k ∈ q.base.input.lists.landing)
    (unavailable : passing d q.atCut q.base k = false) :
    k ∈ q.unrunnable ∧ ∃ w voters, q.waiver = some w ∧ k ∈ w.checks ∧
      encodeAt 16 (command d q w) = some w.data.expected ∧
      w.data.generation = q.atCut.generation ∧ w.data.now = q.atCut.now ∧
      Sponsor.PolicyQuorum (OwnerVotes.registry w.data) (OwnerVotes.owners w.data)
        w.data.threshold (OwnerVotes.attested w.data w.votes) voters := by
  simp only [accept,Bool.and_eq_true,List.all_eq_true] at ok
  have item := ok.1.2 k needed
  have validVote := ok.1.1.2
  cases h : q.waiver with
  | none => simp [waived,h,unavailable] at item
  | some w =>
    have member : k ∈ w.checks := by simpa [waived,h,unavailable] using item
    simp only [h,Option.all_some,approved] at validVote
    cases t : PolicyProjection.read q.base.input.policy with
    | none => simp [t] at validVote
    | some base =>
      simp only [t,Option.any_some,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at validVote
      obtain ⟨⟨⟨_,_,gen,clock,_,body⟩,every⟩,quorum⟩ := validVote
      obtain ⟨voters,issued⟩ := Option.isSome_iff_exists.mp quorum
      exact ⟨(every k member).2,w,voters,rfl,member,body,gen,clock,OwnerVotes.quorum issued⟩

#print axioms single
#print axioms candidate
#print axioms cannotWaive
#print axioms solo
#print axioms exceptionOnly
end Wvn.DualChecks
