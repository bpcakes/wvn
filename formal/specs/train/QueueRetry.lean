import QueueBinding
import ParentRank

/- PS-MUT-QUE-01. Use the same signed issue, target and origin for
   both failure classes. A threshold authorizes scheduling only. The
   tag 16 calculation still checks the exact settlement IDs. Here an
   initial infrastructure failure gets eight more attempts. The lower
   ordinal of the failure period is a parameter. -/
namespace Wvn.QueueRetry
open WireCbor (Data)
open QueueEvidence (Key Witness slot admission)
open QueueBinding (Attempt)
open QueueOracle (Period eligible)
open EvidenceClosure (Reader opened)
open SignatureBinding (Verify)
open ReceiptBytes (envelope)
open ParentRank (unique)

def infra : Data → Bool
  | .array [_,_,_,.array [.nat 1,.array [_,_,_,_,_,_,_,_,_,.nat 1,_,_]]] => true
  | _ => false

def transient (r : Reader) (v : Verify) (x : Attempt) : Option Witness := do
  let e := x.report.entry
  let s ← slot e.raw
  let g := x.report.signer
  guard (g.repo = s.expected.key.repo ∧ g.runner = s.runner ∧ g.signer = s.signer ∧
    s.epoch ≤ e.epoch ∧ e.recorded < LogBounds.M-100000000)
  let original ← QueueEvidence.prior r s e
  let raw ← opened original s.sid 8
  guard (opened r s.sid 8 = some raw)
  let a ← envelope SignedRecords.signedSettlement raw
  guard (infra a.value && (ColdJob.authorized r.hash s.origin s.rawTarget 1 a.value).isSome &&
    SignatureBinding.accept r.hash v SignatureBinding.settlementDomain a.body s.signer e.vk a.signature)
  return ⟨s.expected,s.sid⟩

def proved (r : Reader) (v : Verify) (p : Period) (isInfra : Bool) (x : Attempt) :
    Option Nat := do
  guard (eligible p x.report && (QueueBinding.matched r x).isSome)
  let w ← if isInfra then transient r v x else admission r v x.report.signer x.report.entry
  guard (w.target.key = p.live.key)
  return w.target.attempt

def attempts (r : Reader) (v : Verify) (p : Period) (isInfra : Bool) (xs : List Attempt) :=
  unique [] (xs.filterMap (proved r v p isInfra))

inductive Action where
  | waiting
  | satisfied
  | repair
  | infraBlocked
  deriving DecidableEq

def choose (veto : Bool) (retries deterministic infrastructure : Nat) : Action :=
  if veto then .satisfied else if retries < deterministic then .repair
  else if 8 < infrastructure then .infraBlocked else .waiting

def action (r : Reader) (v : Verify) (p : Period) (xs : List Attempt) :=
  choose p.veto p.retries (attempts r v p false xs).length (attempts r v p true xs).length

variable {v : Verify}

theorem distinct (r : Reader) (v : Verify) (p : Period) (b : Bool) (xs : List Attempt) :
    (attempts r v p b xs).Nodup := ParentRank.once _ _

theorem accounted : n ∈ attempts r v p b xs ↔
    ∃ x ∈ xs, proved r v p b x = some n := by
  simp [attempts,ParentRank.membership,List.mem_filterMap]

theorem deterministic (mem : n ∈ attempts r v p false xs) :
    ∃ x ∈ xs, eligible p x.report = true ∧ ∃ lease w,
      QueueBinding.matched r x = some lease ∧
      admission r v x.report.signer x.report.entry = some w ∧
      w.target.key = p.live.key ∧ w.target.attempt = n := by
  obtain ⟨x,m,yes⟩ := accounted.mp mem
  simp [proved,guard,Option.bind_eq_some_iff] at yes
  obtain ⟨⟨good,ok⟩,w,admit,key,attempt⟩ := yes
  cases h : QueueBinding.matched r x with
  | none => contradiction
  | some lease => exact ⟨x,m,good,lease,w,h,admit,key,attempt⟩

theorem signedInfra (mem : n ∈ attempts r v p true xs) :
    ∃ x ∈ xs, eligible p x.report = true ∧ ∃ s raw a,
      slot x.report.entry.raw = some s ∧ opened r s.sid 8 = some raw ∧
      envelope SignedRecords.signedSettlement raw = some a ∧ infra a.value = true ∧
      SignatureBinding.accept r.hash v SignatureBinding.settlementDomain a.body s.signer x.report.entry.vk a.signature = true ∧
      s.expected.key = p.live.key ∧ s.expected.attempt = n := by
  obtain ⟨x,m,yes⟩ := accounted.mp mem
  simp [proved,transient,guard,Option.bind_eq_some_iff] at yes
  obtain ⟨⟨good,_⟩,_,⟨s,read,_,_,_,raw,_,current,a,bytes,⟨hit,_,signed⟩,rfl⟩,key,id⟩ := yes
  exact ⟨x,m,good,s,raw,a,read,current,bytes,hit,signed,key,id⟩

theorem threshold : choose veto n a b = .repair ↔ veto = false ∧ n+1 ≤ a := by
  cases veto <;> simp [choose] <;> split <;> simp_all <;> first | split <;> simp_all <;> omega | omega

theorem blocked : choose veto n a b = .infraBlocked ↔
    veto = false ∧ a ≤ n ∧ 9 ≤ b := by
  cases veto <;> simp [choose] <;> split <;> simp_all <;> first | split <;> simp_all <;> omega | omega

theorem counted (yes : action r v p xs = .repair) :
    p.veto = false ∧ ∃ ids : List Nat, ids.Nodup ∧ p.retries+1 ≤ ids.length ∧
      ∀ n ∈ ids, ∃ x ∈ xs, eligible p x.report = true ∧ ∃ lease w,
        QueueBinding.matched r x = some lease ∧
        admission r v x.report.signer x.report.entry = some w ∧
        w.target.key = p.live.key ∧ w.target.attempt = n := by
  obtain ⟨clear,limit⟩ := threshold.mp yes
  exact ⟨clear,_,distinct _ _ _ _ _,limit,fun _ m => deterministic m⟩

theorem neverRepair (h : ∀ x ∈ xs, admission r v x.report.signer x.report.entry = none) :
    action r v p xs ≠ .repair := by
  intro event
  obtain ⟨_,ids,_,enough,every⟩ := counted event
  cases ids with
  | nil => simp at enough
  | cons n ns =>
    obtain ⟨x,m,_,_,_,_,hit,_⟩ := every n (by simp)
    rw [h x m] at hit
    contradiction

#print axioms distinct
#print axioms accounted
#print axioms deterministic
#print axioms signedInfra
#print axioms threshold
#print axioms blocked
#print axioms counted
#print axioms neverRepair

end Wvn.QueueRetry
