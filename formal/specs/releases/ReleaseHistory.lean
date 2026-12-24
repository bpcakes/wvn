import ReleaseEvidence
import LogReplay
/- PS-WIRE-LOG-06 and PS-PROJ-07. One immutable ReleaseId, from an
   accepted publication to at most one explicit verdict. A check resolver
   must authenticate each evidence association before a verified transition.
   A release without checks has exactly zero promotion evidence IDs. -/
namespace Wvn.ReleaseHistory
open ReleaseEvidence

structure Decision where
  verified : Bool
  evidence : List Nat
  deriving DecidableEq

inductive Event where
  | publish (bundle : Bundle)
  | promoteOrFail (d : Decision)

inductive State where
  | absent
  | pending (bundle : Bundle)
  | final (bundle : Bundle) (verdict : Decision)
  deriving DecidableEq

abbrev Resolver := Nat → Nat → Bool → Bool

def valid (b : Bundle) (d : Decision) (resolve : Resolver) : Bool :=
  decide (d.evidence.length ≤ 128 ∧ b.checks.length ≤ 128) &&
  if d.verified then
    decide (b.checks.length = d.evidence.length) &&
    (b.checks.zip d.evidence).all (fun (c,e) => resolve c e true)
  else
    !d.evidence.isEmpty &&
    d.evidence.all (fun e => b.checks.any (fun c => resolve c e false))

theorem aligned (ok : valid b d resolve = true) (verified : d.verified = true) :
    b.checks.length = d.evidence.length ∧
    ∀ i (a : i < b.checks.length) (z : i < d.evidence.length),
      resolve b.checks[i] d.evidence[i] true = true := by
  simp only [valid, verified, if_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at ok
  refine ⟨ok.2.1, ?_⟩
  intro i a z
  have n : i < (b.checks.zip d.evidence).length := by rw [List.length_zip]; omega
  simpa only [List.getElem_zip] using ok.2.2 _ (List.getElem_mem n)

theorem allRequired (ok : valid b d resolve = true) (verified : d.verified = true)
    (m : checkId ∈ b.checks) :
    ∃ e ∈ d.evidence, resolve checkId e true = true := by
  obtain ⟨i,a,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨eq,each⟩ := aligned ok verified
  have z : i < d.evidence.length := by omega
  exact ⟨_,List.getElem_mem z,each i a z⟩

theorem concreteFailure (ok : valid b d resolve = true) (failed : d.verified = false) :
    d.evidence ≠ [] ∧ ∀ e ∈ d.evidence, ∃ c ∈ b.checks, resolve c e false = true := by
  have test := (Bool.and_eq_true_iff.mp ok).2
  simpa [failed, List.isEmpty_iff] using test

theorem empty (h : b.checks = []) :
    valid b d resolve = true ↔ d.verified = true ∧ d.evidence = [] := by
  cases v : d.verified <;> cases e : d.evidence <;> simp [valid,h,v,e]

def step (resolve : Resolver) : State → Event → Option State
  | .absent,.publish b => some (.pending b)
  | .pending b,.promoteOrFail d => if valid b d resolve then some (.final b d) else none
  | _,_ => none

def bundle : State → Option Bundle
  | .absent => none
  | .pending b | .final b _ => some b

theorem explicit (ok : step resolve s e = some (.final b d)) :
    s = .pending b ∧ e = .promoteOrFail d ∧ valid b d resolve = true := by
  cases s <;> cases e <;> simp [step] at ok
  obtain ⟨h,rfl,rfl⟩ := ok
  exact ⟨rfl,rfl,h⟩

theorem onlyOnce : step resolve (.final b d) e = none := by cases e <;> rfl

theorem preserved (known : bundle s = some b) (ok : step resolve s e = some t) : bundle t = some b := by
  cases s <;> cases e <;> simp [step,bundle] at known ok
  rw [← ok.2,bundle,known]

theorem immutable (known : bundle s = some b)
    (ok : LogReplay.replay (step resolve) s es = some t) : bundle t = some b := by
  induction es generalizing s with
  | nil => cases ok; exact known
  | cons e es ih =>
    obtain ⟨mid,hd,tl⟩ := LogReplay.committedPrefixes (step resolve) s t (before := [e]) (after := es) ok
    exact ih (preserved (e := e) known hd) tl

theorem noImplicit (resolve : Resolver) (b : Bundle) : LogReplay.replay (step resolve) .absent [.publish b] = some (.pending b) := rfl

#print axioms aligned
#print axioms allRequired
#print axioms concreteFailure
#print axioms empty
#print axioms explicit
#print axioms onlyOnce
#print axioms preserved
#print axioms immutable
#print axioms noImplicit

end Wvn.ReleaseHistory
