import PolicyDecision
import LandingApproval
/- PS-WIRE-TOK-02, PS-WIRE-POL-02 and PS-MUT-LAND-01.
   Policy owners can authorize a waiver in their own right. Interpret
   the conditional Human rule as applying to every vote.
   Votes bind the exact cut, reason, waived identities and writer epoch.
   Administrative votes never exempt a check under the new policy. -/
namespace Wvn.PolicyVotes

structure Cut where
  epoch : Nat
  repo : Nat
  branch : Nat
  tip : Option Nat
  basePolicy : Nat
  candidatePolicy : Nat
  revision : Nat
  waived : List Nat
  reason : Nat
  deriving DecidableEq

structure Vote where
  signed : Cut
  signer : Nat
  activeKey : Bool
  verified : Bool
  issued : Nat
  expires : Nat

structure Context where
  now : Nat
  globalAdmins : List Nat
  owners : List Nat
  humans : List Nat
  minimum : Nat
  required : List Nat

def humanRequired (c : Context) := c.owners.any (fun n => decide (n ∈ c.humans))

def valid (c : Context) (cut : Cut) (v : Vote) :=
  v.verified && v.activeKey &&
    decide (v.signed = cut ∧ v.issued ≤ c.now ∧ c.now < v.expires ∧
      v.signer ∈ c.owners ∧ (humanRequired c = true → v.signer ∈ c.humans))

def override (c : Context) (cut : Cut) (votes : List Vote) :=
  decide (0 < c.minimum ∧ c.minimum ≤ votes.length ∧ votes.length ≤ 64 ∧
    (votes.map Vote.signer).Nodup ∧ 0 < cut.waived.length ∧ cut.waived.length ≤ 128 ∧
    cut.waived.Nodup) &&
  cut.waived.all (fun id => decide (id ∈ c.required)) &&
  votes.all (valid c cut) &&
  !votes.isEmpty

theorem quorum (ok : override c cut votes = true) :
    0 < c.minimum ∧ c.minimum ≤ votes.length ∧ (votes.map Vote.signer).Nodup ∧
      ∃ v, v ∈ votes := by
  simp only [override,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨h,_⟩,_⟩,nonempty⟩ := ok
  refine ⟨h.1,h.2.1,h.2.2.2.1,?_⟩
  cases votes with
  | nil => contradiction
  | cons v _ => exact ⟨v,List.mem_cons_self⟩

theorem noReplay (ok : override c cut vs = true) (m : v ∈ vs) :
    v.signed = cut ∧ v.issued ≤ c.now ∧ c.now < v.expires ∧
      v.signer ∈ c.owners ∧ (humanRequired c = true → v.signer ∈ c.humans) := by
  have auth := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have good := List.all_eq_true.mp auth v m
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp good).2

theorem humanOwner (ok : override c cut vs = true) (m : v ∈ vs)
    (owner : x ∈ c.owners) (human : x ∈ c.humans) : v.signer ∈ c.humans :=
  (noReplay ok m).2.2.2.2 (List.any_eq_true.mpr ⟨x,owner,decide_eq_true human⟩)

def passed (base required passBase passCandidate waived : List Nat) :=
  base.all (fun k => decide (k ∈ passBase ∨ k ∈ waived)) &&
    required.all (fun k => decide (k ∈ passCandidate))

theorem neverCandidate (ok : passed base req a b waive = true) (duty : k ∈ req) :
    k ∈ b := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 k duty)

def policyChange (c : Context) (a b : PolicyDecision.Config)
    (reviewer : Nat) (bootstrap introducing : Bool) :=
  let consent := c.owners.contains reviewer
  PolicyDecision.allowed a b ||
    (consent && (!(bootstrap && introducing) || c.globalAdmins.contains reviewer))

theorem introduction (ok : policyChange c a b reviewer true true = true)
    (changed : PolicyDecision.allowed a b = false) :
    reviewer ∈ c.owners ∧ reviewer ∈ c.globalAdmins := by
  simpa [policyChange,changed] using ok

theorem risk (ok : policyChange c a b reviewer boot changed = true)
    (decrease : PolicyDecision.allowed a b = false) :
    reviewer ∈ c.owners := by
  simp [policyChange,decrease] at ok
  exact ok.1

def bootstrap : Context := ⟨20,[1],[1],[1,2],1,[]⟩

theorem leadAlone (a b : PolicyDecision.Config) (no : PolicyDecision.allowed a b = false) :
    2 ∈ [0,1,2] ∧ policyChange bootstrap a b 2 true true = false := by
  simp [policyChange,bootstrap,no]

theorem exempt (ok : PolicyDecision.allowed a b = true) :
    policyChange c a b reviewer boot change = true := by simp [policyChange,ok]

theorem staleWaiver (ok : override c x vs = true) (different : x ≠ y) :
    override d y vs = false := by
  apply Bool.eq_false_iff.mpr
  intro validY
  obtain ⟨_,_,_,v,m⟩ := quorum ok
  exact different ((noReplay ok m).1.symm.trans (noReplay validY m).1)

#print axioms quorum
#print axioms noReplay
#print axioms humanOwner
#print axioms neverCandidate
#print axioms introduction
#print axioms risk
#print axioms leadAlone
#print axioms exempt
#print axioms staleWaiver

end Wvn.PolicyVotes
