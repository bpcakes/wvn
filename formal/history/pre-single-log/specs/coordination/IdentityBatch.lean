import Footprints
import RecoveryBudget
/- sharded CORE-04, sharded WIRE-CTL-05, sharded MUT-CTL-02. Two signer enrollments
   share an authenticated prefix. Key numbers stand for distinct octet
   strings. The stated local-key test is a negative control. The guarded
   selection also remembers revoked identities. -/
namespace Wvn.IdentityBatch
open Footprints JournalFrame

structure Enrollment where
  repo : Nat
  signer : Nat
  runner : Nat
  deriving DecidableEq

structure History where
  roster : List Nat
  admin : Nat
  past : List Enrollment

def keys (admin : Nat) (e : Enrollment) : SetPair :=
  ⟨[.ctl (.principal admin),.ctl (.roster e.repo)],[.ctl (.signer e.repo e.signer)]⟩

abbrev Distinct (rows : List Enrollment) :=
  (rows.map Enrollment.signer).Nodup ∧ (rows.map Enrollment.runner).Nodup

abbrev Eligible (h : History) (e : Enrollment) :=
  e.repo ∈ h.roster ∧ e.signer ∉ h.past.map Enrollment.signer ∧
  e.runner ∉ h.past.map Enrollment.runner

def stated (h : History) (es : List Enrollment) :=
  decide (1 ≤ es.length ∧ es.length ≤ 32 ∧ ∀ e ∈ es, Eligible h e) &&
    isolated (es.map (keys h.admin))

def guarded (h : History) (es : List Enrollment) :=
  stated h es && decide (Distinct es)

def history : History := ⟨[1,2],7,[]⟩
def duplicateKey : List Enrollment := [⟨1,8,2⟩,⟨2,8,3⟩]
def duplicateRunner : List Enrollment := [⟨1,8,2⟩,⟨1,9,2⟩]

theorem sharedKey : stated history duplicateKey = true ∧ ¬ Distinct (history.past ++ duplicateKey) ∧
    guarded history duplicateKey = false := by unfold Distinct; decide

theorem sharedRunner : stated history duplicateRunner = true ∧
    ¬ Distinct (history.past ++ duplicateRunner) ∧ guarded history duplicateRunner = false := by
  unfold Distinct
  decide

theorem nonvacuous : RecoveryBudget.control 3 0 0 0 = true ∧
    guarded history [⟨1,8,2⟩,⟨2,9,3⟩] = true := by decide

theorem allowed (ok : guarded h es = true) :
    (1 ≤ es.length ∧ es.length ≤ 32 ∧ ∀ e ∈ es, Eligible h e) ∧
      (es.map (keys h.admin)).Pairwise Footprints.Independent ∧ Distinct es := by
  simpa only [guarded,stated,Bool.and_eq_true,decide_eq_true_eq,allPairs,and_assoc] using ok

theorem preserves {h : History} (prior : Distinct h.past) (ok : guarded h es = true) :
    Distinct (h.past ++ es) := by
  obtain ⟨⟨_,_,fresh⟩,_,localKeys⟩ := allowed ok
  simp only [Distinct,List.map_append,List.nodup_append]
  exact ⟨⟨prior.1,localKeys.1,by
    rintro k old x member eq
    obtain ⟨e,hit,rfl⟩ := List.mem_map.mp member
    exact (fresh e hit).2.1 (eq ▸ old)⟩,⟨prior.2,localKeys.2,by
    rintro k old x member eq
    obtain ⟨e,hit,rfl⟩ := List.mem_map.mp member
    exact (fresh e hit).2.2 (eq ▸ old)⟩⟩

-- Removing a live binding never removes history. The same monotone
-- history is replayed after recovery, even when the roster has grown.
inductive Step : History → History → Prop where
  | enroll (ok : guarded h es = true) : Step h {h with past := h.past ++ es}
  | other {a b : History} (unchanged : a.past = b.past) : Step a b

inductive Reach : History → History → Prop where
  | init : Reach h h
  | next : Reach a b → Step b c → Reach a c

theorem monotone (trace : Reach start final) (initial : Distinct start.past) :
    Distinct final.past ∧ ∀ e ∈ start.past, e ∈ final.past := by
  induction trace with
  | init => exact ⟨initial,fun _ h => h⟩
  | next _ step ih =>
    cases step with
    | enroll ok => exact ⟨preserves ih.1 ok,fun e hit => List.mem_append_left _ (ih.2 e hit)⟩
    | other eq => rwa [←eq]

theorem noRevival (trace : Reach start final) (initial : Distinct start.past)
    (used : e ∈ start.past) (ok : guarded final es = true) (next : x ∈ es) :
    e.signer ≠ x.signer ∧ e.runner ≠ x.runner := by
  have past := (monotone trace initial).2 e used
  obtain ⟨_,key,runner⟩ := (allowed ok).1.2.2 x next
  exact ⟨fun eq => key (eq ▸ List.mem_map_of_mem past),
         fun eq => runner (eq ▸ List.mem_map_of_mem past)⟩

#print axioms sharedKey
#print axioms sharedRunner
#print axioms nonvacuous
#print axioms allowed
#print axioms preserves
#print axioms monotone
#print axioms noRevival
end Wvn.IdentityBatch
