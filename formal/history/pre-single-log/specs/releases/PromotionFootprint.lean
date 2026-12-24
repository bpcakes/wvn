import FrameKeys
import CheckDecision
/- sharded MUT-CHK-02 × sharded MUT-REL-01. The last retained async Receipt
   decides more than the fate of the job that produced it. Promotion
   reads earlier Receipts too and writes a track-wide pointer. -/
namespace Wvn.PromotionFootprint
open Footprints

def policy (id : Nat) : CheckDecision.Policy :=
  ⟨⟨1,id,1,1,true⟩,false,false,false,some 1,some 50,[1],[1]⟩

def row (id signer : Nat) : CheckDecision.Row :=
  ⟨(policy id).key,true,0,true,true,1,signer,1,false,id,none,0,1,5,7⟩

structure Pending where
  denied : List Nat
  passed : List CheckDecision.Row
  verified : Bool

def eligible (p : Pending) (id : Nat) :=
  CheckDecision.satisfied (policy id) ⟨7,0,10,id,0,0,[1,2],p.denied,[]⟩ p.passed

def initial : Pending := ⟨[],[row 1 1],false⟩

def revoke (p : Pending) := {p with denied := 1 :: p.denied}

def settle (p : Pending) :=
  let q := {p with passed := row 2 2 :: p.passed}
  {q with verified := eligible q 1 && eligible q 2}

-- A projection of the declared SettleJobRecord selectors for a retained
-- Receipt with physically distinct packs. Both jobs were pre-dispatched.
def declared (signer job pack : Nat) : SetPair :=
  ⟨[.repo (.job 0 job 1),.repo (.denial (.signer signer))],
    [.repo (.job 0 job 1),.repo (.pack pack)]⟩

theorem declaredPair :
    unrelated (sync (.signer 1)) (declared 2 2 2) = true ∧
    unrelated (declared 2 2 2) (sync (.signer 1)) = true := by decide

theorem dependsOnFirst :
    eligible initial 1 = true ∧ eligible initial 2 = false ∧
    (settle initial).verified = true ∧ (settle (revoke initial)).verified = false := by decide

theorem orderMatters :
    (settle (revoke initial)).verified ≠ (revoke (settle initial)).verified := by decide

-- Two distinct PendingChecks bundles share a track. A single final
-- settlement writes both the per-Release status and the track pointer.
def promote (id : Nat) (_old : Nat) := id

theorem sameTrack :
    unrelated (declared 1 1 1) (declared 2 2 2) = true ∧
    promote 1 (promote 2 0) ≠ promote 2 (promote 1 0) := by decide

structure Reads where
  signers : List Nat
  scopes : List Nat
  qualified : List (Nat × Nat × Nat × Nat)
  jobs : List (Nat × Nat × Nat)

def extend (p : SetPair) (release track : Nat) (r : Reads) : SetPair :=
  ⟨p.reads ++ r.signers.map (fun k => .repo (.denial (.signer k))) ++
    r.scopes.map (fun d => .repo (.taint d)) ++
    r.qualified.map (fun (c,d,t,b) => .repo (.scopeQual c d t b)) ++
    r.jobs.map (fun (k,j,a) => .repo (.job k j a)),
    .repo (.release release) :: .repo (.track track) :: p.writes⟩

theorem protectsPriorSigner {r : Reads} (uses : k ∈ r.signers) :
    ¬Independent (sync (.signer k)) (extend p rid tr r) :=
  relied (k := Key.repo (.denial (.signer k))) (by simp [sync]) (by simp [extend,uses])

theorem protectsTrack (writes : Key.repo (.track t) ∈ x.writes) :
    ¬Independent x (extend y rid t r) :=
  sharedWrite writes (by simp [extend])

theorem protectsBundle : ¬Independent (extend x rid t r) (extend y rid u q) :=
  sharedWrite (k := Key.repo (.release rid)) (by simp [extend]) (by simp [extend])

theorem protectsGeneration {r : Reads} (uses : d ∈ r.scopes)
    (bump : Key.repo .taintAll ∈ x.writes) : ¬Independent x (extend y rid t r) := by
  intro ok
  have k : Key.repo (.taint d) ∈ (extend y rid t r).reads := by simp [extend,uses]
  have no := ok.1 _ bump _ (List.mem_append_left _ k)
  exact Bool.false_ne_true (no.symm.trans taintEpoch.1)

theorem protectsQualification {r : Reads} (uses : (c,d,t,k) ∈ r.qualified)
    (writes : Key.repo (.scopeQual c d t k) ∈ x.writes) : ¬Independent x (extend y rid tr r) :=
  relied writes (by simp [extend]; exact .inr ⟨c,d,t,k,uses,rfl,rfl,rfl,rfl⟩)

theorem protectsJob {r : Reads} (uses : (k,j,a) ∈ r.jobs)
    (writes : Key.repo (.job k j a) ∈ x.writes) : ¬Independent x (extend y rid tr r) :=
  relied writes (by simp [extend]; exact .inr ⟨k,j,a,uses,rfl,rfl,rfl⟩)

#print axioms declaredPair
#print axioms dependsOnFirst
#print axioms orderMatters
#print axioms sameTrack
#print axioms protectsPriorSigner
#print axioms protectsTrack
#print axioms protectsBundle
#print axioms protectsGeneration
#print axioms protectsQualification
#print axioms protectsJob
end Wvn.PromotionFootprint
