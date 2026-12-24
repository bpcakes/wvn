import PathDecision
/- §4.2. The signed payload is supplied separately from the request.
   Verified issuance is trusted here. The current view is taken again
   for every use, including a handoff during the same stream. -/
namespace Wvn.FetchDecision
open Fetch

structure Use where
  token : Nat
  repo : Nat
  root : Nat
  path : Nat
  blob : Nat
  now : Nat
  tokenExpiry : Nat
  activeToken : Bool
  activeSponsor : Bool
  published : Bool
  found : Option Nat
  scope : PathDecision.Scope

def allow (u : Use) (t : BlobReadTicket) (minted : Bool) :=
  decide (minted = true ∧ u.token = t.tokenId ∧ u.repo = t.repo ∧
    u.root = t.publishedRootRev ∧ u.path = t.authorizedPath ∧ u.blob = t.blob ∧
    u.now < min u.tokenExpiry t.expiresAt ∧ u.activeToken = true ∧ u.activeSponsor = true ∧
    u.published = true ∧ u.found = some u.blob) && PathDecision.effective u.scope u.path

def grant (u : Use) : Authority.Grant :=
  { PathDecision.grant u.scope with
    repo := u.repo
    expires := u.tokenExpiry
    valid := fun _ => u.activeToken = true ∧ u.activeSponsor = true }

def client (u : Use) : Client := ⟨⟨grant u,0,u.now,0⟩,u.token,u.repo⟩

theorem exact : allow u t minted = true ↔
    minted = true ∧ u.token = t.tokenId ∧ u.repo = t.repo ∧ u.root = t.publishedRootRev ∧
    u.path = t.authorizedPath ∧ u.blob = t.blob ∧ u.now < t.expiresAt ∧
    u.published = true ∧ u.found = some u.blob ∧ effective (client u) u.path := by
  simp [allow,client,grant,effective,Bundles.can,Authority.May,
    PathDecision.readPath,PathDecision.grant,Authority.EffectivePath,Nat.lt_min]
  grind

theorem issued (ok : allow u t true = true)
    (proof : Minted db issuer t.publishedRootRev t.authorizedPath t) :
    Authorized db (client u) u.blob (.issued t) := by
  obtain ⟨_,token,repo,_,path,blob,live,_,_,now⟩ := exact.mp ok
  exact .issued t issuer _ _ proof token.symm repo.symm blob.symm live (path ▸ now)

theorem sponsor {u : Use} (revoked : u.activeSponsor = false) : allow u t minted = false := by
  simp [allow,revoked]

theorem expiry {u : Use} {t : BlobReadTicket} (tooLate : u.tokenExpiry ≤ u.now ∨ t.expiresAt ≤ u.now) :
    allow u t minted = false := by
  have bad : ¬u.now < min u.tokenExpiry t.expiresAt := by omega
  simp [allow,bad]

theorem pathDenied {u : Use} {t : BlobReadTicket} (deny : PathDecision.effective u.scope t.authorizedPath = false) :
    allow u t minted = false := by
  by_cases same : u.path = t.authorizedPath
  · simp [allow,same,deny]
  · simp [allow,same]

#print axioms exact
#print axioms issued
#print axioms sponsor
#print axioms expiry
#print axioms pathDenied
end Wvn.FetchDecision
