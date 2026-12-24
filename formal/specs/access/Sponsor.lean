import SubmitJoin

/- PS-WIRE-TOK-01 and PS-MUT-PUB-01. Tie both ways of exercising
   a Sponsor's authority to the actor and provenance in the actual
   admitted Revision. Internal advances are handled separately by WriterRevision. -/
namespace Wvn.Sponsor
open CallerGrant (Call Proof signed)
open SubmitJoin (issue resolve caller access)
open DelegatedGrant (Grant)
open WireCbor (Data)

def attributed (s : DelegationCut.Snapshot) (h : SubmitGrant.Header) (gs : List Grant) :=
  h.kind ≤ 1 ∧ (h.sponsor,h.kind) ∈ s.sponsors ∧
  ((gs = [] ∧ h.actor = h.sponsor) ∨
    (∃ g, gs.getLast? = some g ∧ g.actor = h.actor ∧ g.thread = h.thread ∧
      g.runtime = h.runtime ∧ DelegationCut.approve s (SubmitGrant.action h) gs = true))

theorem attribution (ok : access c e p = some gs) :
    p ≠ .autonomous ∧ attributed c.authority.cut.live e.header gs := by
  cases p with
  | autonomous => contradiction
  | direct key =>
    simp [access,SubmitJoin.full] at ok
    obtain ⟨⟨⟨same,k,live⟩,_⟩,rfl⟩ := ok
    exact ⟨by simp, k,by rw [← same]; exact live,Or.inl ⟨rfl,same⟩⟩
  | delegated chain =>
    simp [access] at ok
    obtain ⟨⟨yes,_⟩,rfl⟩ := ok
    obtain ⟨proof,g,last,who,root,kind,rt,thread,_⟩ := SubmitGrant.actual yes
    obtain ⟨_,_,n,enrolled,_⟩ := DelegationCut.allLinks proof (List.mem_of_mem_getLast? last)
    rw [root,kind] at enrolled
    exact ⟨by simp,kind ▸ n,enrolled,Or.inr ⟨_,last,who,thread,rt,proof⟩⟩

theorem ancestor (ok : access c e p = some gs) (link : g ∈ gs) :
    g.sponsor = e.header.sponsor ∧ g.kind = e.header.kind ∧
    g.start ≤ c.authority.cut.live.now ∧ c.authority.cut.live.now < g.expiry ∧
    g.id ∉ c.authority.cut.live.revoked ∧ gs.length ≤ 9 ∧ (gs.map Grant.id).Nodup := by
  have yes := (SubmitGrant.actual (SubmitJoin.delegated ok link).2).1
  obtain ⟨root,kind,_,_,_,_,_,start,expiry,live,_⟩ := DelegationCut.allLinks yes link
  obtain ⟨len,unique,_⟩ := DelegationCut.finiteEvidence yes
  exact ⟨root,kind,start,expiry,live,len,unique⟩

theorem signature (ok : CallerGrant.check c v entry = some (q,p)) (client : p ≠ .autonomous) :
    ∃ k vk sig, signed c v q k vk sig = true := by
  have verified := (CallerGrant.adjudicated ok).2.1
  unfold CallerGrant.verify at verified
  split at verified
  · simp [CallerGrant.direct,guard,Option.bind_eq_some_iff] at verified
    obtain ⟨k,_,_,_,vk,_,proof,_⟩ := verified
    exact ⟨k,vk,_,proof⟩
  · simp [CallerGrant.delegated,guard,Option.bind_eq_some_iff] at verified
    obtain ⟨_,_,_,_,_,k,vk,_,proof,_⟩ := verified
    exact ⟨k,vk,_,proof⟩
  · split at verified <;> simp_all
  · contradiction

theorem provenance (ok : issue i c v req entry = some gs) :
    ∃ e q proof k vk sig role,
      resolve i c req entry = some e ∧
      CallerGrant.check (caller c e) v entry = some (q,proof) ∧ access c e proof = some gs ∧
      q.actor = e.header.actor ∧ q.sponsor = e.header.sponsor ∧ q.repo = e.header.repo ∧
      signed (caller c e) v q k vk sig = true ∧
      role ∈ RoleMatrix.required (CallerGrant.roleTag q) ∧ (e.header.sponsor,role) ∈ c.authority.cut.roles ∧
      attributed c.authority.cut.live e.header gs := by
  simp [issue,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨e,found,q,p,read,⟨actor,sponsor,repo⟩,yes⟩ := ok
  obtain ⟨client,live⟩ := attribution yes
  obtain ⟨k,vk,sig,auth⟩ := signature read client
  obtain ⟨role,permitted,granted⟩ := CallerGrant.roleAtCut read client
  rw [sponsor] at granted
  exact ⟨e,q,p,k,vk,sig,role,found,read,yes,actor,sponsor,repo,auth,permitted,granted,live⟩

theorem withdrawn (old : (e.header.sponsor,e.header.kind) ∉ c.authority.cut.live.sponsors) :
    access c e p = none := by
  cases test : access c e p with
  | none => rfl
  | some _ => exact False.elim (old (attribution test).2.2.1)

theorem independent (ok : ApprovalAuthority.check h v c q raw = some a)
    (mode : c.independent = true) :
    a.actor ≠ q.author ∧ a.thread ≠ q.thread ∧ a.sponsor ≠ q.sponsor := by
  obtain ⟨who,thread,_,other,_⟩ :=
    ApprovalAuthority.distinct (ApprovalAuthority.authenticated ok).1
  exact ⟨who,thread,other mode⟩

#print axioms attribution
#print axioms ancestor
#print axioms signature
#print axioms provenance
#print axioms withdrawn
#print axioms independent

end Wvn.Sponsor
