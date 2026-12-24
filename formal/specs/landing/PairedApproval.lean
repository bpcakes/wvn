import RevisionBasis
/- PS-WIRE-POL-01 and PS-MUT-LAND-01. Use the same signed envelope
   at both cuts. Re-read the approved header for the author, sponsor,
   thread and base, instead of trusting carry-forward metadata. -/
namespace Wvn.PairedApproval
open EntryMerkle (Hash)
open SignatureBinding (Verify)
open ApprovalAuthority (Cut Target)
open RevisionBasis (Pair source destination)
open LandingGroup (Row)
open SequenceWire (Digest)
open WireCbor (Data)

structure Prior where
  ordinal : Nat
  vote : Data
  active : Cut
  live : Cut
  approved : Pair
  landed : Pair

def original (d : Data) : Option Data := do
  guard (LogSchemas.inspect d = some 12)
  let .array [_,_,.array [a,_,_]] := d | none
  return a

-- A prior, byte-identical ApproveRevision can preserve validity across
-- expiry. Recheck every role, roster row, key and revocation at landing.
-- Only the validity instant for already recorded tokens can be historical.
def reconsider (p : Prior) : Cut :=
  {p.live with live := {p.live.live with now := p.active.live.now}}

theorem liveEvidence :
    (reconsider p).live.revoked = p.live.live.revoked ∧
    (reconsider p).live.issuers = p.live.live.issuers ∧
    (reconsider p).live.holders = p.live.live.holders ∧
    (reconsider p).live.enrolled = p.live.live.enrolled ∧
    (reconsider p).live.deniedActors = p.live.live.deniedActors ∧
    (reconsider p).keys = p.live.keys ∧ (reconsider p).roles = p.live.roles ∧
    (reconsider p).principals = p.live.principals := by simp [reconsider]

def agreed (h : Hash) (v : Verify) (x : Row) (p : Prior) (q : Target) (raw : ByteArray) :=
  decide (ApprovalAuthority.check h v p.active q raw = some x.approval ∧
    ApprovalAuthority.check h v (reconsider p) q raw = some x.approval)

def confirm (h : Hash) (v : Verify) (n now : Nat) (p : Prior) (x : Row) :
    Option (Option Digest) := do
  guard (p.ordinal < n ∧ p.active.live.now ≤ now ∧ p.live.live.now = now)
  let old ← original p.vote
  guard (RecordEquality.same 32 old x.envelope)
  let raw ← JournalCbor.encodeAt 32 x.envelope
  let q ← source h x.approval.rev p.approved
  guard (agreed h v x p q raw)
  let target ← destination h x p.landed
  guard (x.revision = x.approval.rev → x.approval.base = target ∧ x.approval.root = x.root)
  return target

variable {h : Hash} {v : Verify}

theorem checked (ok : confirm h v n now p x = some t) :
    p.ordinal < n ∧ p.active.live.now ≤ now ∧ p.live.live.now = now ∧
    original p.vote = some x.envelope ∧ destination h x p.landed = some t ∧
    (x.revision = x.approval.rev → x.approval.base = t ∧ x.approval.root = x.root) ∧
    ∃ q raw, source h x.approval.rev p.approved = some q ∧
      JournalCbor.encodeAt 32 x.envelope = some raw ∧
      ApprovalAuthority.check h v p.active q raw = some x.approval ∧
      ApprovalAuthority.check h v (reconsider p) q raw = some x.approval := by
  simp [confirm,guard,Option.bind_eq_some_iff,agreed] at ok
  obtain ⟨⟨time,first,last⟩,_,old,eq,raw,bytes,q,src,both,dst,same⟩ := ok
  rw [RecordEquality.equal eq] at old
  exact ⟨time,first,last,old,dst,same,_,_,src,bytes,both⟩

theorem afterCreation (ok : confirm h v n now p x = some t) :
    ∃ header, RevisionBasis.fetch h x.approval.rev p.approved.header = some header ∧
    header.created ≤ x.approval.issued ∧ x.approval.issued ≤ p.active.live.now ∧
    p.active.live.now ≤ now := by
  obtain ⟨_,elapsed,_,_,_,_,q,raw,src,_,a,_⟩ := checked ok
  have time := ApprovalAuthority.interval (ApprovalAuthority.authenticated a).1
  obtain ⟨z,_,fetch,_,rfl,_⟩ := RevisionBasis.original src
  exact ⟨z,fetch,time.1,time.2,elapsed⟩

theorem noRevival (ok : confirm h v n now p x = some t) :
    ∃ q raw, ApprovalAuthority.check h v p.active q raw = some x.approval ∧
      ApprovalAuthority.check h v (reconsider p) q raw = some x.approval ∧
      ∀ rows rules kid key, ApprovalAuthority.signer h v (reconsider p) x.approval
        (.array [.nat 1,.array [.array rows,.array rules]]) = some (kid,key) →
        kid ∈ p.live.live.holders := by
  obtain ⟨_,_,_,_,_,_,q,raw,_,_,a,b⟩ := checked ok
  exact ⟨q,raw,a,b,fun _ _ _ _ s => (ApprovalAuthority.ancestry s).1⟩

theorem roles (ok : confirm h v n now p x = some t) :
    (∃ i ∈ p.active.allowed, (x.approval.sponsor,i) ∈ p.active.roles) ∧
    (∃ j ∈ p.live.allowed, (x.approval.sponsor,j) ∈ p.live.roles) ∧
    ∃ header, RevisionBasis.fetch h x.approval.rev p.approved.header = some header ∧
      x.approval.actor ≠ header.actor ∧ x.approval.thread ≠ header.thread ∧
      (p.live.independent = true → x.approval.sponsor ≠ header.sponsor) := by
  obtain ⟨_,_,_,_,_,_,q,raw,src,_,a,b⟩ := checked ok
  obtain ⟨_,_,_,_,role⟩ := ApprovalAuthority.distinct (ApprovalAuthority.authenticated a).1
  obtain ⟨k,w,_,ind,role'⟩ := ApprovalAuthority.distinct (ApprovalAuthority.authenticated b).1
  obtain ⟨z,_,fetch,_,rfl,_⟩ := RevisionBasis.original src
  exact ⟨role,role',z,fetch,k,w,ind⟩

theorem revokedAtLanding (denied : ∀ role ∈ p.live.allowed,
    (x.approval.sponsor,role) ∉ p.live.roles) : confirm h v n now p x = none := by
  cases eq : confirm h v n now p x with
  | none => rfl
  | some t =>
    obtain ⟨_,⟨role,u,e⟩,_⟩ := roles eq
    exact False.elim (denied _ u e)

-- Here .null is an internal absence marker, never a new log entry.
-- An embedded vote without an earlier ApproveRevision has to be valid
-- now. It cannot inherit the expiry exception for a recorded vote.
def embedded (p : Prior) : Bool := match p.vote with
  | .null => true
  | _ => false

def directAtLanding (h : Hash) (v : Verify) (n now : Nat) (p : Prior) (x : Row) :
    Option (Option Digest) := do
  guard (p.ordinal = n ∧ p.live.live.now = now)
  let raw ← JournalCbor.encodeAt 32 x.envelope
  let q ← source h x.approval.rev p.approved
  guard (ApprovalAuthority.check h v p.live q raw = some x.approval)
  let target ← destination h x p.landed
  guard (x.revision = x.approval.rev → x.approval.base = target ∧ x.approval.root = x.root)
  return target

def validate (h : Hash) (v : Verify) (n now : Nat) (p : Prior) (x : Row) :=
  if embedded p then directAtLanding h v n now p x else confirm h v n now p x

theorem liveOnly (ok : validate h v n now p x = some t) (inlineVote : embedded p = true) :
    p.ordinal = n ∧ p.live.live.now = now ∧ destination h x p.landed = some t ∧
    ∃ q raw, source h x.approval.rev p.approved = some q ∧
      JournalCbor.encodeAt 32 x.envelope = some raw ∧
      ApprovalAuthority.check h v p.live q raw = some x.approval := by
  simp [validate,inlineVote,directAtLanding,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨idx,clock⟩,raw,encode,q,source,verified,dest,_⟩ := ok
  exact ⟨idx,clock,dest,q,raw,source,encode,verified⟩

theorem priorOrLive (ok : validate h v n now p x = some t) :
    ((p.ordinal = n ∧ embedded p = true) ∨
      (p.ordinal < n ∧ original p.vote = some x.envelope ∧
        ∃ i ∈ p.active.allowed, (x.approval.sponsor,i) ∈ p.active.roles)) ∧
    (∃ i ∈ p.live.allowed, (x.approval.sponsor,i) ∈ p.live.roles) := by
  cases mode : embedded p with
  | false =>
    have old : confirm h v n now p x = some t := by simpa [validate,mode] using ok
    have result := checked old
    have both := roles old
    exact ⟨.inr ⟨result.1,result.2.2.2.1,both.1⟩,both.2.1⟩
  | true =>
    obtain ⟨eq,_,_,_,_,_,_,approved⟩ := liveOnly ok mode
    exact ⟨.inl ⟨eq,rfl⟩,(ApprovalAuthority.distinct (ApprovalAuthority.authenticated approved).1).2.2.2.2⟩

#print axioms liveEvidence
#print axioms checked
#print axioms afterCreation
#print axioms noRevival
#print axioms roles
#print axioms revokedAtLanding
#print axioms liveOnly
#print axioms priorOrLive

end Wvn.PairedApproval
