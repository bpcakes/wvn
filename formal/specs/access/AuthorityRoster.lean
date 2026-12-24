import EntityRing
import DelegationCut
/- PS-WIRE-TOK-02, PS-WIRE-LOG-02, PS-MUT-LOG-02. Signer eligibility
   comes from the same pre-entry registry as the key mutation. A role
   change never creates a key. Revoking the final administrator is
   tested on the aggregate post-frame set. -/
namespace Wvn.AuthorityRoster
open EntityRing
open SequenceWire (Digest)
open WireCbor (Data)
open EntryMerkle (Hash)
open SignatureBinding (Verify)
variable {hash : Hash} {verify : Verify}

def added (hash : Hash) : Data → Option (Option Digest)
  | .null => some none
  | .array [key,vk] => do
    let d ← Digest.read key
    guard (SignatureBinding.key hash d vk)
    return some d
  | _ => none

def mutation (hash : Hash) (c : RootAction.Command) : Option Rotation := do
  let .array [.array [.nat k,.text n],extra,old] := c.fields | none
  return ⟨⟨k,n⟩,← added hash extra,← SequenceWire.readDigest old⟩

def apply (hash : Hash) (verify : Verify) (s : Registry) (p : RootAction.Signer)
    (epoch now : Nat) (bs : ByteArray) (kid : Digest) (sig : Data) : Option Registry := do
  guard (good s && resolves s p)
  let c ← RootAction.inspect hash verify p epoch now 4 bs kid sig
  let r ← mutation hash c
  rotate s r

theorem addition (ok : added hash x = some (some k)) :
    ∃ key vk, x = .array [key,vk] ∧ Digest.read key = some k ∧
      SignatureBinding.key hash k vk = true := by
  unfold added at ok
  split at ok
  · cases ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    exact ⟨_,_,rfl,ok.1,ok.2⟩
  · contradiction

theorem target (ok : mutation hash c = some r) :
    ∃ add old, c.fields = .array [.array [.nat r.owner.kind,.text r.owner.name],add,old] ∧
      added hash add = some r.add ∧ SequenceWire.readDigest old = some r.retire := by
  unfold mutation at ok
  split at ok
  · simp [Option.bind_eq_some_iff] at ok
    obtain ⟨_,a,_,b,rfl⟩ := ok
    exact ⟨_,_,by assumption,a,b⟩
  · contradiction

theorem resolved (ok : apply hash verify s p epoch now bs kid sig = some t) :
    good s = true ∧ resolves s p = true ∧ ∃ c r,
      RootAction.inspect hash verify p epoch now 4 bs kid sig = some c ∧
      mutation hash c = some r ∧ rotate s r = some t := by
  simp [apply,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨init,signer⟩,c,hit,r,cfg,rot⟩ := ok
  exact ⟨init,signer,c,r,hit,cfg,rot⟩

theorem selfOrAdministrator
    (ok : apply hash verify s p epoch now bs kid sig = some t) :
    ∃ r, rotate s r = some t ∧
      ((p.kind = 0 ∧ p.globalAdmin = true) ∨
       (r.owner = ⟨p.kind,p.name⟩ ∧ p.kind ∈ [0,2,3])) := by
  obtain ⟨_,_,c,r,hit,change,rot⟩ := resolved ok
  obtain ⟨body,_,_,guard,_⟩ := RootAction.qualified hit
  have tag := (RootAction.decoded body).2.2.2.2
  obtain ⟨add,old,shape,_⟩ := target change
  refine ⟨r,rot,?_⟩
  simp [RootAction.authorized,RootAction.self,RootAction.localAdmin,tag,shape] at guard
  rcases guard with h|⟨kind,member,name⟩
  · exact Or.inl h
  · right
    simp [←kind,←name,member]

theorem signedByCurrent (ok : apply hash verify s p epoch now bs kid sig = some t) :
    ∃ e ∈ s.entities, e.owner = ⟨p.kind,p.name⟩ ∧ e.revoked = false ∧ kid ∈ e.active ∧
      SignatureBinding.accept hash verify 3 bs kid p.vk sig = true := by
  obtain ⟨_,roster,_,_,hit,_⟩ := resolved ok
  obtain ⟨e,member,owner,live,_,key⟩ := active roster
  obtain ⟨_,eq,_,_,_,_,_,_,proof⟩ := RootAction.qualified hit
  exact ⟨e,member,owner,live,eq.symm ▸ key,proof⟩

structure Actor where
  name : String
  kind : Nat
  sponsor : String

def legalEnrollment (roots : List (String × Nat)) (a : Actor) (initial : Option Digest) :=
  if a.kind = 2 then
    decide (initial = none ∧ a.name ≠ a.sponsor) &&
    roots.any (fun row => decide (row.1 = a.sponsor ∧ row.2 ≤ 1))
  else decide (a.kind ≤ 1 ∧ a.sponsor = a.name ∧ initial ≠ none)

theorem delegated (ok : legalEnrollment roots a initial = true) (agent : a.kind = 2) :
    initial = none ∧ a.name ≠ a.sponsor ∧ ∃ k, (a.sponsor,k) ∈ roots ∧ k ≤ 1 := by
  simp [legalEnrollment,agent] at ok
  obtain ⟨⟨i,n⟩,_,k,m,eq,h⟩ := ok
  exact ⟨i,n,k,eq ▸ m,h⟩

theorem direct (ok : legalEnrollment roots a initial = true) (principal : a.kind ≠ 2) :
    a.kind ≤ 1 ∧ a.sponsor = a.name ∧ initial ≠ none := by
  simpa [legalEnrollment,principal] using ok

def action (e : Entity) (admins revoked : List Owner) :=
  {e with admin := decide (e.owner ∈ admins), revoked := e.revoked || decide (e.owner ∈ revoked)}

def commit (s : Registry) (admins revoked : List Owner) :=
  let t := {s with entities := s.entities.map (fun x => action x admins revoked)}
  if good t then some t else none

theorem postFrame (ok : commit s admins denied = some t) :
    ∃ e ∈ s.entities, e.owner.kind = 0 ∧ e.revoked = false ∧
      e.owner ∈ admins ∧ e.owner ∉ denied ∧ e.active ≠ [] := by
  unfold commit at ok
  dsimp only at ok
  split at ok
  · rename_i post
    have facts := invariants post
    obtain ⟨e,m,live,admin⟩ := facts.2.2.2.1
    have lim := facts.2.2.1 e m
    obtain ⟨a,prior,rfl⟩ := List.mem_map.mp m
    have owner := lim.2.2.2.2 admin
    simp only [action,Bool.or_eq_false_iff,decide_eq_false_iff_not] at live
    refine ⟨a,prior,owner,live.1,of_decide_eq_true admin,live.2,?_⟩
    exact List.ne_nil_of_length_pos lim.2.1
  · contradiction

#print axioms addition
#print axioms target
#print axioms resolved
#print axioms selfOrAdministrator
#print axioms signedByCurrent
#print axioms delegated
#print axioms direct
#print axioms postFrame

end Wvn.AuthorityRoster
