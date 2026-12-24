import AuthorityRoster
import ClockAuthority
/- PS-WIRE-LOG-01..02 and PS-PROJ-03. Reconstruct the controls from
   their signed log prefix. New facts come first, so lookup returns
   the last grant. Permanent names, keys and denials are append only.
   An AgentActor without a key is an attributed actor, never a signer. -/
namespace Wvn.AuthorityPrefix
open SequenceWire (Digest)
open WireCbor (Data)
open EntityRing (Owner Registry Entity)
open EntryMerkle (Hash)
open SignatureBinding (Verify)
open RootAction (Signer Command)
open AuthorityRoster (Actor)

structure Credential where
  who : Owner
  kid : Digest
  vk : Data

abbrev Permission := Option String × String × Nat

structure Book where
  repos : List (String × (Nat × ByteArray)) := []
  people : List Actor := []
  owners : List Owner := []
  keys : List Credential := []
  retired : List Digest := []
  denied : List Owner := []
  tokens : List ByteArray := []
  grants : List (Permission × Bool) := []
  runners : List ((String × String) × Bool) := []
  controlIdem : List (Option String × String × String) := []

def join (delta old : Book) : Book :=
  ⟨delta.repos ++ old.repos,delta.people ++ old.people,delta.owners ++ old.owners,
   delta.keys ++ old.keys,delta.retired ++ old.retired,delta.denied ++ old.denied,
   delta.tokens ++ old.tokens,delta.grants ++ old.grants,delta.runners ++ old.runners,
   delta.controlIdem ++ old.controlIdem⟩

def Book.seeds (s : Book) := s.repos.map (fun x => (x.1,x.2.2))
def Book.names (s : Book) := s.repos.map Prod.fst ++ s.owners.map Owner.name
def Book.role (s : Book) (r : Option String) (p : String) (k : Nat) :=
  s.grants.lookup (r,p,k) == some true

def Book.active (s : Book) (k : Credential) :=
  decide (k.who ∉ s.denied ∧ k.kid ∉ s.retired)
def Book.live (s : Book) := s.keys.filter s.active
def Book.owned (s : Book) (o : Owner) := s.live.filter (fun k => decide (k.who = o))
def Book.key (s : Book) (o : Owner) (d : Digest) :=
  ((s.owned o).find? fun k => decide (k.kid = d)).map Credential.vk

def Book.entity (s : Book) (o : Owner) : Entity :=
  ⟨o,(s.owned o).map Credential.kid,false,o.kind == 0 && s.role none o.name 0⟩

def Book.registry (s : Book) : Registry :=
  ⟨(s.owners.map s.entity).filter (fun e => !e.active.isEmpty),s.keys.map Credential.kid⟩

def Book.signer (s : Book) (k : Credential) : Signer :=
  ⟨k.who.name,k.who.kind,k.kid,k.vk,true,(s.entity k.who).admin,
    (s.repos.map Prod.fst).filter (fun r => s.role (some r) k.who.name 1),[]⟩

def Book.signers (s : Book) := s.live.map s.signer
def Book.writer (s : Book) : WriterAuthority.Keys := fun n => s.key ⟨3,n⟩
def Book.clock (s : Book) (tips : List Digest) : ClockAuthority.View :=
  ⟨s.registry,s.signers,tips⟩

def Book.good (s : Book) :=
  decide (s.names.Nodup ∧ s.controlIdem.Nodup ∧
    ∀ k ∈ s.keys, k.who ∈ s.owners) && EntityRing.good s.registry

variable {s : Book}

theorem live (k : Credential) : k ∈ s.live ↔
    k ∈ s.keys ∧ k.who ∉ s.denied ∧ k.kid ∉ s.retired := by
  simp [Book.live,Book.active]

theorem selected (ok : s.key o d = some vk) :
    ∃ k ∈ s.keys, k.who = o ∧ k.kid = d ∧ k.vk = vk ∧ o ∉ s.denied ∧ d ∉ s.retired := by
  obtain ⟨k,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  have eq : k.kid = d := by simpa using List.find?_some h
  obtain ⟨inLive,owner⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some h)
  obtain ⟨hist,no,active⟩ := (live k).mp inLive
  obtain rfl := of_decide_eq_true owner
  obtain rfl := eq
  exact ⟨_,hist,rfl,rfl,rfl,no,active⟩

theorem notRetired (key : d ∈ s.retired) : (join newFacts s).key o d = none := by
  cases h : (join newFacts s).key o d with
  | none => rfl
  | some _ =>
    obtain ⟨_,_,_,_,_,_,no⟩ := selected h
    exact (no (List.mem_append_right _ key)).elim

theorem denied (denial : o ∈ s.denied) : (join newFacts s).key o k = none := by
  cases h : (join newFacts s).key o k with
  | none => rfl
  | some _ =>
    obtain ⟨_,_,_,_,_,no,_⟩ := selected h
    exact (no (List.mem_append_right _ denial)).elim

theorem issuedOnce (ok : (join fresh old).good = true)
    (a : k ∈ fresh.keys) (b : j ∈ old.keys) : k.kid ≠ j.kid := by
  have nd := (EntityRing.invariants (Bool.and_eq_true_iff.mp ok).2).2.1
  simp only [Book.registry,join,List.map_append,List.nodup_append] at nd
  exact nd.2.2 _ (List.mem_map_of_mem a) _ (List.mem_map_of_mem b)

theorem activeAdmin (ok : s.good = true) :
    ∃ p k, k ∈ s.keys ∧ k.who = ⟨0,p⟩ ∧ k.who ∉ s.denied ∧ k.kid ∉ s.retired ∧
      s.grants.lookup (none,p,0) = some true := by
  have wf := EntityRing.invariants (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨e,mem,_,a⟩ := wf.2.2.2.1
  have nonempty := List.ne_nil_of_length_pos (wf.2.2.1 e mem).2.1
  obtain ⟨o,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
  obtain ⟨d,h⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨k,m,_⟩ := List.mem_map.mp h
  obtain ⟨l,r⟩ := List.mem_filter.mp m
  obtain ⟨prior,notDenied,active⟩ := (live k).mp l
  simp [Book.entity,Book.role] at a
  exact ⟨_,_,prior,by rw [of_decide_eq_true r,← a.1],notDenied,active,a.2⟩

def authorize (h : Hash) (v : Verify) (s : Book) (ep now tag : Nat) :
    Data → Option Command
  | .array [.bytes raw,key,sig] => do
    let d ← Digest.read key
    let p ← s.signers.find? (fun p => decide (p.kid = d))
    guard (EntityRing.resolves s.registry p)
    RootAction.inspect h v p ep now tag raw d sig
  | _ => none

theorem authorized (ok : authorize h v s ep now tag value = some c) :
    ∃ k ∈ s.keys, k.who ∉ s.denied ∧ k.kid ∉ s.retired ∧
      ∃ raw key sig, value = .array [.bytes raw,key,sig] ∧ Digest.read key = some k.kid ∧
        RootAction.inspect h v (s.signer k) ep now tag raw k.kid sig = some c ∧
        c.sponsor = k.who.name ∧ c.epoch = ep ∧ c.start ≤ now ∧ now < c.expiry := by
  unfold authorize at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨d,read,p,found,_,hit⟩ := ok
    obtain ⟨k,bound,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    obtain ⟨prior,yes,no⟩ := (live k).mp bound
    obtain ⟨_,rfl,_,_,epoch,actor,a,b,_⟩ := RootAction.qualified hit
    exact ⟨k,prior,yes,no,_,_,_,rfl,read,hit,actor,epoch,a,b⟩
  · contradiction

#print axioms live
#print axioms selected
#print axioms notRetired
#print axioms denied
#print axioms issuedOnce
#print axioms activeAdmin
#print axioms authorized

end Wvn.AuthorityPrefix
