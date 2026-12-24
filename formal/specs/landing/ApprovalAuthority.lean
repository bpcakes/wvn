import DelegationCut
import RoleMatrix
import PolicyConfiguration
/- PS-WIRE-POL-01. Select the live principal key or the leaf holder
   key from the signed wire value. Check the full ancestor sequence with
   the same issuer, actor and denial view at approval and at landing. -/
namespace Wvn.ApprovalAuthority
open WireCbor (Data)
open SequenceWire (Digest)
open SignatureBinding (Verify)
open EntryMerkle (Hash)
open DelegatedGrant (Grant)

structure Record where
  repo : String
  change : String
  branch : String
  rev : Digest
  root : Digest
  base : Option Digest
  actor : String
  sponsor : String
  kind : Nat
  thread : String
  issued : Nat
  deriving DecidableEq

def parse : Data → Option Record
  | .array [_,.text r,.text c,.text branch,rev,t,base,.text a,.text s,.nat k,.text thread,.nat issued] =>
    return ⟨r,c,branch,← Digest.read rev,← Digest.read t,← SequenceWire.readDigest base,a,s,k,thread,issued⟩
  | _ => none

structure Target where
  repo : String
  change : String
  rev : Digest
  root : Digest
  base : Option Digest
  author : String
  sponsor : String
  thread : String
  created : Nat

structure Cut where
  live : DelegationCut.Snapshot
  actors : List (String × String)
  roles : List (String × Nat)
  principals : List (String × Digest)
  keys : List (Digest × Data)
  allowed : List Nat
  human : Bool
  independent : Bool

def eligible (c : Cut) (q : Target) (a : Record) :=
  decide (a.repo = q.repo ∧ a.change = q.change ∧ a.rev = q.rev ∧ a.root = q.root ∧ a.base = q.base ∧
    q.created ≤ a.issued ∧ a.issued ≤ c.live.now ∧ a.actor ≠ q.author ∧ a.thread ≠ q.thread ∧
    (a.actor,a.sponsor) ∈ c.actors ∧ (a.sponsor,a.kind) ∈ c.live.sponsors ∧
    (c.human = true → a.kind = 0) ∧ (c.independent = true → a.sponsor ≠ q.sponsor)) &&
  c.allowed.any (fun role => decide ((a.sponsor,role) ∈ c.roles)) &&
  RoleMatrix.permitted c.roles a.sponsor 12

def token (h : Hash) (v : Verify) (c : Cut) : Data → Option Grant
  | .array [.bytes raw,sig] => do
    let g ← DelegatedGrant.extract raw
    let vk ← c.keys.lookup g.issuer
    DelegatedGrant.read h v vk sig raw
  | _ => none

-- Only signed parent pairs supply unenrolled child verification keys.
-- Ancestry and live membership are checked separately at both cuts.
def supplied : Data → Option (Digest × Data)
  | .array [.bytes bs,_] => do return ← (← DelegatedGrant.extract bs).pair
  | _ => none

def extend (c : Cut) (rows : List Data) : Cut :=
  { c with keys := c.keys ++ rows.filterMap supplied }

def request (a : Record) : DelegationCut.Request := ⟨a.actor,a.sponsor,a.kind,3,a.repo,[]⟩

def delegated (c : Cut) (a : Record) (chain : List Grant) (kid : Digest) :=
  DelegationCut.approve c.live (request a) chain &&
  DelegationCut.approve {c.live with now := a.issued} (request a) chain &&
  (chain.getLast?).any fun g =>
    decide (g.thread = a.thread ∧ g.holder = some kid ∧ kid ∈ c.live.holders)

def signer (h : Hash) (v : Verify) (c : Cut) (a : Record) : Data → Option (Digest × Data)
  | .array [.nat 0,key] => do
    let kid ← Digest.read key
    guard (a.actor = a.sponsor ∧ (a.sponsor,kid) ∈ c.principals)
    return (kid,← c.keys.lookup kid)
  | .array [.nat 1,.array [.array rows,.array rules]] => do
    let signed ← rows.mapM (token h v (extend c rows))
    let chain ← DelegatedGrant.attach signed rules
    let g ← chain.getLast?
    let (kid,vk) ← g.pair
    guard (delegated c a chain kid)
    return (kid,vk)
  | _ => none

def check (h : Hash) (v : Verify) (c : Cut) (q : Target) (raw : ByteArray) : Option Record := do
  let value ← RecordCbor.decode raw
  guard (SignedRecords.signedApproval value)
  let .array [.bytes bs,auth,sig] := value | none
  let a ← parse (← RecordCbor.decode bs)
  guard (eligible c q a)
  let (kid,vk) ← signer h v c a auth
  guard (SignatureBinding.accept h v 4 bs kid vk sig)
  return a

variable {h : Hash} {v : Verify}

theorem distinct (ok : eligible c q a = true) :
    a.actor ≠ q.author ∧ a.thread ≠ q.thread ∧ (a.actor,a.sponsor) ∈ c.actors ∧
      (c.independent = true → a.sponsor ≠ q.sponsor) ∧
      ∃ role ∈ c.allowed, (a.sponsor,role) ∈ c.roles := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  grind

theorem interval (ok : eligible c q a = true) :
    q.created ≤ a.issued ∧ a.issued ≤ c.live.now := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.2.2.2.2.2.1,ok.1.1.2.2.2.2.2.2.1⟩

theorem authorizes (ok : eligible c q a = true) :
    ∃ role ∈ RoleMatrix.required 12, (a.sponsor,role) ∈ c.roles :=
  RoleMatrix.someRole (Bool.and_eq_true_iff.mp ok).2

theorem member (ok : token h v c row = some g) :
    ∃ raw sig vk, row = .array [.bytes raw,sig] ∧ c.keys.lookup g.issuer = some vk ∧
      DelegatedGrant.read h v vk sig raw = some g := by
  unfold token at ok
  split at ok
  · simp [Option.bind_eq_some_iff] at ok
    obtain ⟨g',found,vk,look,hit⟩ := ok
    have inGrant := hit
    simp [DelegatedGrant.read,found,guard,Option.bind_eq_some_iff] at inGrant
    obtain ⟨_,rfl⟩ := inGrant
    exact ⟨_,_,vk,rfl,look,hit⟩
  · contradiction

theorem ancestry (ok : signer h v c a (.array [.nat 1,.array [.array rows,.array rules]]) = some (kid,vk)) :
    kid ∈ c.live.holders ∧ ∃ signed chain g,
    rows.mapM (token h v (extend c rows)) = some signed ∧
    DelegatedGrant.attach signed rules = some chain ∧
    chain.getLast? = some g ∧ g.pair = some (kid,vk) ∧
    DelegationCut.approve c.live (request a) chain = true ∧
    ∀ x ∈ chain, x.id ∉ c.live.revoked := by
  simp [signer,guard,Option.bind_eq_some_iff,delegated,Option.any_eq_true] at ok
  obtain ⟨signed,verified,chain,opened,g,last,_,_,held,⟨now,_,_,_,_,_,live⟩,rfl,rfl⟩ := ok
  refine ⟨live,_,_,g,verified,opened,last,held,now,?_⟩
  intro x m denied
  exact Bool.noConfusion (now.symm.trans (DelegationCut.noRevoked m denied))

theorem authenticated (ok : check h v c q raw = some a) :
    eligible c q a = true ∧ ∃ bs auth sig kid vk,
      RecordCbor.decode raw = some (.array [.bytes bs,auth,sig]) ∧
      signer h v c a auth = some (kid,vk) ∧ SignatureBinding.accept h v 4 bs kid vk sig = true := by
  simp [check,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,decoded,_,rest⟩ := ok
  split at rest
  · simp [Option.bind_eq_some_iff] at rest
    obtain ⟨_,_,_,_,eligible,_,_,sign,auth,rfl⟩ := rest
    exact ⟨eligible,_,_,_,_,_,decoded,sign,auth⟩
  · contradiction

#print axioms distinct
#print axioms interval
#print axioms authorizes
#print axioms member
#print axioms ancestry
#print axioms authenticated

end Wvn.ApprovalAuthority
