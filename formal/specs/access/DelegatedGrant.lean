import SignatureBinding
import RepositoryAccess
import CheckedFrame

/- PS-WIRE-TOK-01. Decode the actual 14 fields and tie them to the
   verified issuer and exact signed bytes. Roles and ancestor liveness
   are evaluated separately at the caller's authorization cut. -/
namespace Wvn.DelegatedGrant
open WireCbor (Data)
open SequenceWire (Digest)
open RepositoryAccess (Path Lanes)
open GrantAncestry (TokenId Token)
open SignatureBinding (Verify)
open EntryMerkle (Hash)

structure Grant where
  id : TokenId
  ancestors : List TokenId
  issuer : Digest
  embedded : Option (Digest × Nat × ByteArray)
  actor : String
  kind : Nat
  sponsor : String
  runtime : Option String
  thread : String
  repos : List Digest
  verbs : Nat
  lanes : Lanes
  start : Nat
  expiry : Nat
  deriving DecidableEq

def Grant.parent (g : Grant) := g.ancestors.getLast?

def token : Data → Option TokenId
  | .bytes bs => some bs.data.toList
  | _ => none

def Grant.holder (g : Grant) := g.embedded.map Prod.fst

def Grant.pair (g : Grant) : Option (Digest × Data) :=
  g.embedded.map fun (id,alg,bytes) => (id,.array [.nat alg,.bytes bytes])

def Grant.root (g : Grant) := g.ancestors.headD g.id

def holder : Data → Option (Option (Digest × Nat × ByteArray))
  | .null => some none
  | .array [kid,.array [.nat alg,.bytes pk]] => do
    return some (← Digest.read kid,alg,pk)
  | _ => none

abbrev Settings := List (String × ByteArray × Nat)

def rawPath : Path → Data
  | [] => .null
  | parts => .text (String.intercalate "/" parts)

def rights (lanes : Lanes) :=
  [Data.array (lanes.allow.map rawPath),.array (lanes.deny.map rawPath)]

def scope (hash : Hash) (seeds : Settings) (root : TokenId)
    (repo : String) (lanes : Lanes) (d : Digest) : Bool :=
  (seeds.lookup repo).any fun (seed,alg) =>
    decide (seed.size = 32 ∧ root.length = 16 ∧ d.alg = alg) &&
    (JournalCbor.encodeAt 32 (.array (.text repo :: rights lanes))).any fun raw =>
      decide (EntryMerkle.evaluate hash alg
        ("wvn-tok-repo-v1".toUTF8.push 0 ++ seed ++ ⟨root.toArray⟩ ++ raw) = some d)

theorem committed (h : scope hsh seeds root repo lanes d = true) :
    ∃ seed raw, seeds.lookup repo = some (seed,d.alg) ∧ seed.size = 32 ∧ root.length = 16 ∧
      JournalCbor.encodeAt 32 (.array (.text repo :: rights lanes)) = some raw ∧
      hsh d.alg ("wvn-tok-repo-v1".toUTF8.push 0 ++ seed ++ ⟨root.toArray⟩ ++ raw) = some d.bytes := by
  simp only [scope,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨seed,alg⟩,found,⟨size,width,rfl⟩,raw,encoded,ev⟩ := h
  exact ⟨seed,raw,found,size,width,encoded,(EntryMerkle.observed ev).2.1⟩

def holderKey (h : Hash) (g : Grant) : Bool :=
  match g.pair with
  | none => true
  | some (kid,vk) => SignatureBinding.key h kid vk

theorem embeddedKey (ok : holderKey h g = true) (linked : g.pair = some (kid,vk)) :
    SignatureBinding.key h kid vk = true := by
  simpa [holderKey, linked] using ok

def rule : Data → Option Path
  | .null => some []
  | .text t => RepoPath.normalized t.toUTF8
  | _ => none

-- Path rules are an opening of a signed commitment. Only this
-- Repository is opened. No plaintext rights in a TokenClaims body.
def opened (g : Grant) : Data → Option Grant
  | .array [.array a,.array d] => do
    guard (SignedRecords.rule (.array a) && SignedRecords.rule (.array d))
    let l : Lanes := ⟨← a.mapM rule,← d.mapM rule⟩
    let bs ← JournalCbor.encodeAt 32 (.array [.array a,.array d])
    guard (JournalCbor.encodeAt 32 (.array (rights l)) = some bs)
    return { g with lanes := l }
  | _ => none

def attach : List Grant → List Data → Option (List Grant)
  | [],[] => some []
  | g::gs,d::ds => do return (← opened g d) :: (← attach gs ds)
  | _,_ => none

theorem opening (ok : opened g d = some g') :
    {g with lanes := g'.lanes} = g' ∧
    ∃ bs, JournalCbor.encodeAt 32 d = some bs ∧
      JournalCbor.encodeAt 32 (.array (rights g'.lanes)) = some bs := by
  unfold opened at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,_,bs,encoded,eq,rfl⟩ := ok
    exact ⟨rfl,bs,encoded,eq⟩
  · contradiction

theorem aligned (ok : attach gs ds = some ys) :
    ys.length = gs.length ∧ ys.length = ds.length ∧
    ∀ y ∈ ys, ∃ g ∈ gs, ∃ d ∈ ds, opened g d = some y := by
  induction gs generalizing ds ys with
  | nil => cases ds <;> simp [attach] at ok; simp [ok]
  | cons g gs ih =>
    cases ds with
    | nil => simp [attach] at ok
    | cons d ds =>
      simp [attach,Option.bind_eq_some_iff] at ok
      obtain ⟨x,one,xs,more,rfl⟩ := ok
      obtain ⟨a,b,c⟩ := ih more
      refine ⟨congrArg Nat.succ a,congrArg Nat.succ b,?_⟩
      intro y mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact ⟨g,List.mem_cons_self,d,List.mem_cons_self,one⟩
      · obtain ⟨z,mz,p,mp,h⟩ := c y m
        exact ⟨z,List.mem_cons_of_mem _ mz,p,List.mem_cons_of_mem _ mp,h⟩

def parse : Data → Option Grant
  | .array [.nat 1,.bytes i,.array ids,issuer,hk,.text actor,.nat kind,.text sponsor,
      runtime,.text thread,.array repos,.nat verbs,.nat start,.nat expiry] =>
    return ⟨i.data.toList,← ids.mapM token,← Digest.read issuer,← holder hk,
      actor,kind,sponsor,← SequenceWire.readString runtime,thread,← repos.mapM Digest.read,verbs,
      ⟨[],[]⟩,start,expiry⟩
  | _ => none

def extract (raw : ByteArray) : Option Grant := do
  let value ← RecordCbor.decode raw
  guard (0 < raw.size ∧ raw.size ≤ 16384 ∧ SignedRecords.claims value = true)
  parse value

def read (hash : Hash) (verify : Verify) (vk sig : Data) (raw : ByteArray) : Option Grant := do
  let g ← extract raw
  guard (SignatureBinding.accept hash verify 1 raw g.issuer vk sig)
  return g

-- The topology walker gets no plaintext Repository rights. Authorization
-- evaluates the root-bound commitment at the requested Repository.
def record (g : Grant) : Token :=
  ⟨g.id,g.parent,g.sponsor,if g.kind = 0 then .human else .fleet,
    CheckedFrame.key g.issuer,true,g.start,g.expiry,[],g.verbs.testBit 0⟩

variable {hash : Hash} {verify : Verify}

theorem exactInput (ok : read hash verify vk sig raw = some g) :
    (0 < raw.size ∧ raw.size ≤ 16384) ∧
    (∃ value, RecordCbor.decode raw = some value ∧ JournalCbor.encodeAt 32 value = some raw ∧
      SignedRecords.claims value = true ∧ parse value = some g) ∧
    SignatureBinding.accept hash verify 1 raw g.issuer vk sig = true := by
  simp [read,extract,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨value,decoded,⟨pos,len,shape⟩,parsed⟩,signed⟩ := ok
  exact ⟨⟨pos,len⟩,⟨value,decoded,(RecordCbor.canonical decoded).1,shape,parsed⟩,signed⟩

theorem issuerKey (ok : read hash verify vk sig raw = some g) :
    RecordCbor.verifyingKey vk = true ∧ RecordCbor.digest g.issuer.wire = true ∧
    ∃ bytes, JournalCbor.encodeAt 32 vk = some bytes ∧
      hash g.issuer.alg ("wvn-pubkey-v1".toUTF8.push 0 ++ bytes) = some g.issuer.bytes :=
  SignatureBinding.keyId (SignatureBinding.combined (exactInput ok).2.2).1

theorem signatureUse (ok : read hash verify vk sig raw = some g) :
    ∃ a pk s, vk = .array [.nat a,.bytes pk] ∧ sig = .array [.nat a,.bytes s] ∧
      verify a pk ByteArray.empty ("wvn-cap-token-v1".toUTF8.push 0 ++ raw) s = true := by
  obtain ⟨a,pk,s,msg,vk',sig',input,verified⟩ :=
    SignatureBinding.verified (SignatureBinding.combined (exactInput ok).2.2).2
  have eq : some ("wvn-cap-token-v1".toUTF8.push 0 ++ raw) = some msg := input
  cases Option.some.inj eq
  exact ⟨a,pk,s,vk',sig',verified⟩

theorem oneGrant (a : read hash verify vk sig raw = some g)
    (b : read hash' verify' vk' sig' raw = some g') : g = g' := by
  obtain ⟨_,⟨_,h,_,_,one⟩,_⟩ := exactInput a
  obtain ⟨_,⟨_,p,_,_,two⟩,_⟩ := exactInput b
  cases Option.some.inj (h.symm.trans p)
  exact Option.some.inj (one.symm.trans two)

theorem readPermission (g : Grant) :
    (record g).read = g.verbs.testBit 0 ∧ (record g).issuer = CheckedFrame.key g.issuer ∧
    (record g).parent = g.parent := ⟨rfl,rfl,rfl⟩

#print axioms committed
#print axioms embeddedKey
#print axioms opening
#print axioms aligned
#print axioms exactInput
#print axioms issuerKey
#print axioms signatureUse
#print axioms oneGrant
#print axioms readPermission

end Wvn.DelegatedGrant
