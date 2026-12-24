import ScopeMaterial
/- Negative qualification evidence has no QueueTarget. Accept only the
   actual deterministic runner report on the negative fixture and a
   byte-contiguous diagnostic match. An infrastructure error cannot
   manufacture qualification. Tag 15 requires a nonempty diagnostic.
   The empty term is available to test a plain failing release job. -/
namespace Wvn.NegativeControl
open WireCbor (Data)
open SequenceWire (Digest)
open ReceiptRule (Enrollment Identity)
open SignatureBinding (Verify)
open EvidenceClosure (Reader opened)
open ReceiptCut (Entry addSources)

def includes (term doc : List UInt8) :=
  (List.range (doc.length+1)).any (fun n => term.isPrefixOf (doc.drop n))

theorem substring : includes term doc = true ↔ term <:+: doc := by
  simp only [includes,List.any_eq_true,List.mem_range,List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨i,_,tail,h⟩
    exact ⟨doc.take i,tail,by rw [List.append_assoc,h,List.take_append_drop]⟩
  · rintro ⟨a,b,rfl⟩
    refine ⟨a.length,by simp; omega,b,?_⟩
    simp

structure Target where
  key : Identity
  sid : Digest
  root : Digest
  diagnostic : String

structure Record where
  repo : String
  sid : Digest
  name : String
  performer : String
  signer : Digest
  epoch : Nat
  origin : Data
  added : List Data

def parse : Data → Option Record
  | .array [.text repo,.nat 14,.array [sid,o,.nat 1,.null,.null,.array packs]] => do
    let .array [.text owner,.nat 0,.text name,_,.text runner,kid,_,.nat epoch] := o | none
    guard (owner = repo)
    return ⟨repo,← Digest.read sid,name,runner,← Digest.read kid,epoch,o,packs⟩
  | _ => none

def slot (e : Entry) : Option Record := do
  let value ← RecordCbor.decode e.raw
  guard (LogSchemas.inspect value = some 14)
  parse value

structure Report where
  origin : Data
  root : Digest
  base : Option Digest
  spec : Digest
  scope : Digest
  log : Option Digest
  blob : Option Digest
  strict : Bool
  diagnostic : String

def decodeText (raw : ByteArray) : Option String := do
  let .array [.nat 1,.bytes salt,.text msg] ← RecordCbor.decode raw | none
  guard (salt.size = 32 ∧ msg.toUTF8.size ≤ 16384)
  return msg

theorem saltedText (ok : decodeText raw = some msg) :
    ∃ salt, RecordCbor.decode raw = some (.array [.nat 1,.bytes salt,.text msg]) ∧
      salt.size = 32 ∧ msg.toUTF8.size ≤ 16384 := by
  simp [decodeText,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,decoded,shape⟩ := ok
  split at shape
  · simp [Option.bind_eq_some_iff] at shape
    obtain ⟨size,equal⟩ := shape
    subst msg
    exact ⟨_,decoded,by simpa using size⟩
  · contradiction

def text (r : Reader) : Option Digest → Option String
  | none => some ""
  | some d => (opened r d 3).bind decodeText

theorem wholeBlob (ok : text r (some d) = some s) :
    d ∉ r.removed ∧ ∃ raw salt, opened r d 3 = some raw ∧
      RecordCbor.decode raw = some (.array [.nat 1,.bytes salt,.text s]) ∧
      salt.size = 32 ∧ s.toUTF8.size ≤ 16384 := by
  obtain ⟨raw,hit,decoded⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨xs,read,bounds⟩ := saltedText decoded
  exact ⟨(EvidenceClosure.supported hit).2.1,raw,xs,hit,read,bounds⟩

def unpack (r : Reader) : Data → Option Report
  | .array [.nat 1,o,.array [_,_,_,_,_,.flag strict,_,_,_,_],.array [.nat 1,.array [.nat 1,root,base,spec,scope,.null,.nat code,
      .flag true,.flag true,.nat 0,log,summary]]] => do
    guard (0 < code)
    let d ← SequenceWire.readDigest summary
    return ⟨o,← Digest.read root,← SequenceWire.readDigest base,← Digest.read spec,← Digest.read scope,
      ← SequenceWire.readDigest log,d,strict,← text r d⟩
  | _ => none

def grant (x : Target) (s : Record) : Enrollment :=
  ⟨x.key.repo,s.performer,s.signer,x.key.platform,x.key.assurance⟩

def binds (x : Target) (s : Record) (a : Report) :=
  decide (x.key.repo = s.repo ∧ x.key.checkId = s.name ∧ x.sid = s.sid ∧
    x.root = a.root ∧ x.key.spec = a.spec) &&
    RecordEquality.same 32 s.origin a.origin &&
    includes x.diagnostic.toUTF8.toList a.diagnostic.toUTF8.toList

def prior (r : Reader) (s : Record) (e : Entry) : Option Reader := do
  let own ← addSources s.added e.sources.additions
  let ps ← PackLookup.catalog r.hash s.repo (e.sources.prior ++ own)
  guard ((ps.map CatalogFrame.Pack.key).Nodup)
  return {r with packs := ps}

def present (r : Reader) (a : Report) :=
  decide (text r a.blob = some a.diagnostic) && (opened r a.spec 11).isSome && (opened r a.scope 10).any (ReceiptCut.coverage r a.root) &&
    (EvidenceClosure.logFile r a.log).any fun ks =>
      decide ((EvidenceClosure.counted ks.eraseDups).length ≤ 4096)

def resolve (r : Reader) (v : Verify) (t : Target) (e : Entry) (live : List Enrollment) :
    Option Report := do
  let s ← slot e
  guard (s.epoch ≤ e.epoch ∧ e.recorded < LogBounds.M-100000000 ∧ grant t s ∈ live)
  let original ← prior r s e
  let bytes ← opened original s.sid 8
  guard (opened r s.sid 8 = some bytes)
  let env ← ReceiptBytes.envelope SignedRecords.signedSettlement bytes
  guard (SignatureBinding.accept r.hash v SignatureBinding.settlementDomain env.body s.signer e.vk env.signature)
  guard ((ColdJob.authorized r.hash s.origin .null 1 env.value).isSome)
  let a ← unpack original env.value
  guard (binds t s a && present original a && present r a)
  return a

variable {v : Verify}
theorem compatible (ok : binds t s a = true) :
    t.key.repo = s.repo ∧ t.key.checkId = s.name ∧ t.sid = s.sid ∧
    t.root = a.root ∧ t.key.spec = a.spec ∧
    s.origin = a.origin ∧ t.diagnostic.toUTF8.toList <:+: a.diagnostic.toUTF8.toList := by
  simp only [binds,Bool.and_eq_true,decide_eq_true_eq,substring] at ok
  obtain ⟨⟨⟨repo,check,id,root,spec⟩,same⟩,found⟩ := ok
  exact ⟨repo,check,id,root,spec,RecordEquality.equal same,found⟩

theorem authenticated (ok : resolve r v t e live = some a) :
    ∃ s original bytes env, slot e = some s ∧ grant t s ∈ live ∧
    prior r s e = some original ∧ opened original s.sid 8 = some bytes ∧
    opened r s.sid 8 = some bytes ∧ ReceiptBytes.envelope SignedRecords.signedSettlement bytes = some env ∧
    SignatureBinding.accept r.hash v SignatureBinding.settlementDomain env.body s.signer e.vk env.signature = true ∧
    unpack original env.value = some a ∧ binds t s a = true ∧ present original a = true ∧ present r a = true := by
  simp [resolve,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,slot,⟨_,_,grant⟩,_,old,_,stored,current,_,sig,use,_,parsed,binds,yes,still⟩ := ok
  exact ⟨_,_,_,_,slot,grant,old,stored,current,sig,use,parsed,binds,yes,still⟩

theorem required (ok : resolve r v t e live = some a) (hit : a.blob.isSome = true) :
    ∃ d raw salt, a.blob = some d ∧ d ∉ r.removed ∧ opened r d 3 = some raw ∧
      RecordCbor.decode raw = some (.array [.nat 1,.bytes salt,.text a.diagnostic]) ∧
      salt.size = 32 ∧ a.diagnostic.toUTF8.size ≤ 16384 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,still⟩ := authenticated ok
  have equality : text r a.blob = some a.diagnostic :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp still).1).1).1
  obtain ⟨d,seen⟩ := Option.isSome_iff_exists.mp hit
  rw [seen] at equality
  obtain ⟨live,raw,salt,rest⟩ := wholeBlob equality
  exact ⟨_,_,_,seen,live,rest⟩

#print axioms substring
#print axioms saltedText
#print axioms wholeBlob
#print axioms compatible
#print axioms authenticated
#print axioms required

end Wvn.NegativeControl
