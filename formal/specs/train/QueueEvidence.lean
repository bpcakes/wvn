import ReceiptRule
import QueueProgress
/- PS-WIRE-CHK-03. Check a deterministic Failed settlement against its
   complete original JobOriginKey and QueueTarget. The original slot is
   checked before matching the current period. The current merged Tree
   and attempt may change. The historical signed target may not. -/
namespace Wvn.QueueEvidence
open SequenceWire (Digest)
open WireCbor (Data)
open ReceiptRule (Enrollment)
open SignatureBinding (Verify)
open EvidenceClosure (Reader opened)
open ReceiptCut (Entry addSources)

structure Key where
  repo : String
  branch : String
  change : String
  admission : Nat
  expected : Digest
  checkId : String
  spec : Digest
  scope : Digest
  base : Option Digest
  deriving DecidableEq

structure Target where
  key : Key
  merged : Digest
  attempt : Nat
  deriving DecidableEq

def parse : Data → Option Target
  | .array [.text repo,.text branch,.text change,.nat q,expected,merged,.text name,spec,cand,base,.nat a] =>
    return ⟨⟨repo,branch,change,q,← Digest.read expected,name,← Digest.read spec,
      ← Digest.read cand,← SequenceWire.readDigest base⟩,← Digest.read merged,a⟩
  | _ => none

def target (raw : ByteArray) : Option Target := do
  let x ← RecordCbor.decode raw
  guard (SignedRecords.target x)
  parse x

structure Slot where
  sid : Digest
  origin : Data
  rawTarget : Data
  expected : Target
  runner : String
  signer : Digest
  epoch : Nat
  added : List Data

def parseSlot : Data → Option Slot
  | .array [.text r,.nat 14,.array [sid,origin,.nat 1,.null,t,.array packs]] => do
    let .array [.text repo,.nat 0,.text checkId,.nat attempt,.text who,kid,_,.nat epoch] :=
      origin | none
    let q ← parse t
    guard (r = repo ∧ q.key.repo = repo ∧ q.key.checkId = checkId ∧ q.attempt = attempt)
    return ⟨← Digest.read sid,origin,t,q,who,← Digest.read kid,epoch,packs⟩
  | _ => none

def slot (raw : ByteArray) : Option Slot := do
  let entry ← RecordCbor.decode raw
  guard (LogSchemas.inspect entry = some 14)
  parseSlot entry

def deterministic (t : Target) : Data → Bool
  | .array [.nat 1,candidate,_,spec,scope,q,.nat exit,.flag true,.flag true,.nat 0,_,_] =>
    decide (0 < exit ∧ Digest.read candidate = some t.merged ∧
      Digest.read spec = some t.key.spec ∧ Digest.read scope = some t.key.scope ∧ parse q = some t)
  | _ => false

def matchReport (s : Slot) (record : Data) :=
  match record with
  | .array [.nat 1,origin,_,.array [.nat 1,failure]] =>
    EntryLinks.eqBytes s.origin origin && deterministic s.expected failure
  | _ => false

def authenticate (r : Reader) (v : Verify) (s : Slot) (vk : Data) (bs : ByteArray) : Bool :=
  (ReceiptBytes.envelope SignedRecords.signedSettlement bs).any fun e =>
    (ColdJob.authorized r.hash s.origin s.rawTarget 1 e.value).isSome &&
    matchReport s e.value && SignatureBinding.accept r.hash v SignatureBinding.settlementDomain e.body s.signer vk e.signature

structure Witness where
  target : Target
  settlement : Digest
  deriving DecidableEq

def prior (r : Reader) (s : Slot) (e : Entry) : Option Reader := do
  let own ← addSources s.added e.sources.additions
  let ps ← PackLookup.catalog r.hash s.expected.key.repo (e.sources.prior ++ own)
  guard ((ps.map CatalogFrame.Pack.key).Nodup)
  return {r with packs := ps}

def admission (r : Reader) (v : Verify) (grant : Enrollment) (e : Entry) : Option Witness := do
  let s ← slot e.raw
  let t := s.expected
  guard (s.epoch ≤ e.epoch ∧ e.recorded < LogBounds.M-100000000 ∧ grant.repo = t.key.repo ∧
    grant.runner = s.runner ∧ grant.signer = s.signer)
  let original ← prior r s e
  let bs ← opened original s.sid 8
  let scope ← opened original t.key.scope 10
  guard (opened r s.sid 8 = some bs ∧ opened r t.key.scope 10 = some scope)
  guard ((opened original t.key.spec 11).isSome && (opened r t.key.spec 11).isSome &&
    ReceiptCut.coverage original t.merged scope && ReceiptCut.coverage r t.merged scope)
  guard (authenticate r v s e.vk bs)
  return ⟨t,s.sid⟩

def ready (live : Target) (retries : Nat) (veto : Bool) (xs : List Witness) :=
  !veto && decide (retries ≤ 8 ∧ xs.length = retries+1 ∧
    (xs.map Witness.settlement).Nodup ∧ (xs.map (fun x => x.target.attempt)).Nodup ∧
    ∀ x ∈ xs, x.target.key = live.key)

variable {v : Verify}

theorem exactTarget (h : deterministic t f = true) :
    ∃ merged base spec scope q exit log diag,
      f = .array [.nat 1,merged,base,spec,scope,q,.nat exit,.flag true,.flag true,.nat 0,log,diag] ∧
      0 < exit ∧ Digest.read merged = some t.merged ∧ Digest.read spec = some t.key.spec ∧
      Digest.read scope = some t.key.scope ∧ parse q = some t := by
  unfold deterministic at h
  split at h
  · exact ⟨_,_,_,_,_,_,_,_,rfl,of_decide_eq_true h⟩
  · contradiction

theorem origin (h : authenticate r v s vk bytes = true) :
    ∃ e o inputs f, ReceiptBytes.envelope SignedRecords.signedSettlement bytes = some e ∧
      SignatureBinding.accept r.hash v SignatureBinding.settlementDomain e.body s.signer vk e.signature = true ∧
      (ColdJob.authorized r.hash s.origin s.rawTarget 1 e.value).isSome = true ∧
      e.value = .array [.nat 1,o,inputs,.array [.nat 1,f]] ∧ EntryLinks.eqBytes s.origin o = true ∧
      deterministic s.expected f = true := by
  simp only [authenticate,Option.any_eq_true,Bool.and_eq_true] at h
  obtain ⟨e,read,⟨auth,verified⟩,sig⟩ := h
  unfold matchReport at verified
  split at verified
  · rename_i o inputs f eq
    exact ⟨e,_,_,_,read,sig,auth,eq,Bool.and_eq_true_iff.mp verified⟩
  · contradiction

theorem checked (ok : admission r v g e = some w) :
    ∃ s d bs scope, slot e.raw = some s ∧ prior r s e = some d ∧
      w.target = s.expected ∧ w.settlement = s.sid ∧
      opened d s.sid 8 = some bs ∧ opened d s.expected.key.scope 10 = some scope ∧
      authenticate r v s e.vk bs = true ∧ opened r s.sid 8 = some bs ∧
      opened r s.expected.key.scope 10 = some scope ∧
      (opened d s.expected.key.spec 11).isSome = true ∧
      (opened r s.expected.key.spec 11).isSome = true ∧
      ReceiptCut.coverage d s.expected.merged scope = true ∧
      ReceiptCut.coverage r s.expected.merged scope = true := by
  simp [admission,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨s,row,_,d,h,bs,read,scope,manifest,present,⟨old,live,one,two⟩,sig,rfl⟩ := ok
  exact ⟨s,d,bs,scope,row,h,rfl,rfl,read,manifest,sig,present.1,present.2,old,live,one,two⟩

theorem allSame (ok : ready t n veto ws = true) :
    veto = false ∧ 1 ≤ ws.length ∧ ws.length ≤ 9 ∧ ws.length = n+1 ∧
    (ws.map Witness.settlement).Nodup ∧ (ws.map (fun x => x.target.attempt)).Nodup ∧
    ∀ w ∈ ws, w.target.key = t.key := by
  simp only [ready,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨absent,cap,size,all⟩ := ok
  exact ⟨absent,by omega,by omega,size,all⟩

theorem stutter : ready {t with merged := tree,attempt := a} n b ws = ready t n b ws := rfl
theorem livePass : ready t n true ws = false := by simp [ready]

#print axioms exactTarget
#print axioms origin
#print axioms checked
#print axioms allSame
#print axioms stutter
#print axioms livePass

end Wvn.QueueEvidence
