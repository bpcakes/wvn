import NegativeControl
/- PS-MUT-CHK-01. The resolver is given the three authenticated
   RecordSettlement slots with their own original visibility and the
   current retained catalog. Never take qualification from the candidate
   Receipt itself. The parity receipt is deliberately non-strict. -/
namespace Wvn.QualificationEvidence
open WireCbor (Data)
open SequenceWire (Digest)
open ReceiptRule (Enrollment Identity enrolled)
open ReceiptBytes (Claim Slot)
open EvidenceClosure (Reader opened)
open SignatureBinding (Verify)
open ReceiptCut (Entry)

structure Row where
  key : Identity
  rev : Digest
  root : Digest
  strictId : Digest
  parityId : Digest
  negative : Digest
  fixture : Digest
  diagnostic : String
  pinned : List Data

def parse : Data → Option Row
  | .array [.text repo,.nat 15,.array [.text name,spec,.text platform,.nat level,rev,root,
      strictId,parityId,negative,fixture,.text diag,.array pinned,_,_,_,_,_]] =>
    return ⟨⟨repo,name,← Digest.read spec,platform,level⟩,← Digest.read rev,← Digest.read root,
      ← Digest.read strictId,← Digest.read parityId,← Digest.read negative,← Digest.read fixture,diag,pinned⟩
  | _ => none

def row (raw : ByteArray) : Option Row := do
  let value ← RecordCbor.decode raw
  guard (LogSchemas.inspect value = some 15)
  parse value

-- The admission cut is distinct from a later decision cut. Later
-- consolidation is allowed to replace a successfully pinned Pack.
def pins (r : Reader) (t : Row) : Option (List CatalogFrame.Pack) := do
  let ps ← t.pinned.mapM fun m =>
    r.packs.find? fun p => p.repo == t.key.repo && PackLookup.matchesMeta p m
  guard (1 ≤ ps.length ∧ ps.length ≤ 256 ∧ (ps.map CatalogFrame.Pack.key).Nodup)
  return ps

theorem atAdmission (ok : pins r t = some ps) :
    1 ≤ ps.length ∧ ps.length ≤ 256 ∧ (ps.map CatalogFrame.Pack.key).Nodup ∧
    ∀ m ∈ t.pinned, ∃ p ∈ r.packs, p.repo = t.key.repo ∧ PackLookup.metadata p = m := by
  simp [pins,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨src,lo,hi,nd⟩ := ok
  refine ⟨lo,hi,nd,?_⟩
  intro m hit
  obtain ⟨p,_,found⟩ := EvidenceClosure.allInputs src hit
  have someMeta := List.find?_some found
  have yes := Bool.and_eq_true_iff.mp someMeta
  exact ⟨p,List.mem_of_find?_eq_some found,eq_of_beq yes.1,RecordEquality.equal yes.2⟩

def matchesRevision (r : Reader) (t : Row) :=
  (opened r t.rev 6).any fun bs => (RecordCbor.decode bs).any fun
    | .array [_,.text repo,_,_,_,_,tree,_,_,_,_,_,_] =>
      decide (repo = t.key.repo ∧ Digest.read tree = some t.root)
    | _ => false

def strictSpec (r : Reader) (t : Row) :=
  (opened r t.key.spec 11).any fun bs => (RecordCbor.decode bs).any fun
    | .array [_,.text n,_,.flag true,_,_,_,_,_,_,_] => decide (n = t.key.checkId)
    | _ => false

structure Context where
  now : Nat
  live : List Enrollment
  trees : List Digest
  epoch : Nat
  narrowGen : Nat
  parityGen : Nat

def fromCheck (s : Slot) : Bool :=
  match s.origin with
  | .array [_,.nat 0,_,_,_,_,_,_] => true
  | _ => false

def agrees (t : Row) (s : Context) (strict : Bool) (slot : Slot) (c : Claim) :=
  let gen := if strict then s.narrowGen else s.parityGen
  fromCheck slot && decide (enrolled slot c ∈ s.live ∧
    slot.receipt = (if strict then t.strictId else t.parityId) ∧ c.strict = strict ∧
    c.repo = t.key.repo ∧ c.spec = t.key.spec ∧ c.checkId = t.key.checkId ∧
    c.upstream = none ∧ c.platform = t.key.platform ∧ c.assurance = t.key.assurance ∧
    c.root = t.root ∧ c.settled ≤ s.now ∧
    LogBounds.counterSum s.epoch gen = some c.generation)

def passing (r : Reader) (v : Verify) (t : Row) (s : Context) (strict : Bool) (e : Entry) :=
  decide (e.recorded ≤ s.now) && (ReceiptCut.checked r v e).any fun (x,c) =>
    agrees t s strict x c &&
    (ScopeMaterial.valid r ⟨c.root,c.spec,c.scope,!strict,s.trees⟩).isSome

def target (t : Row) : NegativeControl.Target :=
  ⟨t.key,t.negative,t.fixture,t.diagnostic⟩

def negative (r : Reader) (v : Verify) (t : Row) (s : Context) (e : Entry) :=
  decide (e.recorded ≤ s.now) &&
    (NegativeControl.resolve r v (target t) e s.live).any fun a =>
      a.blob.isSome && a.strict && (ScopeMaterial.valid r ⟨a.root,a.spec,a.scope,false,s.trees⟩).isSome

def qualified (r : Reader) (v : Verify) (t : Row) (s : Context) (a b c : Entry) :=
  decide (s.now < LogBounds.M ∧ t.strictId ≠ t.parityId ∧ t.diagnostic ≠ "" ∧ t.fixture ≠ t.root) &&
    matchesRevision r t && strictSpec r t &&
    passing r v t s true a && passing r v t s false b && negative r v t s c

variable {v : Verify}
theorem components (ok : qualified r v t s a b c = true) :
    t.strictId ≠ t.parityId ∧ matchesRevision r t = true ∧ strictSpec r t = true ∧
    passing r v t s true a = true ∧ passing r v t s false b = true ∧ negative r v t s c = true := by
  simp only [qualified,Bool.and_eq_true,decide_eq_true_eq] at ok
  grind

theorem liveReceipt (ok : passing r v t s mode e = true) :
    ∃ x c, ReceiptCut.checked r v e = some (x,c) ∧ enrolled x c ∈ s.live ∧
      c.strict = mode ∧ c.root = t.root ∧ c.spec = t.key.spec ∧
      c.generation = s.epoch + (if mode then s.narrowGen else s.parityGen) ∧
      ∃ ys, ScopeMaterial.valid r ⟨c.root,c.spec,c.scope,!mode,s.trees⟩ = some ys := by
  simp only [passing,agrees,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq,
    Option.isSome_iff_exists,LogBounds.taintExact] at ok
  obtain ⟨_,⟨x,c⟩,hit,⟨_,live,_,mode,_,spec,_,_,_,_,root,_,_,gen⟩,ys⟩ := ok
  exact ⟨x,c,hit,live,mode,root,spec,gen,ys⟩

theorem controlled (ok : qualified r v t s a b c = true) :
    ∃ x, ∃ f : NegativeControl.Report, NegativeControl.slot c = some x ∧ NegativeControl.grant (target t) x ∈ s.live ∧
      t.fixture = f.root ∧ t.diagnostic.toUTF8.toList <:+: f.diagnostic.toUTF8.toList ∧
      NegativeControl.resolve r v (target t) c s.live = some f := by
  have neg := (components ok).2.2.2.2.2
  simp only [negative,Bool.and_eq_true,Option.any_eq_true] at neg
  obtain ⟨_,f,hit,_⟩ := neg
  obtain ⟨s,_,_,_,slot,live,_,_,_,_,_,_,binds,_⟩ := NegativeControl.authenticated hit
  obtain ⟨_,_,_,fixture,_,_,contains⟩ := NegativeControl.compatible binds
  exact ⟨s,f,slot,live,fixture,contains,hit⟩

theorem diagnosticBytes (ok : qualified r v t s a b c = true) :
    ∃ f : NegativeControl.Report, ∃ d raw salt, NegativeControl.resolve r v (target t) c s.live = some f ∧
      f.blob = some d ∧ d ∉ r.removed ∧ opened r d 3 = some raw ∧
      RecordCbor.decode raw = some (.array [.nat 1,.bytes salt,.text f.diagnostic]) ∧
      salt.size = 32 ∧ f.diagnostic.toUTF8.size ≤ 16384 := by
  have neg := (components ok).2.2.2.2.2
  simp only [negative,Bool.and_eq_true,Option.any_eq_true] at neg
  obtain ⟨_,f,hit,⟨supplied,_⟩,_⟩ := neg
  obtain ⟨d,raw,salt,rest⟩ := NegativeControl.required hit supplied
  exact ⟨f,d,raw,salt,hit,rest⟩

theorem revoked (ok : qualified r v t s a b c = true) (x : Slot) (y : Claim)
    (hit : ReceiptCut.checked r v a = some (x,y)) : enrolled x y ∈ s.live := by
  obtain ⟨_,_,eq,live,_⟩ := liveReceipt (components ok).2.2.2.1
  cases Option.some.inj (hit.symm.trans eq)
  exact live

def admit (r : Reader) (v : Verify) (t : Row) (s : Context) (a b c : Entry) :=
  (pins r t).isSome && qualified r v t s a b c

theorem preFrame (ok : admit r v t s a b c = true) :
    (∃ ps, pins r t = some ps) ∧ qualified r v t s a b c = true :=
  ⟨Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp ok).1,
   (Bool.and_eq_true_iff.mp ok).2⟩

theorem distinctFixture (ok : qualified r v t s a b c = true) :
    t.fixture ≠ t.root ∧ ∃ f, NegativeControl.resolve r v (target t) c s.live = some f ∧
      f.strict = true ∧ f.root = t.fixture := by
  have neg := (components ok).2.2.2.2.2
  simp only [negative,Bool.and_eq_true,Option.any_eq_true] at neg
  have different : t.fixture ≠ t.root := by
    simp only [qualified,Bool.and_eq_true,decide_eq_true_eq] at ok
    grind
  obtain ⟨_,f,hit,⟨_,strict⟩,_⟩ := neg
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,binds,_⟩ := NegativeControl.authenticated hit
  exact ⟨different,f,hit,strict,(NegativeControl.compatible binds).2.2.2.1.symm⟩

#print axioms atAdmission
#print axioms components
#print axioms liveReceipt
#print axioms controlled
#print axioms diagnosticBytes
#print axioms revoked
#print axioms preFrame
#print axioms distinctFixture

end Wvn.QualificationEvidence
