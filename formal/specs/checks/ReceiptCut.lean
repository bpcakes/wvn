import EvidenceClosure

/- PS-MUT-CHK-01. Use the actual signed claims and the supplied
   historical inputs. The Runner list must be resolved at this cut.
   Parent job replacement and scope qualification have separate checks.
   The signed row must be present in both the prior catalog plus *its*
   additions and the active catalog at reuse. -/
namespace Wvn.ReceiptCut
open ReceiptBytes (Slot Claim Artifact)
open EvidenceClosure (Reader opened artifacts)
open SignatureBinding (Verify)
open WireCbor (Data)
open SequenceWire (Digest)
open RecordCbor (decode)
open CatalogFrame (Source)

structure Sources where
  prior : List Source
  additions : List ByteArray

def addSources : List Data → List ByteArray → Option (List Source)
  | [],[] => some []
  | item::ms,raw::rs => do return ⟨item,raw⟩ :: (← addSources ms rs)
  | _,_ => none

def atRecord (r : Reader) (s : Slot) (src : Sources) : Option Reader := do
  let own ← addSources s.added src.additions
  let ps ← PackLookup.catalog r.hash s.repo (src.prior ++ own)
  guard ((ps.map CatalogFrame.Pack.key).Nodup)
  return {r with packs := ps}

def fetchedPage (r : Reader) (id : Data) : Option Data := do
  let d ← Digest.read id
  let raw ← opened r d 14
  decode raw

def coverage (r : Reader) (root : Digest) (sm : ByteArray) :=
  (decode sm).any fun value => match value with
  | .array [_,.flag true,.array [tree],_,_] => decide (Digest.read tree = some root)
  | .array [_,.flag false,.array ids,_,_] => (ids.mapM (fetchedPage r)).any fun pages =>
      ScopeListing.bundle (.array [value,.array pages])
  | _ => false

-- The runner replaces these directory names before serializing the
-- nonempty map. The actual host-to-placeholder substitution is external.
def staging := ["WVN_CANDIDATE_DIR","WVN_BASE_DIR","WVN_DRIVER_DIR","GIT_DIR",
  "GIT_WORK_TREE","TMPDIR","SCCACHE_BASEDIRS","WVN_BUILDCACHE_URL"]

def normalized : Data × Data → Bool
  | (.text k,.text v) => !staging.contains k || v.startsWith "$WVN_RUN_DIR/"
  | _ => false

def envMap (r : Reader) (d : Digest) := (opened r d 3).any fun bs =>
  decide (bs.size ≤ 262144) && (decode bs).any fun v =>
    SignedRecords.saltedEnvMap v && (match v with
    | .array [_,_,.map rows] => !rows.isEmpty && rows.all normalized
    | _ => false)

def environment (r : Reader) (raw : ByteArray) :=
  (decode raw).any fun env => SignedRecords.environment env && (match env with
    | .array [_,_,ref,_,_,_] => (SequenceWire.readDigest ref).any fun id => id.all (envMap r)
    | _ => false)

theorem authorizedMap (ok : envMap r d = true) :
    ∃ bs ver salt rows, opened r d 3 = some bs ∧ bs.size ≤ 262144 ∧
      decode bs = some (.array [ver,salt,.map rows]) ∧
      SignedRecords.saltedEnvMap (.array [ver,salt,.map rows]) = true ∧
      rows ≠ [] ∧ ∀ x ∈ rows, normalized x = true := by
  simp only [envMap,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨bs,found,size,v,read,valid,shape⟩ := ok
  split at shape
  · simp [List.all_eq_true] at shape
    exact ⟨_,_,_,_,found,size,read,valid,shape.1,fun x => shape.2 x.1 x.2⟩
  · contradiction

theorem expansion (ok : environment r bs = true)
    (shape : decode bs = some (.array [a,b,ref,c,d,e]))
    (hit : SequenceWire.readDigest ref = some (some k)) : envMap r k = true := by
  simp [environment,shape,hit] at ok
  exact ok.2

def indexed (r : Reader) (c : Claim) :=
  (opened r c.scope 10).any (coverage r c.root) &&
    (opened r c.spec 11).isSome && (opened r c.env 12).any (environment r)

def present (r : Reader) (s : Slot) (c : Claim) (a b : ByteArray) : Bool :=
  decide (opened r s.settlement 8 = some a ∧ opened r s.receipt 9 = some b) &&
    indexed r c && (artifacts r c).isSome &&
    decide (c.root ∉ r.removed) && c.base.all (fun d => decide (d ∉ r.removed))

structure Entry where
  raw : ByteArray
  vk : Data
  sources : Sources
  epoch : Nat
  recorded : Nat

def checked (r : Reader) (verify : Verify) (e : Entry) : Option (Slot × Claim) := do
  let s ← ReceiptBytes.slot e.raw
  let original ← atRecord r s e.sources
  let a ← opened original s.settlement 8
  let b ← opened original s.receipt 9
  let c ← ReceiptBytes.read r.hash verify s e.vk a b
  guard (s.epoch ≤ e.epoch ∧ e.recorded < LogBounds.M-100000000 ∧
    c.started ≤ c.settled ∧ c.settled ≤ e.recorded + 60000)
  guard (present original s c a b && present r s c a b)
  return (s,c)

variable {verify : Verify}

theorem additionsOnly (ok : addSources ms raws = some xs) :
    xs.map Source.metadata = ms ∧ xs.map Source.raw = raws := by
  induction ms generalizing raws xs with
  | nil =>
    cases raws <;> simp [addSources] at ok
    subst xs
    exact ⟨rfl,rfl⟩
  | cons m ms ih =>
    cases raws with
    | nil => simp [addSources] at ok
    | cons h t =>
      simp [addSources,Option.bind_eq_some_iff] at ok
      obtain ⟨inputs,added,rfl⟩ := ok
      simp [ih added]

theorem isolated (ok : atRecord r s src = some prior) :
    ∃ own, own.map Source.metadata = s.added ∧ own.map Source.raw = src.additions ∧
      PackLookup.catalog r.hash s.repo (src.prior ++ own) = some prior.packs ∧
      (prior.packs.map CatalogFrame.Pack.key).Nodup := by
  simp [atRecord,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨own,added,ps,loaded,nd,rfl⟩ := ok
  exact ⟨own,(additionsOnly added).1,(additionsOnly added).2,loaded,nd⟩

theorem threeRoles (live : present r s c a b = true) :
    opened r s.settlement 8 = some a ∧ opened r s.receipt 9 = some b ∧
    (∃ sm, opened r c.scope 10 = some sm ∧ coverage r c.root sm = true) ∧
    (∃ spec, opened r c.spec 11 = some spec) ∧ (∃ env, opened r c.env 12 = some env) ∧
    ∃ items, artifacts r c = some items := by
  simp only [present,indexed,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,
    Option.isSome_iff_exists] at live
  obtain ⟨⟨⟨⟨⟨aa,bb⟩,⟨⟨scope,spec⟩,env⟩⟩,deps⟩,_⟩,_⟩ := live
  obtain ⟨bs,seen,_⟩ := env
  exact ⟨aa,bb,scope,spec,⟨bs,seen⟩,deps⟩

theorem allPages (ok : coverage r root sm = true)
    (narrow : decode sm = some (.array [v,.flag false,.array ids,n,d]))
    (m : k ∈ ids) : ∃ id' bytes, Digest.read k = some id' ∧ opened r id' 14 = some bytes := by
  simp [coverage,narrow,Option.any_eq_true] at ok
  obtain ⟨pages,read,_⟩ := ok
  obtain ⟨x,_,h⟩ := EvidenceClosure.allInputs read m
  simp [fetchedPage,Option.bind_eq_some_iff] at h
  obtain ⟨id',a,bs,b,_⟩ := h
  exact ⟨id',bs,a,b⟩

theorem verified (hit : checked r verify e = some (s,c)) :
    ReceiptBytes.slot e.raw = some s ∧ s.epoch ≤ e.epoch ∧
    e.recorded < LogBounds.M-100000000 ∧ c.started ≤ c.settled ∧ c.settled ≤ e.recorded+60000 ∧
    ∃ prior a b, atRecord r s e.sources = some prior ∧
      ReceiptBytes.read r.hash verify s e.vk a b = some c ∧
      present prior s c a b = true ∧ present r s c a b = true := by
  simp [checked,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨row,slot,prior,cut,a,_,b,_,c',read,⟨epoch,bound,times⟩,⟨old,live⟩,rfl,rfl⟩ := hit
  exact ⟨slot,epoch,bound,times.1,times.2,prior,a,b,cut,read,old,live⟩

theorem unavailable (slot : ReceiptBytes.slot e.raw = some s)
    (miss : ∀ original, atRecord r s e.sources = some original →
      PackLookup.member original.hash original.codec original.packs s.settlement 8 = none) :
    checked r verify e = none := by
  cases h : checked r verify e with
  | none => rfl
  | some pair =>
    obtain ⟨t,c⟩ := pair
    obtain ⟨f,_,_,_,_,prior,_,_,ok,_,ready,_⟩ := verified h
    cases Option.some.inj (f.symm.trans slot)
    have m := (EvidenceClosure.supported (threeRoles ready).1).1
    rw [miss _ ok] at m
    contradiction

#print axioms authorizedMap
#print axioms expansion
#print axioms additionsOnly
#print axioms isolated
#print axioms threeRoles
#print axioms allPages
#print axioms verified
#print axioms unavailable

end Wvn.ReceiptCut
