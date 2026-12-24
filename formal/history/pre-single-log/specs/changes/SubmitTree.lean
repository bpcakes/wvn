import TreeReader
import ScopeRoots
import RpcWire
/- sharded WIRE-CHK-04 and sharded MUT-PUB-03. The linear Submit case.
   The cut supplies one authenticated published base and its current
   heads, live session, verified fresh BlobIds and submodule policy.
   CopyInfo and reused sources here are restricted to that base.
   Task/lead/model metadata and multi-head reconciliation are separate. -/
namespace Wvn.SubmitTree
open WireCbor BonsaiWire

structure Request where
  generation : Nat
  repo : String
  change : String
  session : String
  heads : List ByteArray
  base : Option ByteArray
  changes : Data
  rows : List Row
  description : String
  idem : String

def request (raw : ByteArray) : Option Request := do
  let d ← ProtocolCbor.read raw
  guard (RpcWire.submit d)
  let .array [_,.nat g,.text repo,.text change,.text session,.array heads,base,delta,
    .nat 1,.text desc,.text idem] := d | none
  let expected ← CommitWire.digests heads
  guard (increasing id expected)
  let rows ← BonsaiWire.decode true (← encodeAt 16 delta)
  return ⟨g,repo,change,session,expected,← CommitWire.parent base,delta,rows,desc,idem⟩

theorem submitted (ok : request raw = some r) :
    ∃ d, ProtocolCbor.Canonical raw d ∧ RpcWire.submit d = true := by
  unfold request at ok
  cases h : ProtocolCbor.read raw with
  | none => simp [h] at ok
  | some d =>
    refine ⟨d,ProtocolCbor.exact.mp h,?_⟩
    cases t : RpcWire.submit d with
    | true => rfl
    | false => simp [h,t,guard,failure] at ok

structure Cut where
  store : TreeReader.Store
  generation : Nat
  repo : String
  change : String
  heads : List ByteArray
  base : Option ByteArray
  session : String
  owner : String
  fresh : List ByteArray
  modules : Bool

def rootOf (s : TreeReader.Store) (repo : String) (key : ByteArray) : Option ByteArray := do
  let raw ← s.get key
  guard (RevisionWire.binds s.digest repo key raw)
  let .array [_,_,_,_,_,_,.bytes tree,_,_,_,_,_] ← ProtocolCbor.read raw | none
  return tree

def snapshot (s : Cut) : Option (List Row) :=
  match s.base with
  | none => some []
  | some key => do return (← TreeReader.read s.store (← rootOf s.store s.repo key)).rows

theorem issued (ok : rootOf s repo key = some tree) :
    ∃ raw, s.get key = some raw ∧ RevisionWire.binds s.digest repo key raw = true := by
  unfold rootOf at ok
  cases h : s.get key with
  | none => simp [h] at ok
  | some raw =>
    refine ⟨raw,rfl,?_⟩
    cases t : RevisionWire.binds s.digest repo key raw with
    | true => rfl
    | false => simp [h,t,guard,failure] at ok

-- Only a whole File found at an actually readable path is a direct
-- old source in this reduction. Reading another protected path by
-- guessing its BlobId can never supply the source premise.
def source : Data → Option ByteArray
  | .array [.nat 0,.array [.bytes b,_,_,_,_]] => some b
  | _ => none

def rights (s : Cut) (rd wr : ScopeRoots.Grant) (base : List Row) : Live where
  read := ScopeRoots.read rd
  write := ScopeRoots.read wr
  ancestor := fun r => decide (s.base = some r)
  resolves := fun r p => decide (s.base = some r) && base.any (fun x => decide (x.1 = p))
  fresh := fun k => s.fresh.any (fun key => decide (k = key))
  publishedSource := fun b => base.any fun row =>
    ScopeRoots.read rd row.1 && decide (source row.2 = some b)
  modules := s.modules

def binds (r : Request) (s : Cut) (c : TokenWire.Claims) :=
  decide (r.generation = s.generation ∧ r.repo = s.repo ∧ r.change = s.change ∧
    r.heads = s.heads ∧ r.base = s.base ∧ r.session = s.session ∧
    c.repo = s.repo ∧ c.actor = s.owner) &&
  TokenWire.grantsVerb c.verbs .read && TokenWire.grantsVerb c.verbs .submit

theorem sameCut (yes : binds r s c = true) :
    r.generation = s.generation ∧ r.repo = s.repo ∧ r.change = s.change ∧
    r.heads = s.heads ∧ r.base = s.base ∧ r.session = s.session ∧
    c.repo = s.repo ∧ c.actor = s.owner ∧
    TokenWire.grantsVerb c.verbs .read = true ∧ TokenWire.grantsVerb c.verbs .submit = true := by
  simp only [binds,Bool.and_eq_true,decide_eq_true_eq] at yes
  exact ⟨yes.1.1.1,yes.1.1.2.1,yes.1.1.2.2.1,yes.1.1.2.2.2.1,yes.1.1.2.2.2.2.1,
    yes.1.1.2.2.2.2.2.1,yes.1.1.2.2.2.2.2.2.1,yes.1.1.2.2.2.2.2.2.2,yes.1.2,yes.2⟩

theorem witnessed (ok : allow (rights s rd wr base) base changes = true)
    (item : (p,e) ∈ changes) (seen : b ∈ uses e) (old : b ∉ s.fresh) :
    ∃ path v, (path,v) ∈ base ∧ ScopeRoots.read rd path = true ∧ source v = some b := by
  simp only [allow,Bool.and_eq_true,List.all_eq_true] at ok
  have found := (BonsaiWire.rights (ok.1.1.2 _ item)).2.2.2.1 b seen
  simpa [rights,old] using found

theorem basePath (cut : snapshot s = some base) (hit : (p,e) ∈ base) :
    ∃ key tree v, s.base = some key ∧ rootOf s.store s.repo key = some tree ∧
    TreeReader.read s.store tree = some v ∧ TreeReader.Resolves s.store v.node p e := by
  unfold snapshot at cut
  split at cut
  · cases Option.some.inj cut
    contradiction
  · rename_i key h
    simp [Option.bind_eq_some_iff] at cut
    obtain ⟨tree,root,v,read,rfl⟩ := cut
    exact ⟨_,_,_,h,root,read,((TreeReader.exact read).2.2.2 p e).mp hit⟩

theorem noOpaque (cut : snapshot s = some base)
    (ok : allow (rights s rd wr base) base changes = true)
    (item : (p,e) ∈ changes) (seen : b ∈ uses e) (old : b ∉ s.fresh) :
    ∃ key tree v path value, s.base = some key ∧ rootOf s.store s.repo key = some tree ∧
    TreeReader.read s.store tree = some v ∧ TreeReader.Resolves s.store v.node path value ∧
    ScopeRoots.read rd path = true ∧ source value = some b := by
  obtain ⟨path,value,hit,canRead,ref⟩ := witnessed ok item seen old
  obtain ⟨key,tree,v,baseKey,root,read,actual⟩ := basePath cut hit
  exact ⟨key,tree,v,path,value,baseKey,root,read,actual,canRead,ref⟩

def provenance (c : TokenWire.Claims) : Data :=
  let agent := match c.agent with
    | none => Data.null
    | some .codex => .text "codex"
    | some .agy => .text "agy"
    | some .claude => .text "claude"
  let kind := match c.kind with | .Human => 0 | .Fleet => 1
  .array [.text c.actor,.nat kind,.text c.sponsor,agent,.null,.text c.thread,.null,.null]

def body (c : TokenWire.Claims) (r : Request) (root : ByteArray) (now : Nat) : Data :=
  .array [.nat 1,.text r.repo,.text r.change,field (r.base.map Data.bytes),
    .array (r.heads.map Data.bytes),r.changes,.bytes root,.flag true,.nat 1,
    .text r.description,provenance c,.nat now]

structure Output where
  node : BonsaiTree.Node
  header : ByteArray
  revision : ByteArray

def build (s : Cut) (rd wr : ScopeRoots.Grant) (changes : List Row) : Option BonsaiTree.Node := do
  let base ← snapshot s
  guard (allow (rights s rd wr base) base changes)
  BonsaiTree.tree (fun raw => some (s.store.digest raw)) (splice base changes)

theorem rebuilt (ok : build s rd wr changes = some node) :
    ∃ base, snapshot s = some base ∧ allow (rights s rd wr base) base changes = true ∧
    BonsaiTree.Verified (fun raw => some (s.store.digest raw)) true node ∧
    (∀ p e, (p,e) ∈ splice base changes →
      BonsaiTree.Resolves (fun raw => some (s.store.digest raw)) node p e) := by
  simp [build,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨base,hit,grant,tree⟩ := ok
  exact ⟨base,hit,grant,(BonsaiTree.opened tree).1,fun p e present => BonsaiTree.covers tree present⟩

theorem untouched (ok : build s rd wr changes = some node)
    (key : s.base = some rev) (base : rootOf s.store s.repo rev = some tree)
    (read : TreeReader.read s.store tree = some v) (hit : TreeReader.Resolves s.store v.node p e)
    (secret : ScopeRoots.read rd p = false) :
    BonsaiTree.Resolves (fun raw => some (s.store.digest raw)) node p e := by
  obtain ⟨rows,cut,grant,_,out⟩ := rebuilt ok
  have eq : rows = v.rows := by simpa [snapshot,key,base,read] using cut.symm
  subst rows
  exact out _ _ ((hidden grant secret).mpr (((TreeReader.exact read).2.2.2 p e).mpr hit))

def derive (s : Cut) (r : Request) (c : TokenWire.Claims) (now : Nat) : Option Output := do
  guard (binds r s c)
  let rd ← ScopeRoots.policy c
  let wr ← ScopeRoots.grant c.writeAllow c.writeDeny
  let n ← build s rd wr r.rows
  let h ← encodeAt 16 (body c r n.id now)
  let rev := s.store.digest (preimage .revision h)
  guard (h.size ≤ 52428800 ∧ RevisionWire.binds s.store.digest s.repo rev h = true)
  return ⟨n,h,rev⟩

theorem derived (ok : derive s r c now = some out) :
    binds r s c = true ∧
    (∃ rd wr, ScopeRoots.policy c = some rd ∧ ScopeRoots.grant c.writeAllow c.writeDeny = some wr ∧
      build s rd wr r.rows = some out.node) ∧
    encodeAt 16 (body c r out.node.id now) = some out.header ∧
    out.header.size ≤ 52428800 ∧ out.revision = s.store.digest (preimage .revision out.header) ∧
    RevisionWire.binds s.store.digest s.repo out.revision out.header = true := by
  simp [derive,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨b,rd,right,wr,write,n,buildOK,h,encoded,⟨size,valid⟩,rfl⟩ := ok
  exact ⟨b,⟨_,_,right,write,buildOK⟩,encoded,size,rfl,valid⟩

def issue (verify : TokenWire.Verify) (auth : TokenWire.Live) (s : Cut)
    (raw token : ByteArray) (now : Nat) : Option Output := do
  let c ← TokenWire.accept verify auth now token
  let r ← request raw
  derive s r c now

theorem issuedNow (ok : issue verify auth s raw token now = some out) :
    ∃ c r, request raw = some r ∧ TokenWire.accept verify auth now token = some c ∧
    auth.active c.token = true ∧ now < c.expires ∧ derive s r c now = some out := by
  simp [issue,Option.bind_eq_some_iff] at ok
  obtain ⟨c,live,r,req,accepted⟩ := ok
  have facts := TokenWire.grants live
  exact ⟨_,_,req,live,facts.2.2.2.2.1,facts.2.2.2.2.2.2,accepted⟩

#print axioms submitted
#print axioms issued
#print axioms sameCut
#print axioms witnessed
#print axioms basePath
#print axioms noOpaque
#print axioms rebuilt
#print axioms untouched
#print axioms derived
#print axioms issuedNow
end Wvn.SubmitTree
