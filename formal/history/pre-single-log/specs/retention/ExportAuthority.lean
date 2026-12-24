import ExportRoot
import RootProjection
import RpcWire
/- sharded WIRE-HOLD-01 and sharded MUT-S07-01. The server-wide role is read
   at final group commit. Authorization for the operation itself remains
   a separate premise, so a scoped token alone never implies export. -/
namespace Wvn.ExportAuthority
open WireAtoms WireCbor ExportCommit

structure Allocation where
  id : String
  sponsor : String
  issued : Nat

def path (k : String) := "authority/exports/" ++ k ++ ".alloc.cbor"

theorem pathInj (h : path a = path b) : a = b := by
  apply String.ext
  have lists := congrArg String.toList h
  simpa [path] using lists

def parse (key : String) (raw : ByteArray) : Option Allocation := do
  let d ← ProtocolCbor.read raw
  guard (RpcWire.allocation d)
  let .array [.nat 1,.text name,.text who,.nat atMs] := d | none
  guard (key = path name)
  return ⟨name,who,atMs⟩

theorem bound (ok : parse key raw = some a) :
    key = path a.id ∧ WireFields.ulid a.id = true ∧
    ProtocolCbor.Canonical raw (.array [.nat 1,.text a.id,.text a.sponsor,.nat a.issued]) := by
  simp [parse,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨d,prior,valid,rest⟩ := ok
  split at rest
  · simp [RpcWire.allocation,WireFields.fixed] at valid
    simp [Option.bind_eq_some_iff] at rest
    obtain ⟨rfl,rfl⟩ := rest
    exact ⟨rfl,valid.1.1,ProtocolCbor.exact.mp prior⟩
  · contradiction

def authorize (verify : TokenWire.Verify) (s : RootProjection.State)
    (denied : List Revocation.Subject) (now : Nat) (token : ByteArray) (a : Allocation) :=
  (RootProjection.accept verify s denied now token).any fun c =>
    decide (c.sponsor = a.sponsor ∧ a.issued ≤ now) && RootProjection.global s (name a.sponsor)

theorem finalCut (ok : authorize verify s denied now tok a = true) :
    (none,name a.sponsor,0) ∈ s.roles ∧
    Revocation.Subject.sponsor (name a.sponsor) ∉ denied ∧
    a.issued ≤ now ∧ ∃ c, RootProjection.accept verify s denied now tok = some c ∧
      c.sponsor = a.sponsor ∧ Revocation.Subject.token (octets c.token) ∉ denied ∧
      Revocation.Subject.issuer (octets c.issuer) ∉ denied := by
  simp [authorize,RootProjection.global,Option.any_eq_true] at ok
  obtain ⟨c,hit,⟨same,time⟩,_,role⟩ := ok
  obtain ⟨_,_,issuer,token,root,_⟩ := RootProjection.grounded hit
  rw [same] at root
  exact ⟨role,root,time,c,hit,same,token,issuer⟩

def checked (v : View) (verify : TokenWire.Verify) (s : RootProjection.State)
    (denied : List Revocation.Subject) (token : ByteArray) (a : Allocation) :=
  {v with permitted := v.permitted && authorize verify s denied v.pins.now token a}

theorem published (ok : release i (checked v verify s denied tok a) = some u) :
    Committed v ∧ v.permitted = true ∧ v.bytes ≤ 16777216 ∧
    authorize verify s denied v.pins.now tok a = true ∧
    ReaderPins.renew v.pins i v.expiry = some u := by
  obtain ⟨_,now,comm,renewed⟩ := ExportCommit.exact.mp ok
  have two := Bool.and_eq_true_iff.mp now.2.2.1
  exact ⟨comm,two.1,now.2.2.2.2.2.2,two.2,renewed⟩

structure Batch where
  view : View
  state : RootProjection.State
  denied : List Revocation.Subject

def commit (verify : TokenWire.Verify) (tok : ByteArray) (a : Allocation)
    (b : Batch) := checked b.view verify b.state b.denied tok a

inductive CopyTrace (i : Nat) (verify : TokenWire.Verify) (tok : ByteArray) (a : Allocation)
    (start : ReaderPins.Table) :
    ReaderPins.Table → ExportBytes.Bytes → List ExportBytes.Bytes → Batch → List Batch → Prop where
  | one {b : Batch} (pre : ReaderPins.Trace start b.view.pins)
      (cert : ExportBytes.released i (commit verify tok a b) data = some (u,out)) :
      CopyTrace i verify tok a start u data [out] b [b]
  | more {b : Batch} (prev : CopyTrace i verify tok a start t data parts last seen)
      (pre : ReaderPins.Trace t b.view.pins)
      (cert : ExportBytes.released i (commit verify tok a b) fragment = some (u,out)) :
      CopyTrace i verify tok a start u (data ++ fragment) (parts ++ [out]) b (b::seen)

theorem intervals (h : CopyTrace i verify tok a start u data parts last seen) :
    ExportBytes.Intervals i start u data parts (commit verify tok a last) ∧
    ∀ b ∈ seen, Committed b.view ∧ b.view.permitted = true ∧
      authorize verify b.state b.denied b.view.pins.now tok a = true := by
  induction h with
  | one pre cert =>
    obtain ⟨ok,yes,_,auth,_⟩ := published (ExportBytes.each cert).1
    exact ⟨.only pre cert,by simpa using And.intro ok (And.intro yes auth)⟩
  | more _ pre cert ih =>
    obtain ⟨ok,yes,_,auth,_⟩ := published (ExportBytes.each cert).1
    refine ⟨.more ih.1 pre cert,fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | earlier
    · exact ⟨ok,yes,auth⟩
    · exact ih.2 b earlier

theorem protectedCopy (h : CopyTrace i verify tok a start u data parts last seen) :
    parts.flatten = data ∧ (∀ x ∈ parts, x.length ≤ 16777216) ∧
    ∀ b ∈ seen, (none,name a.sponsor,0) ∈ b.state.roles ∧
      Revocation.Subject.sponsor (name a.sponsor) ∉ b.denied := by
  obtain ⟨trace,all⟩ := intervals h
  obtain ⟨_,_,eq,sz⟩ := ExportBytes.joined trace
  refine ⟨eq,sz,fun b member => ?_⟩
  have auth := finalCut (all b member).2.2
  exact ⟨auth.1,auth.2.1⟩

abbrev Ledger := String → Option ByteArray

def allocate (objects : Ledger) (key : String) (raw : ByteArray) : Option Ledger := do
  let _ ← parse key raw
  guard (objects key = none)
  return fun k => if k = key then some raw else objects k

theorem reserved (ok : allocate before key raw = some after) :
    before key = none ∧ after key = some raw ∧
    (∀ k b, before k = some b → after k = some b) := by
  simp [allocate,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,empty,rfl⟩ := ok
  refine ⟨empty,by simp,fun k b prior => ?_⟩
  have ne : k ≠ key := fun eq => by subst k; simp [empty] at prior
  simp [ne,prior]

inductive Later : Ledger → Ledger → Prop where
  | start : Later s s
  | store (prefixLog : Later s t) (commit : allocate t k raw = some u) : Later s u

theorem permanent (ok : allocate s k b = some t) (h : Later t u) : u k = some b := by
  induction h with
  | start => exact (reserved ok).2.1
  | store _ commit ih => exact (reserved commit).2.2 _ _ ih

theorem crashedBeforeStage (ok : allocate s k b = some t) (h : Later t u) :
    allocate u k next = none := by
  simp [allocate,guard,permanent ok h]

-- Project the durable allocation to ExportRoot.issued. Directory
-- cleanup and restoration of older local images leave this bit intact.
def issued (s : Ledger) (id : String) := (s (path id)).isSome

theorem project (ok : allocate s k raw = some t) (read : parse k raw = some a) :
    issued s a.id = false ∧ ∀ id, issued t id = if id = a.id then true else issued s id := by
  obtain ⟨rfl,_,_⟩ := bound read
  simp [allocate,read,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨empty,rfl⟩ := ok
  refine ⟨by simp [issued,empty],fun id => ?_⟩
  by_cases same : id = a.id
  · simp [issued,same]
  · have ne : path id ≠ path a.id := fun eq => same (pathInj eq)
    simp [issued,same,ne]

#print axioms pathInj
#print axioms bound
#print axioms finalCut
#print axioms published
#print axioms intervals
#print axioms protectedCopy
#print axioms reserved
#print axioms permanent
#print axioms crashedBeforeStage
#print axioms project
end Wvn.ExportAuthority
