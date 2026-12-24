import ControlPrefix
import ReceiptBytes
import MemberInput

/- PS-WIRE-LOG-04 and PS-MUT-CHK-01. Bind each settlement opening
   to the Runner grant and key in the authenticated pre-frame Book.
   Check the dispatch prefix, both signed records on a pass, and the
   actual lease on every outcome. The physical Pack lookup and artifact
   closure are separate guards on the supplied 8/9/11 members. -/
namespace Wvn.PrefixJobs
open List (Sublist)
open WireCbor (Data)
open SequenceWire (Digest)
open AuthorityPrefix (Book)
open SignatureBinding (Verify)
open EntryMerkle (Hash)
open ReceiptBytes (Envelope)

abbrev Fetch := Digest → Nat → Option ByteArray
abbrev Attempt := String × Nat × String × Nat

structure Origin where
  repo : String
  kind : Nat
  name : String
  attempt : Nat
  runner : String
  kid : Digest
  epoch : Nat

def Origin.key (o : Origin) : Attempt := (o.repo,o.kind,o.name,o.attempt)

def parse : Data → Option Origin
  | .array [.text repo,.nat k,.text name,.nat n,.text runner,kid,_,.nat epoch] =>
    return ⟨repo,k,name,n,runner,← Digest.read kid,epoch⟩
  | _ => none

def resolve (s : Book) (o : Origin) : Option Data := do
  guard (s.runners.lookup (o.repo,o.runner) = some true)
  s.key ⟨2,o.runner⟩ o.kid

def read (h : Hash) (fetch : Fetch) (k : Digest) (n : Nat) : Option ByteArray := do
  let raw ← fetch k n
  guard (MemberInput.identify h k.alg n raw = some k)
  return raw

def body (h : Hash) (fetch : Fetch) (k : Digest) : Option Envelope := do
  ReceiptBytes.envelope SignedRecords.signedSettlement (← read h fetch k 8)

def openBody (h : Hash) (fetch : Fetch) (k : Digest) :=
  (body h fetch k).map Envelope.body

structure Cut where
  pre : Book
  hash : Hash
  verify : Verify
  fetch : Fetch
  ordinal : Nat
  epoch : Nat
  now : Nat

structure State where
  prior : List ColdJob.Prior := []
  sent : List Attempt := []
  closed : List Attempt := []

def sign (x : Cut) (o : Origin) (sid : Digest) : Option Envelope := do
  let vk ← resolve x.pre o
  let a ← body x.hash x.fetch sid
  guard (SignatureBinding.accept x.hash x.verify SignatureBinding.settlementDomain
    a.body o.kid vk a.signature)
  return a

def passed (x : Cut) (o : Origin) (e : Data) (k : Digest) : Option ReceiptBytes.Claim := do
  let vk ← resolve x.pre o
  let slot ← ReceiptBytes.parseSlot e
  let signed ← read x.hash x.fetch k 8
  let receipt ← read x.hash x.fetch slot.receipt 9
  let c ← ReceiptBytes.read x.hash x.verify slot vk signed receipt
  guard (c.started ≤ c.settled ∧ c.settled ≤ x.now + 60000)
  return c

def settled (x : Cut) (s : State) (e : Data) (sid : Digest) (o : Origin)
    (terminal : Nat) : Option ColdJob.Request := do
  guard (o.key ∉ s.closed)
  let a ← sign x o sid
  let row ← JournalCbor.encodeAt 32 e
  let req ← ColdJob.atRecord x.hash e a.value
  let spec ← read x.hash x.fetch (← Digest.read req.spec) 11
  let r ← ColdJob.check x.hash row a.body spec x.ordinal x.epoch s.prior
  guard (ColdJob.earlier r x.ordinal s.prior = decide (o.key ∈ s.sent))
  guard (terminal = 0 → (passed x o e sid).isSome = true)
  return r

def dispatch (x : Cut) (s : State) (origin inputs : Data) (o : Origin) : Option State := do
  guard (o.epoch = x.epoch ∧ o.key ∉ s.sent ∧ o.key ∉ s.closed)
  let _ ← resolve x.pre o
  let r ← ColdJob.parse origin inputs
  guard (ColdJob.queued r r.target && RunnerLease.binds x.hash "wvn-job-req-v1" r.request r.preimage)
  let cfg ← RecordCbor.decode (← read x.hash x.fetch (← Digest.read r.spec) 11)
  guard (ColdJob.stateful r cfg = some true)
  return {prior := [(x.ordinal,x.epoch,ColdJob.dispatch r)],sent := [o.key]}

def delta (x : Cut) (s : State) : Data → Option State
  | .array [_,.nat 13,.array [origin,inputs]] =>
    do dispatch x s origin inputs (← parse origin)
  | e@(.array [_,.nat 14,.array [sid,origin,.nat k,_,_,_]]) => do
    let o ← parse origin
    let _ ← settled x s e (← Digest.read sid) o k
    return {closed := [o.key]}
  | .array [_,.nat k,_] => if k = 13 ∨ k = 14 then none else some {}
  | _ => none

def add (a b : State) : State :=
  ⟨a.prior ++ b.prior,a.sent ++ b.sent,a.closed ++ b.closed⟩

def step (x : Cut) (s : State) (es : List Data) : Option State := do
  let changes ← es.mapM (delta x s)
  let post := add (changes.foldr add {}) s
  guard (post.sent.Nodup ∧ post.closed.Nodup)
  return post

theorem granted (ok : resolve s o = some vk) :
    s.runners.lookup (o.repo,o.runner) = some true ∧
    ∃ k ∈ s.keys, k.who = ⟨2,o.runner⟩ ∧ k.kid = o.kid ∧
      k.vk = vk ∧ k.who ∉ s.denied ∧ k.kid ∉ s.retired := by
  simp [resolve,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨k,old,owner,kid,pk,v,a⟩ := AuthorityPrefix.selected ok.2
  exact ⟨ok.1,k,old,owner,kid,pk,owner.symm ▸ v,kid.symm ▸ a⟩

theorem inspected (ok : sign x o sid = some a) :
    ∃ vk raw, resolve x.pre o = some vk ∧ x.fetch sid 8 = some raw ∧
      MemberInput.identify x.hash sid.alg 8 raw = some sid ∧
      JournalCbor.encodeAt 32 (.array [.bytes a.body,a.signature]) = some raw ∧
      JournalCbor.encodeAt 32 a.value = some a.body ∧
      openBody x.hash x.fetch sid = some a.body ∧
      SignatureBinding.accept x.hash x.verify SignatureBinding.settlementDomain
        a.body o.kid vk a.signature = true := by
  simp [sign,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨vk,active,seen,signed⟩ := ok
  have opened : openBody x.hash x.fetch sid = some a.body := by simp [openBody,seen]
  simp [body,read,guard,Option.bind_eq_some_iff] at seen
  obtain ⟨raw,⟨hit,tag⟩,parsed⟩ := seen
  have encoding := ReceiptBytes.canonical parsed
  exact ⟨_,_,active,hit,tag,encoding.1,encoding.2.2,opened,signed⟩

theorem earlier (ok : settled x s e sid o k = some r) :
    o.key ∉ s.closed ∧ r.epoch ≤ x.epoch ∧
    (o.key ∈ s.sent → ∃ i < x.ordinal, (i,r.epoch,ColdJob.dispatch r) ∈ s.prior) ∧
    (k = 0 → ∃ c, passed x o e sid = some c) ∧
    ∃ a row spec, sign x o sid = some a ∧
      ColdJob.check x.hash row a.body spec x.ordinal x.epoch s.prior = some r ∧
      JournalCbor.encodeAt 32 e = some row := by
  simp [settled,guard,Option.bind_eq_some_iff,Option.isSome_iff_exists] at ok
  obtain ⟨fresh,a,sig,row,data,_,_,_,_,spec,_,q,checked,exact,pass,rfl⟩ := ok
  exact ⟨fresh,(ColdJob.contract checked).1,fun mem =>
    ColdJob.dispatched (exact.trans (decide_eq_true mem)),pass,_,_,_,sig,checked,data⟩

theorem exactFrame (ok : step x s es = some t) :
    t.sent.Nodup ∧ t.closed.Nodup ∧ Sublist s.prior t.prior ∧ Sublist s.sent t.sent ∧
    Sublist s.closed t.closed ∧ ∀ e ∈ es, ∃ d, delta x s e = some d := by
  simp [step,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨changes,rows,⟨a,b⟩,rfl⟩ := ok
  refine ⟨a,b,List.sublist_append_right _ _,List.sublist_append_right _ _,
    List.sublist_append_right _ _,?_⟩
  clear a b
  induction es generalizing changes with
  | nil => simp
  | cons e es ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at rows
    obtain ⟨d,hd,ds,rest,_⟩ := rows
    exact List.forall_mem_cons.mpr ⟨⟨_,hd⟩,ih _ rest⟩

#print axioms granted
#print axioms inspected
#print axioms earlier
#print axioms exactFrame

end Wvn.PrefixJobs
