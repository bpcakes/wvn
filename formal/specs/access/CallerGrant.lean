import ApprovalAuthority
import CallerEvidence
import RoleMatrix

/- PS-WIRE-TOK-01, PS-MUT-00, PS-WIRE-LOG-03..06. The caller binding
   covers the *typed* slot. Reconcile comes from the authenticated
   RevisionHeader, autoLand from the resolved Branch policy, and the node
   from the signed frame. The grant cut holds the active actor and issuer
   keys, non-revoked embedded key IDs, seeds and primitive observations. -/
namespace Wvn.CallerGrant
open WireCbor (Data)
open SequenceWire (Digest)
open SignatureBinding (Verify)
open ApprovalAuthority (Cut token extend)
open DelegatedGrant (Grant)
open FrameIndependence (Key)
open CallerEvidence (Registry)

/- The authenticated RevisionHeader supplies origin. The existing Change
   and branch policy come from the pre-frame view. A missing row is
   different from a row in Wip, even when both have status code zero. -/
structure WriterCut where
  autoEnqueue : Bool := false
  origin : Nat := 0
  prior : Option Nat := none
  heads : List Digest := []

def canAdvance (s : WriterCut) : Bool :=
  decide (s.origin = 3 ∨ s.origin = 5) && s.heads.length == 1 &&
    s.prior.any (fun n => decide (n < 7 ∧ n ≠ 5))

def advances (s : WriterCut) : List Data → Bool
  | _::_::_::_::.array expected::_ =>
    canAdvance s && decide (expected.mapM Digest.read = some s.heads)
  | _ => false

def canQueue (s : WriterCut) (tag : Nat) (args : Data) : Bool :=
  if tag = 2 then true else
  match args with
  | .array [_,_,_,_,.null,.null] => tag == 0 && s.autoEnqueue
  | _ => false

theorem oneLive (ok : advances s (a::b::t::i::.array expected::rest) = true) :
    (s.origin = 3 ∨ s.origin = 5) ∧ s.heads.length = 1 ∧
    (∃ status, s.prior = some status ∧ status < 7 ∧ status ≠ 5) ∧
    expected.mapM Digest.read = some s.heads := by
  simpa [advances,canAdvance,Option.any_eq_true,and_assoc] using ok

theorem noQueueBypass :
    canQueue s 0 (.array [q,b,c,d,.null,.null]) = s.autoEnqueue ∧
    canQueue s 1 args = false ∧ canQueue s 2 args = true := by
  refine ⟨rfl,?_,rfl⟩
  unfold canQueue
  simp only [if_neg (by decide : (1:Nat) ≠ 2)]
  split <;> rfl

theorem solo (ok : canQueue s 0 args = true) :
    s.autoEnqueue = true ∧ ∃ q b c d, args = .array [q,b,c,d,.null,.null] := by
  unfold canQueue at ok
  simp only [if_neg (by decide : (0:Nat) ≠ 2)] at ok
  split at ok
  · exact ⟨ok,_,_,_,_,rfl⟩
  · contradiction

structure Context where
  cut : Cut
  writer : String
  autoLand : Bool
  reconcile : Bool
  owners : List (Digest × String)
  active : WriterCut

structure Call where
  repo : String
  tag : Nat
  verb : Nat
  actor : String
  sponsor : String
  idem : String
  req : Digest
  auth : Data
  mayAuto : Bool

def message (q : Call) : Data := .array [.nat 1,.text q.repo,.nat q.tag,
  .text q.actor,.text q.sponsor,.text q.idem,q.req.wire]

def tailFields (repo : String) (tag verb : Nat) (auto : Bool) (fs : List Data) : Option Call := do
  let [auth,req,.text idem,.text sponsor,.text actor] := fs.reverse.take 5 | none
  return ⟨repo,tag,verb,actor,sponsor,idem,← Digest.read req,auth,auto⟩

def fields (c : Context) : Data → Option Call
  | .array [.text repo,.nat 10,.array fs] => tailFields repo 10 (if c.reconcile then 2 else 1) (!c.reconcile && advances c.active fs) fs
  | .array [.text repo,.nat 11,.array (fs@(_::.nat 2::_))] => tailFields repo 11 3 false fs
  | .array [.text repo,.nat 11,.array fs] => tailFields repo 11 1 false fs
  | .array [.text repo,.nat 15,.array fs] => tailFields repo 15 5 false fs
  | .array [.text repo,.nat 16,.array (fs@(.array [.nat k,args]::_))] =>
    tailFields repo 16 4 (canQueue c.active k args) fs
  | .array [.text repo,.nat 17,.array (fs@(_::.array [_,_,_,_,_,_,_,_,_,_,_,r]::_))] =>
    tailFields repo 17 (if LogSchemas.notPresent r then 5 else 6)
      (c.autoLand && LogSchemas.notPresent r) fs
  | .array [.text repo,.nat 18,.array [.nat 0,.array fs]] => tailFields repo 18 9 false fs
  | .array [.text repo,.nat 19,.array [.nat k,.array fs]] =>
    tailFields repo 19 (if k == 0 then 8 else 9) false fs
  | _ => none

def read (c : Context) (raw : ByteArray) : Option Call := do
  let x ← RecordCbor.decode raw
  let tag ← LogSchemas.inspect x
  let q ← fields c x
  guard (q.tag = tag)
  return q

-- The log tag stays 11 on the signed request. Only the role lookup
-- uses the ApproveRevision matrix, and either permitted verb suffices.
def withdraw (q : Call) : Bool := q.tag == 11 && q.verb == 3

def roleTag (q : Call) := if withdraw q then 12 else q.tag

def verbAt (q : Call) (g : Grant) : Nat :=
  if withdraw q && !g.verbs.testBit 3 then 1 else q.verb

theorem withdrawalRoles (tag : q.tag = 11) (action : q.verb = 3) :
    RoleMatrix.required (roleTag q) = [0,1,2,3,4] := by
  simp [roleTag,withdraw,tag,action,RoleMatrix.required]

theorem withdrawalVerbs (tag : q.tag = 11) (action : q.verb = 3) (g : Grant) :
    g.verbs.testBit (verbAt q g) = true ↔
      g.verbs.testBit 3 = true ∨ g.verbs.testBit 1 = true := by
  cases h : g.verbs.testBit 3 <;> simp [verbAt,withdraw,tag,action,h]

def request (q : Call) (g : Grant) : DelegationCut.Request :=
  ⟨q.actor,q.sponsor,g.kind,verbAt q g,q.repo,[]⟩

def resolve (c : Context) : Registry := fun d => c.owners.lookup d

def rooted (c : Context) (g : Grant) : Bool :=
  if g.issuer ∈ c.cut.live.issuers then (resolve c g.issuer).isSome else true

def tokens (c : Context) (v : Verify) (rows rules : List Data) : Option (List Grant) := do
  let signed ← rows.mapM (token c.cut.live.tokHash v (extend c.cut rows))
  let gs ← DelegatedGrant.attach signed rules
  guard (gs.all (rooted c))
  return gs

def signed (c : Context) (v : Verify) (q : Call) (kid : Digest) (vk sig : Data) :=
  (JournalCbor.encodeAt 32 (message q)).any fun raw =>
    SignatureBinding.accept c.cut.live.tokHash v 5 raw kid vk sig

inductive Proof where
  | direct (id : Digest)
  | delegated (chain : List Grant)
  | autonomous
  deriving DecidableEq

def direct (c : Context) (v : Verify) (q : Call) (kid sig : Data) : Option Proof := do
  let d ← Digest.read kid
  guard (q.actor = q.sponsor ∧ (q.actor,d) ∈ c.cut.principals)
  guard (c.cut.live.sponsors.any fun x => decide (x.1 = q.actor ∧ x.2 ≤ 1))
  let vk ← c.cut.keys.lookup d
  guard (signed c v q d vk sig)
  return .direct d

def delegated (c : Context) (v : Verify) (q : Call) (rows rules : List Data) (sig : Data) : Option Proof := do
  let gs ← tokens c v rows rules
  let g ← gs.getLast?
  guard (DelegationCut.approve c.cut.live (request q g) gs)
  let (kid,vk) ← g.pair
  guard (signed c v q kid vk sig)
  return .delegated gs

def verify (c : Context) (v : Verify) (q : Call) : Option Proof :=
  match q.auth with
  | .array [.nat 0,.array [k,sig]] => direct c v q k sig
  | .array [.nat 1,.array [.array rows,.array rules,sig]] => delegated c v q rows rules sig
  | .array [.nat 2,.array []] =>
    if q.actor = c.writer ∧ q.sponsor = c.writer ∧ q.mayAuto = true then some .autonomous else none
  | _ => none

def reads (c : Context) (q : Call) : Proof → List Key
  | .direct d => RoleMatrix.reads q.repo q.actor (roleTag q) ++ CallerEvidence.direct q.actor d
  | .delegated gs => RoleMatrix.reads q.repo q.sponsor (roleTag q) ++ CallerEvidence.access (resolve c) gs
  | .autonomous => []

def permitted (c : Context) (q : Call) : Proof → Bool
  | .autonomous => true
  | _ => RoleMatrix.permitted c.cut.roles q.sponsor (roleTag q)

def check (c : Context) (v : Verify) (raw : ByteArray) : Option (Call × Proof) := do
  let q ← read c raw
  let proof ← verify c v q
  guard (permitted c q proof)
  return (q,proof)

theorem adjudicated (ok : check c v raw = some (q,p)) :
    read c raw = some q ∧ verify c v q = some p ∧ permitted c q p = true := by
  simp [check,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,a,_,b,d,rfl,rfl⟩ := ok
  exact ⟨a,b,d⟩

theorem roleAtCut (ok : check c v raw = some (q,p)) (client : p ≠ .autonomous) :
    ∃ i ∈ RoleMatrix.required (roleTag q), (q.sponsor,i) ∈ c.cut.roles := by
  have role := (adjudicated ok).2.2
  apply RoleMatrix.someRole
  cases p <;> first | exact role | contradiction

theorem exactInput (ok : signed c v q d vk sig = true) :
    ∃ bytes a pk s,
      JournalCbor.encodeAt 32 (.array [.nat 1,.text q.repo,.nat q.tag,
        .text q.actor,.text q.sponsor,.text q.idem,q.req.wire]) = some bytes ∧
      vk = .array [.nat a,.bytes pk] ∧ sig = .array [.nat a,.bytes s] ∧
      v a pk ByteArray.empty ("wvn-caller-auth-v1".toUTF8.push 0 ++ bytes) s = true := by
  simp only [signed,Option.any_eq_true] at ok
  obtain ⟨bytes,enc,yes⟩ := ok
  obtain ⟨a,pk,s,msg,vk',sig',pre,auth⟩ :=
    SignatureBinding.verified (SignatureBinding.combined yes).2
  rw [SignatureBinding.caller] at pre
  cases Option.some.inj pre
  exact ⟨_,_,_,_,enc,vk',sig',auth⟩

theorem principal (ok : direct c v q kid sig = some (.direct d)) :
    q.actor = q.sponsor ∧ (q.actor,d) ∈ c.cut.principals ∧
    ∃ vk, c.cut.keys.lookup d = some vk ∧ signed c v q d vk sig = true := by
  simp [direct,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,⟨a,b⟩,_,x,found,accepted,rfl⟩ := ok
  exact ⟨a,b,x,found,accepted⟩

theorem ancestry (ok : delegated c v q rows rules sig = some (.delegated gs)) :
    tokens c v rows rules = some gs ∧ ∃ g kid vk,
      gs.getLast? = some g ∧ g.pair = some (kid,vk) ∧
      DelegationCut.approve c.cut.live (request q g) gs = true ∧
      signed c v q kid vk sig = true := by
  simp [delegated,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,ts,g,last,auth,kid,vk,pair,used,rfl⟩ := ok
  exact ⟨ts,_,_,_,last,pair,auth,used⟩

theorem live (ok : delegated c v q rows rules sig = some (.delegated gs)) (m : g ∈ gs) :
    g.id ∉ c.cut.live.revoked ∧
    ∃ d ∈ g.repos, DelegatedGrant.scope c.cut.live.tokHash c.cut.live.seeds g.root q.repo g.lanes d = true := by
  obtain ⟨_,_,_,_,_,_,approved,_⟩ := ancestry ok
  obtain ⟨_,_,_,_,_,_,_,_,_,active,bound⟩ := DelegationCut.allLinks approved m
  exact ⟨active,(DelegationCut.scopeBound bound).1⟩

theorem autonomous (auth : q.auth = .array [.nat 2,.array []])
    (ok : verify c v q = some .autonomous) :
    q.actor = c.writer ∧ q.sponsor = c.writer ∧ q.mayAuto = true ∧
    reads c q .autonomous = [] := by
  simp [verify,auth] at ok
  exact ⟨ok.1,ok.2.1,ok.2.2,rfl⟩

theorem deterministic (a : check c v raw = some x) (b : check c v raw = some y) :
    x = y ∧ reads c x.1 x.2 = reads c y.1 y.2 := by
  cases Option.some.inj (a.symm.trans b)
  exact ⟨rfl,rfl⟩

theorem ownerConflict (h : g ∈ gs) (bound : resolve c g.issuer = some who) :
    FrameIndependence.admit [⟨[],[.keyOwner 1 who]⟩,⟨reads c q (.delegated gs),writes⟩] = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have key := CallerEvidence.included (resolve := resolve c) h (k := .keyOwner 1 who)
    (.inr (.inr (by simp [CallerEvidence.ownerReads,bound])))
  exact FrameIndependence.pairConflict (k := .keyOwner 1 who) ok List.mem_cons_self
    (.inl (List.mem_append_right _ key))

structure Module where
  repo : String
  payload : Data
  rows : List Data
  rules : List Data
  sig : Data

def projectModule : Data → Option Module
  | .array [.text repo,.nat 21,.array [.text ns,ver,k,data,added,retired,idem,.array [.array rows,.array rules,sig]]] =>
    if ns = "sys.packs" then none else
    some ⟨repo,.array [.nat 1,.text repo,.text ns,ver,k,data,added,retired,idem],rows,rules,sig⟩
  | _ => none

theorem consolidationIsInternal :
    projectModule (.array [.text repo,.nat 21,.array [.text "sys.packs",ver,k,data,
      added,retired,idem,.array [.array rows,.array rules,sig]]]) = none := by
  simp [projectModule]

def moduleGrant (c : Context) (v : Verify) (raw : ByteArray) : Option (List Grant) := do
  let d ← RecordCbor.decode raw
  guard (LogSchemas.inspect d = some 21)
  let m ← projectModule d
  let chain ← tokens c v m.rows m.rules
  let g ← chain.getLast?
  guard (RoleMatrix.permitted c.cut.roles g.sponsor 21)
  guard (DelegationCut.approve c.cut.live ⟨g.actor,g.sponsor,g.kind,10,m.repo,[]⟩ chain)
  let (kid,vk) ← g.pair
  let bytes ← JournalCbor.encodeAt 32 m.payload
  guard (SignatureBinding.accept c.cut.live.tokHash v 6 bytes kid vk m.sig)
  return chain

theorem authenticatedModule (ok : moduleGrant c v raw = some gs) :
    ∃ d m g kid vk msg, RecordCbor.decode raw = some d ∧
    LogSchemas.inspect d = some 21 ∧ projectModule d = some m ∧
    tokens c v m.rows m.rules = some gs ∧ gs.getLast? = some g ∧
    RoleMatrix.permitted c.cut.roles g.sponsor 21 = true ∧
    DelegationCut.approve c.cut.live ⟨g.actor,g.sponsor,g.kind,10,m.repo,[]⟩ gs = true ∧
    g.pair = some (kid,vk) ∧ JournalCbor.encodeAt 32 m.payload = some msg ∧
    SignatureBinding.accept c.cut.live.tokHash v 6 msg kid vk m.sig = true := by
  simp [moduleGrant,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨d,a,b,m,p,_,ts,g,last,role,auth,kid,vk,pair,bs,msg,sign,rfl⟩ := ok
  exact ⟨d,m,g,kid,vk,bs,a,b,p,ts,last,role,auth,pair,msg,sign⟩

theorem signedReads (hs : check c v raw = some (q,.delegated gs)) (m : g ∈ gs) :
    g.id ∉ c.cut.live.revoked ∧
    Key.tokenChain g.id ∈ reads c q (.delegated gs) ∧
    ∃ rows rules sig, q.auth = .array [.nat 1,.array [.array rows,.array rules,sig]] ∧
      tokens c v rows rules = some gs := by
  have ok := (adjudicated hs).2.1
  unfold verify at ok
  split at ok
  · simp [direct,guard,Option.bind_eq_some_iff] at ok
  · rename_i rows rules sig auth
    exact ⟨(live ok m).1,List.mem_append_right _ (CallerEvidence.included m
      (.inr (.inl (by simp [CallerEvidence.localReads])))),rows,rules,sig,auth,(ancestry ok).1⟩
  · split at ok <;> simp at ok
  · contradiction

theorem idempotencyBound (ok : check c v raw = some (q,p)) :
    ∃ d, RecordCbor.decode raw = some d ∧ LogSchemas.inspect d = some q.tag ∧
      fields c d = some q ∧ verify c v q = some p := by
  obtain ⟨look,verified,_⟩ := adjudicated ok
  simp [read,guard,Option.bind_eq_some_iff] at look
  obtain ⟨d,decoded,tag,out⟩ := look
  exact ⟨d,decoded,tag,out,verified⟩

#print axioms oneLive
#print axioms noQueueBypass
#print axioms solo
#print axioms withdrawalRoles
#print axioms withdrawalVerbs
#print axioms adjudicated
#print axioms roleAtCut
#print axioms exactInput
#print axioms principal
#print axioms ancestry
#print axioms live
#print axioms autonomous
#print axioms deterministic
#print axioms ownerConflict
#print axioms consolidationIsInternal
#print axioms authenticatedModule
#print axioms signedReads
#print axioms idempotencyBound

end Wvn.CallerGrant
