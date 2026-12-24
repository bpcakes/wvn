import WireAtoms
import FrameWire
import Footprints
import FrameDecision
import IdentityBatch
/- sharded MUT-00, sharded MUT-CTL-01..06, sharded MUT-LAND-02, sharded MUT-COORD-01.
   Authority and replay selectors come from the typed payload. A signer
   revocation needs the associated Repository. Receipt, grant and scope
   selectors additionally need the authenticated L1 projection. -/
namespace Wvn.FrameKeys
open WireCbor WireAtoms Footprints

structure Caller where
  actor : Nat
  sponsor : Nat
  token : Nat
  issuer : Nat

def dependencies (g : Caller) :=
  [Key.repo (.denial (.sponsor g.sponsor)),.repo (.denial (.token g.token)),
   .repo (.denial (.issuer g.issuer))]

inductive Context where
  | plain
  | repoAdmin
  | signerRepo (repo : Nat)
  | caller (grant : Caller)
  | beginSponsor (admin : Bool)
  | dispatch (g : Option Caller) (scope : Nat)
  | settle (g : Option Caller)
  | qualify (g : Caller) (strict whole neg d e : Nat)
  | publish (g : Caller) (build : Nat)
  | landing (sponsors signers scopes : List Nat) (qual : List (Nat × Nat × Nat × Nat))
      (token issuer : Nat)

inductive Extra where
  | globalKey (key : Nat)
  | globalId (id : Nat)
  | op (id : Nat)
  | reply (actor idem : Nat)
  | format1 (ext gen : Nat)
  | release (id : Nat)
  | admin (actor idem : Nat)
  deriving DecidableEq

structure Selection where
  tag : FrameDecision.Tag
  pair : SetPair
  extra : List Extra := []
  offline : Bool := false

def simple (tag : FrameDecision.Tag) (pair : SetPair) : Selection := { tag, pair }

def sameSet (ks : List Key) : SetPair := ⟨ks,ks⟩

def nameField : Data → Option Nat
  | .text t => some (name t)
  | _ => none

def binaryField : Data → Option Nat
  | .bytes bs => some (octets bs)
  | _ => none

def first : Data → Option Nat
  | .array (x::_) => nameField x
  | _ => none

def changes : Data → Option (List Nat × Bool)
  | .null => some ([],false)
  | .array [_,.array digests,.flag bump] => return (← digests.mapM binaryField,bump)
  | _ => none

def subject : Data → Option Subject
  | .array [.nat 0,.bytes k] => some (.signer (octets k))
  | .array [.nat 1,.text p] => some (.sponsor (name p))
  | .array [.nat 2,.text r] => some (.runner (name r))
  | .array [.nat 3,.bytes t] => some (.token (octets t))
  | .array [.nat 4,.bytes k] => some (.issuer (octets k))
  | _ => none

def identity : Subject → Context → Option Control
  | .signer k,.signerRepo r => some (.signer r k)
  | .sponsor p,.plain => some (.principal p)
  | .runner r,.plain => some (.runner r)
  | .token t,.plain => some (.token t)
  | .issuer k,.plain => some (.issuer k)
  | _,_ => none

-- Extra mirrors the selectors that must also be compared with the
-- immutable history or the applicable reply ledger before publication.
def selector : Extra → Key
  | .globalKey k => .ctl (.globalKey k)
  | .globalId i => .ctl (.globalId i)
  | .op n => .ctl (.revoke n)
  | .admin a i => .ctl (.actorIdem a i)
  | .format1 e g => .repo (.format1 e g)
  | .release r => .repo (.release r)
  | .reply a i => .repo (.actorIdem a i)

def build (tag : FrameDecision.Tag) (reads writes : List Key) (extra : List Extra) : Selection :=
  ⟨tag,⟨reads,writes ++ extra.map selector⟩,extra,false⟩

theorem selected (h : e ∈ extras) :
    selector e ∈ (build tag reads writes extras).pair.writes := by
  simp [build,List.mem_map_of_mem h]

def authority (admin idem : Nat) (writes : List Key) (ids : List Extra)
    (read : List Key := []) (role : Control := .role none admin 0) : Selection :=
  build .control ([.ctl (.principal admin),.ctl role,.ctl (.actorIdem admin idem)] ++ read)
    writes (.admin admin idem :: ids)

def grant (admin idem id role : Nat) (repo : Option Nat) (localRole : Bool) : Selection :=
  authority admin idem [.ctl (.role repo id role)] []
    (repo.toList.map (fun r => .ctl (.roster r)))
    (if localRole then .role repo admin 1 else .role none admin 0)

def enrollment (admin idem repo signer runner : Nat) : Selection :=
  authority admin idem [.ctl (.signer repo signer),.ctl (.runner runner)]
    [.globalKey signer,.globalId runner] [.ctl (.roster repo)]

def adminSet (x : Selection) : Selection :=
  {x with pair := ⟨.ctl .adminSet :: x.pair.reads,.ctl .adminSet :: x.pair.writes⟩}

def roleChange (remove : Bool) (scope : Data) (p role a i : Nat) (ctx : Context) :
    Option Selection := do
  let via ← match ctx with
    | .plain => some false
    | .repoAdmin => if 2 ≤ role then some true else none
    | _ => none
  let x := grant a i p role (nameField scope) via
  return if remove && role == 0 then adminSet x else x

def revoke (admin : Bool) (op a i : Nat) :=
  let x := build .beginRevoke [.ctl (.principal a),.ctl (.role none a 0),.ctl (.actorIdem a i)]
    [.ctl .openSet] [.admin a i,.op op]
  if admin then adminSet x else x

theorem adminClash : ¬Independent (adminSet a).pair (adminSet b).pair :=
  sharedWrite (k := Key.ctl .adminSet) (by simp [adminSet]) (by simp [adminSet])

theorem revokeRole : ¬Independent (grant a i b 0 none false).pair (revoke flag op b j).pair :=
  relied (k := Key.ctl (.role none b 0)) (by simp [grant,authority,build])
    (by cases flag <;> simp [revoke,build,adminSet])

def control : Nat → Data → Context → Option Selection
  | 0,.array [.text root,_,.bytes pk,.text iss,.bytes ik],.plain =>
    some (build .control [] [.ctl .restore,.ctl .adminSet,.ctl (.principal (name root)),.ctl (.issuer (octets ik))]
      [.globalId (name root),.globalId (name iss),.globalKey (octets pk),.globalKey (octets ik)])
  | 1,.array [.text repo,.text sponsor],.plain =>
    some (build .create [.ctl (.principal (name sponsor)),.ctl (.role none (name sponsor) 0),.ctl .openSet]
      [.ctl (.roster (name repo)),.ctl .rosterAll] [.globalId (name repo)])
  | 2,.array [.text id,_,.text root,pk,.text a,.text i,_],.plain =>
    some (authority (name a) (name i) [.ctl (.principal (name id))]
      (.globalId (name id) :: ((binaryField pk).toList.map Extra.globalKey))
      (if id = root then [] else [.ctl (.principal (name root))]))
  | 3,.array [.text id,.bytes pk,.text a,.text i,_],.plain =>
    some (authority (name a) (name i) [.ctl (.issuer (octets pk))]
      [.globalId (name id),.globalKey (octets pk)])
  | 4,.array [.bytes k,.text r,.text repo,_,_,_,_,.text a,.text i,_],.plain =>
    some (enrollment (name a) (name i) (name repo) (octets k) (name r))
  | 5,.array [scope,.text p,.nat role,.text a,.text i,_],ctx =>
    roleChange false scope (name p) role (name a) (name i) ctx
  | 6,.array [scope,.text p,.nat role,.text a,.text i,_],ctx =>
    roleChange true scope (name p) role (name a) (name i) ctx
  | 7,.array [.text kek,_,.text a,.text i,_],.plain =>
    some (authority (name a) (name i) [.ctl (.kek (name kek))] [.globalId (name kek)])
  | 8,_,.plain => some (simple .control (sameSet [.ctl .clock]))
  | 9,.array (.text backup::_),.plain =>
    some (build .control [.ctl .rosterAll,.ctl .clock] [.ctl (.backup (name backup))]
      [.globalId (name backup)])
  | 10,.array [.nat op,s,_,.text a,.text i,_],ctx => do
    match ← subject s,ctx with
    | .sponsor _,.beginSponsor active => some (revoke active op (name a) (name i))
    | .sponsor _,_ => none
    | _,.plain => some (revoke false op (name a) (name i))
    | _,_ => none
  | 11,.array [.nat op,s,_],ctx => do
    return simple .finalizeRevoke (finalizeOp op (← identity (← subject s) ctx))
  | 12,.array (.text id::_),.plain =>
    some (build .beginRestore [] [.ctl .restore] [.globalId (name id)])
  | 13,_,.plain => some (simple .finalizeRestore ⟨[],[.ctl .restore]⟩)
  | _,_,_ => none

def sequence (actor seq key : Nat) : Selection :=
  build .repo [.repo (.actorIdem actor key),.repo (.seqHigh seq)] [.repo (.seqHigh seq)]
    [.reply actor key]

def claim (actor task event key : Nat) (token : Option Nat := none) : Selection :=
  let keys := [.repo (.claimTask task),.repo (.claimEvent event)] ++
    token.toList.map (fun t => Key.repo (.denial (.token t)))
  build .repo (.repo (.actorIdem actor key) :: keys) keys [.reply actor key]

def commit (base : SetPair) (token issuer : Nat) (bump : Bool) : Selection :=
  simple .repo ⟨.repo (.denial (.token token)) :: .repo (.denial (.issuer issuer)) :: base.reads,
     (if bump then [.repo .taintAll] else []) ++ base.writes⟩

def authorize (g : Caller) (x : Selection) : Selection :=
  {x with pair := ⟨dependencies g ++ x.pair.reads,x.pair.writes⟩}

def onBehalf (g : Option Caller) (x : Selection) :=
  match g with
  | some who => authorize who x
  | none => x

def imported (id gen : Nat) (x : Selection) : Selection :=
  {x with
    extra := .format1 id gen :: x.extra
    pair := ⟨x.pair.reads,.repo (.format1 id gen) :: x.pair.writes⟩}

def coordinate : Nat → Data → Option Selection
  | 4,.array [.text seq,.text a,.text k,_,_] => some (sequence (name a) (name seq) (name k))
  | 5,.array [.text id,.text a,_,_,.text k,_,.text task,_,.nat gen,_,prior] => do
    let x := claim (name a) (name task) (name id) (name k)
    return match prior with
    | .text ext => imported (name ext) gen x
    | _ => x
  | 6,.array [.text id,.text a,.text k,_,.text task,_] =>
    some (claim (name a) (name task) (name id) (name k))
  | 7,.array [.text id,.text a,_,.text k,_,.text task,_,_,token,_] =>
    some (claim (name a) (name task) (name id) (name k) (binaryField token))
  | _,_ => none

def coordination (t : Nat) (body : Data) (g : Caller) : Option Selection := do
  let x ← coordinate t body
  let .array (_::.text a::rest) := body | none
  guard (g.actor = name a)
  if t = 5 ∨ t = 7 then
    let .text s::_ := rest | none
    guard (g.sponsor = name s)
  if t = 7 then
    guard (Key.repo (.denial (.token g.token)) ∉ x.pair.writes)
  return authorize g x

def packKeys (packs : List Data) : Option (List Key) := do
  return (← packs.mapM first).map (fun p => .repo (.pack p))

def jobKeys : Data → Option (Key × Key × Key × Nat)
  | .array [_,.nat kind,.text k,.nat attempt,.text r,.bytes s,_,_] =>
    some (.repo (.job kind (name k) attempt),.repo (.denial (.runner (name r))),
        .repo (.denial (.signer (octets s))),name k)
  | _ => none

def dispatch (o effect : Data) (g : Option Caller) (scope : Nat) : Option Selection := do
  let (job,runner,signer,step) ← jobKeys o
  let wr ← match effect with
    | .null => some []
    | .array [.text dep,_,.text rel,_] => some [Key.repo (.effect (name dep) step (name rel))]
    | _ => none
  return onBehalf g (simple .repo ⟨[signer,runner,.repo (.taint scope)],job::wr⟩)

def settlement (o held : Data) (g : Option Caller) : Option Selection := do
  let (job,_,signer,_) ← jobKeys o
  let keys ← match held with
    | .null => some []
    | .array [_,_,.array packs] => packKeys packs
    | _ => none
  return onBehalf g (simple .repo ⟨[job,signer],job::keys⟩)

def reply (g : Caller) (actor sponsor idem : String) (reads writes : List Key) (f : List Extra) :
    Option Selection := do
  guard (name actor = g.actor ∧ name sponsor = g.sponsor)
  return authorize g (build .repo (.repo (.actorIdem g.actor (name idem)) :: reads)
    writes (.reply g.actor (name idem) :: f))

def delivery : Nat → Data → Context → Option Selection
  | 8,.array [o,e],.dispatch g d => dispatch o e g d
  | 9,.array [o,_,retained],.settle g => settlement o retained g
  | 10,.array [.text c,.bytes h,.text p,.nat t,_,_,_,_,_,_,_,.array packs,
      .text a,.text s,.text i,_],.qualify g strict whole neg d e => do
    reply g a s i
      [.repo (.denial (.signer strict)),.repo (.denial (.signer whole)),
       .repo (.denial (.signer neg)),.repo (.taint d),.repo (.taint e)]
      (.repo (.scopeQual (name c) (octets h) (name p) t) :: (← packKeys packs)) []
  | 12,.array [.text r,.text track,_,_,_,_,_,_,_,.array checks,.array packs,
      .text a,.text s,.text i,_],.publish g signer => do
    let immediate := if checks.isEmpty then [Key.repo (.track (name track))] else []
    reply g a s i [.repo (.denial (.signer signer))] (immediate ++ (← packKeys packs)) [.release (name r)]
  | _,_,_ => none

def repository : Nat → Data → Context → Option Selection
  | 0,.array [_,_,s],.plain => return simple .sync (sync (← subject s))
  | 1,_,.plain => some (simple .repoBarrier ⟨[],[.repo .barrier]⟩)
  | 2,.array [_,.text b,_,.text sponsor,_,_,.array window,.array packs,_,undo,_],
      .landing sponsors signers scopes quals token issuer => do
    let (taint,bump) ← changes undo
    let deps := landing (name b) (name sponsor :: sponsors) signers scopes quals
      (← window.mapM first) taint (← packs.mapM first)
    return commit deps token issuer bump
  | 3,.array [_,.text b],.plain => some (simple .repo (abort (name b)))
  | t,p,.caller g => coordination t p g
  | 17,_,.plain => some ⟨.repo,⟨[],[.repo .barrier]⟩,[],true⟩
  | t,p,ctx => delivery t p ctx

def keys : FrameWire.Shard → Data → Context → Option Selection
  | .ctl,.array [.nat t,p],ctx => control t p ctx
  | .repo _,.array [.nat t,p],ctx => repository t p ctx
  | _,_,_ => none

def pairs (xs : List Selection) := xs.map Selection.pair
def added (xs : List Selection) := xs.flatMap Selection.extra
def supplemental (xs : List Selection) := decide (added xs).Nodup

theorem repeated (x y : Selection) (a : e ∈ x.extra) (b : e ∈ y.extra) :
    supplemental [x,y] = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have n : (x.extra ++ y.extra).Nodup := by simpa [supplemental,added] using ok
  exact (List.nodup_append.mp n).2.2 _ a _ b rfl

theorem sharedKey : supplemental [enrollment a ia r k i,enrollment b ib s k j] = false :=
  repeated _ _ (e := .globalKey k) (by simp [enrollment,authority,build]) (by simp [enrollment,authority,build])

theorem sharedRunner : supplemental [enrollment a ia r k i,enrollment b ib s l i] = false :=
  repeated _ _ (e := .globalId i) (by simp [enrollment,authority,build]) (by simp [enrollment,authority,build])

theorem crossKind : supplemental [sequence a seq idem,claim a task event idem] = false :=
  repeated _ _ (e := .reply a idem) (by simp [sequence,build]) (by simp [claim,build])

theorem scopeNeeded : control 11 (.array [.nat op,.array [.nat 0,.bytes k],n]) .plain = none :=
  rfl

theorem actorFromWire :
    coordinate 4 (.array [.text seq,.text actor,.text k,h,v]) =
      some (sequence (name actor) (name seq) (name k)) := rfl

theorem noCaller :
    repository 4 (.array [.text seq,.text actor,.text k,h,v]) .plain = none := rfl

theorem importClash :
    ¬Independent (imported ext gen a).pair (imported ext gen b).pair :=
  sharedWrite (k := Key.repo (.format1 ext gen)) (by simp [imported]) (by simp [imported])

theorem denyCaller {g : Caller} {s : Subject} (uses : s = .sponsor g.sponsor ∨ s = .token g.token ∨ s = .issuer g.issuer) :
    ¬Independent (sync s) (authorize g x).pair := by
  apply relied (k := .repo (.denial s)) (by simp [sync])
  rcases uses with rfl|rfl|rfl <;> simp [authorize,dependencies]

theorem noCommitHints : repository 2
    (.array [landingId,.text b,a,s,t,tip,.array items,.array packs,policy,undo,consumers]) .plain = none := by
  cases s <;> rfl

theorem actorClash : ¬Independent (sequence a s i).pair (claim a task event i token).pair :=
  sharedWrite (k := Key.repo (.actorIdem a i))
    (by simp [sequence,build,selector]) (by simp [claim,build,selector])

theorem tokenWins : ¬Independent (sync (.token t)) (commit deps t i bump).pair :=
  relied (k := Key.repo (.denial (.token t))) (by simp [sync]) (by simp [commit,simple])

theorem issuerWins : ¬Independent (sync (.issuer i)) (commit deps t i bump).pair :=
  relied (k := Key.repo (.denial (.issuer i))) (by simp [sync]) (by simp [commit,simple])

#print axioms selected
#print axioms adminClash
#print axioms revokeRole
#print axioms repeated
#print axioms sharedKey
#print axioms sharedRunner
#print axioms crossKind
#print axioms scopeNeeded
#print axioms actorFromWire
#print axioms noCaller
#print axioms importClash
#print axioms denyCaller
#print axioms noCommitHints
#print axioms actorClash
#print axioms tokenWins
#print axioms issuerWins
end Wvn.FrameKeys
