import ReceiptWire
import PackWire
/- sharded WIRE-REP-09..12. Check discriminants, tuple widths, the Repository
   and dispatch generation in one operation. Settlement may refer to a
   job dispatched before a restore. The earlier origin must match exactly. -/
namespace Wvn.JobEntryWire
open WireCbor WireFields WireSettlement

def job (x : Data) := (origin x).any Origin.valid

def binding : Data → Bool
  | .array [dep,env,release,external] => fixed dep && segmentId env && fixed release && octets 32 external
  | _ => false

def deployment (kind : Nat) (effect : Data) :=
  if kind = 3 then binding effect else match effect with
    | .null => true
    | _ => false

theorem effectExactly (ok : deployment kind e = true) : e = .null ↔ kind ≠ 3 := by
  by_cases h : kind = 3
  · have ne : e ≠ .null := by intro same; simp [deployment,h,same,binding] at ok
    simp [h,ne]
  · cases e <;> simp_all [deployment]

def pins := many 1 4096 PackWire.metadata

def retained : Data → Bool
  | .array [r,as',ps] => octets 32 r && many 0 4096 (octets 32) as' && pins ps
  | _ => false

def retention (kind outcome : Nat) : Data → Bool
  | .null => decide (outcome ≠ 0 ∨ kind ≠ 1 ∧ kind ≠ 2)
  | other => decide (outcome = 0) && retained other

theorem needsPins (required : k = 1 ∨ k = 2) (ok : retention k 0 e = true) : retained e = true := by
  cases e <;> simp_all [retention]

theorem neverFailedPins (no : t ≠ 0) (ok : retention k t x = true) : x = .null := by
  cases x <;> simp_all [retention]

def publish (id track rev tree build env versionMeta prov outputs checks : Data) :=
  fixed id && segmentId track && octets 32 rev && octets 32 tree && octets 32 build &&
    octets 32 env && ReceiptWire.metadata versionMeta && RevisionWire.provenance prov &&
    ReceiptWire.pairs 65536 slashId ReceiptWire.artifact outputs && sorted 128 scopedId checks

def bundle : Data → Bool
  | .array [.nat 1,repo,id,track,rev,tree,build,env,versionMeta,prov,outputs,checks] =>
    repoId repo && publish id track rev tree build env versionMeta prov outputs checks
  | _ => false

def core (repo : String) : Data → Option Data
  | .array [id,track,rev,tree,build,env,versionMeta,prov,outputs,checks,_,_,_,_,_] =>
    some (.array [.nat 1,.text repo,id,track,rev,tree,build,env,versionMeta,prov,outputs,checks])
  | _ => none

def actor (a s k d : Data) := segmentId a && segmentId s && text 1 256 k && octets 32 d

def payload : Nat → Data → Bool
  | 8,.array [j,e] => (origin j).any fun o => o.valid && deployment o.kind e
  | 9,.array [j,.nat t,assets] => (origin j).any fun o =>
    o.valid && decide (t < 3) && retention o.kind t assets
  | 10,.array [c,d,p,tier,rev,tree,strict,whole,negative,fixture,diag,ps,a,s,k,h] =>
    scopedId c && octets 32 d && segmentId p && num 0 1 tier &&
      [rev,tree,strict,whole,negative,fixture].all (octets 32) &&
      text 1 1024 diag && pins ps && actor a s k h
  | 12,.array [id,track,rev,tree,build,env,versionMeta,prov,outputs,checks,ps,a,s,k,h] =>
    publish id track rev tree build env versionMeta prov outputs checks && pins ps && actor a s k h
  | _,_ => false

def localPack (repo : String) : Data → Bool
  | .array (_::.text r::_) => decide (r = repo)
  | _ => false

def localPins (repo : String) := many 1 4096 (localPack repo)

def removals (repo : String) : Data → Option String
  | .text key =>
    if (PackWire.parts key repo 1).isSome || (PackWire.parts key repo 2).isSome then some key else none
  | _ => none

def addedKey : Data → Option String
  | .array (.text k::_) => some k
  | _ => none

def exchange (repo : String) (ps rs : List Data) : Bool :=
  match ps.mapM addedKey, rs.mapM (removals repo) with
  | some added, some retired =>
    localPins repo (.array ps) && added.all (fun k => decide (k ∉ retired))
  | _,_ => false

theorem distinctPacks (ok : exchange repo ps rs = true)
    (a : ps.mapM addedKey = some added) (r : rs.mapM (removals repo) = some retired) :
    ∀ k ∈ added, k ∉ retired := by
  simp [exchange,a,r] at ok
  exact ok.2

def agrees (repo : String) (gen : Nat) : Data → Bool
  | .array [.nat 8,.array [j,_]] =>
    (origin j).any fun o => decide (o.repo = repo ∧ o.generation = gen)
  | .array [.nat 9,.array [j,_,ret]] =>
    ((origin j).any fun o => decide (o.repo = repo)) &&
      match ret with
      | .null => true
      | .array [_,_,ps] => localPins repo ps
      | _ => false
  | .array [.nat 10,.array [_,_,_,_,_,_,_,_,_,_,_,ps,_,_,_,_]]
  | .array [.nat 12,.array [_,_,_,_,_,_,_,_,_,_,ps,_,_,_,_]]
  | .array [.nat 2,.array [_,_,_,_,_,_,_,ps,_,_,_]] => localPins repo ps
  | .array [.nat 17,.array [_,_,_,.array ps,.array rs,_]] => exchange repo ps rs
  | _ => true

theorem started (h : payload 8 (.array [j,e]) = true)
    (ctx : agrees repo gen (.array [.nat 8,.array [j,e]]) = true) :
    ∃ o : Origin, j = o.wire ∧ o.valid = true ∧ o.repo = repo ∧ o.generation = gen ∧
      (e = .null ↔ o.kind ≠ 3) := by
  cases k : origin j with
  | none => simp [payload,k] at h
  | some o =>
    simp [payload,agrees,k] at h ctx
    exact ⟨o,(originInverse k).symm,h.1,ctx.1,ctx.2,effectExactly h.2⟩

theorem sharedCore (good : payload 12 d = true) (name : identifier true repo = true) :
    ∃ c, core repo d = some c ∧ bundle c = true := by
  unfold payload at good
  split at good <;> try contradiction
  simp only [Bool.and_eq_true] at good
  simp [core,bundle,repoId,segmentId,name,good.1.1]

def closes (prior : Origin) (ordinal n : Nat) : Data → Bool
  | .array [j,.nat kind,a] => decide (ordinal < n ∧ origin j = some prior) &&
    payload 9 (.array [j,.nat kind,a])
  | _ => false

theorem exactOrigin (ok : closes o before after (.array [j,.nat t,ret]) = true) :
    before < after ∧ j = o.wire ∧ o.valid = true ∧ t < 3 ∧ retention o.kind t ret = true := by
  simp only [closes,Bool.and_eq_true,decide_eq_true_eq] at ok
  have matchJob := ok.1.2
  exact ⟨ok.1.1,(originInverse matchJob).symm,by simpa [payload,matchJob,and_assoc] using ok.2⟩

#print axioms effectExactly
#print axioms needsPins
#print axioms neverFailedPins
#print axioms distinctPacks
#print axioms started
#print axioms sharedCore
#print axioms exactOrigin
end Wvn.JobEntryWire
