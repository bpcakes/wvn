import CheckWire
import OperatorWire
/- sharded WIRE-POL-01..02. This decoder distinguishes a malformed record
   from a structurally valid policy with unassigned nested schemas.
   A partial decode never supplies a policy digest to a decision. -/
namespace Wvn.PolicyWire
open WireCbor WireFields ReceiptWire

def approval : Data → Bool
  | .array [.nat 1,r,c,v,t,b,a,s,k,h,n] =>
    repoId r && segmentId c && octets 32 v && octets 32 t && opt (octets 32) b &&
      segmentId a && segmentId s && num 0 1 k && segmentId h && sql n
  | _ => false

def independent (actor thread : String) : Data → Bool
  | .array [.nat 1,r,c,v,t,b,.text a,s,k,.text h,n] =>
    approval (.array [.nat 1,r,c,v,t,b,.text a,s,k,.text h,n]) &&
      decide (a ≠ actor ∧ h ≠ thread)
  | _ => false

theorem noSelf (ok : independent actor thread (.array [.nat 1,r,c,v,t,b,.text a,s,k,.text h,n]) = true) :
    a ≠ actor ∧ h ≠ thread := by
  simp only [independent,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.2

def stateKey : Data → Bool
  | .array [r,e,k,key] => repoId r && opt segmentId e && num 0 3 k && slashId key
  | _ => false

def node : Data → Bool
  | .array [.nat 0,.array [n,v,p]] => text 1 256 n && text 1 256 v && (RevisionWire.path p).isSome
  | .array [.nat 1,.array [n,v,url,d]] => text 1 256 n && text 1 256 v && text 1 2048 url && text 1 256 d
  | _ => false

def edge : Data → Bool
  | .array [a,b,k] => text 1 512 a && text 1 512 b && num 0 2 k
  | _ => false

def graph : Data → Bool
  | .array [.nat 1,k,ns,es,live] =>
    num 0 1 k && many 0 65536 node ns && many 0 65536 edge es && many 0 65536 (text 1 512) live
  | _ => false

def digest : Data → Option ByteArray
  | .bytes b => if b.size = 32 then some b else none
  | _ => none

def listOf (parse : Data → Option α) : Data → Option (List α)
  | .array xs => xs.mapM parse
  | _ => none

structure Check where
  spec : ByteArray
  platform : String
  tier : Nat
  variants : List ByteArray
  envs : List ByteArray
  age : Option Nat
  minimum : Option Nat

def integer : Data → Option Nat
  | .nat x => some x
  | _ => none

def entry : Data → Option Check
  | .array [d,.text p,.nat tier,variants,envs,age,minimum] => do
    let vs ← strings variants
    let es ← listOf digest envs
    guard (identifier true p && sorted 64 segmentId variants && increasing id es &&
      decide (tier < 2 ∧ vs ≠ [] ∧ es ≠ [] ∧ es.length ≤ 64) && opt pos age && opt u32 minimum)
    return ⟨← digest d,p,tier,vs,es,← WireSettlement.optional integer age,
      ← WireSettlement.optional integer minimum⟩
  | _ => none

theorem environments (ok : entry d = some k) :
    k.tier < 2 ∧ k.variants ≠ [] ∧ k.envs ≠ [] ∧ k.envs.length ≤ 64 ∧
      k.envs.Pairwise (fun a b => a.toList < b.toList) := by
  fun_cases entry d
  · simp [entry,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,es,_,⟨_,_,order,tier,vs,pos,cap,_⟩,_,_,_,_,_,_,rfl⟩ := ok
    exact ⟨tier,vs,pos,cap,(increasingExact _ _).mp order⟩
  · simp_all [entry]

def repoSet (v : Data) := (strings v).any fun ps => decide (ps.length ≤ 64) && RepoPath.check ps

def consumer : Data → Bool
  | .array [r,b,checks,mode] =>
    repoId r && slashId b && many 1 128 scopedId checks && sorted 128 scopedId checks && num 0 1 mode
  | _ => false

def exportRule : Data → Bool
  | .array [glob,mode] => text 1 512 glob && num 0 1 mode
  | _ => false

def owners (xs : Data) :=
  many 1 6 (num 0 5) xs &&
    (listOf integer xs).any fun ns => decide (ns.Pairwise (· < ·))

inductive Verdict where
  | malformed
  | unassigned
  | complete
  deriving DecidableEq

def missing : Data → Bool
  | .map [] => false
  | _ => true

def config : Data → Verdict
  | .array [.nat 1,roles,quorum,caches,proj,checks,regen,branches,tracks,env,consumers,exports] =>
    if owners roles && num 1 64 quorum && repoSet caches && repoSet proj &&
        pairs 65536 scopedId (fun x => (entry x).isSome) checks &&
        pairs 65536 scopedId (fun _ => true) regen &&
        pairs 65536 slashId (fun _ => true) branches &&
        pairs 65536 segmentId (fun _ => true) tracks &&
        pairs 65536 segmentId (fun _ => true) env &&
        many 0 64 consumer consumers && many 0 256 exportRule exports then
      if [regen,branches,tracks,env].any missing then .unassigned else .complete
    else .malformed
  | _ => .malformed

theorem noInvention (ok : config (.array [.nat 1,roles,q,c,p,ch,g,b,t,e,r,x]) = .complete) :
    g = .map [] ∧ b = .map [] ∧ t = .map [] ∧ e = .map [] := by
  have empty (d) (no : missing d = false) : d = .map [] := by
    fun_cases missing d <;> simp_all [missing]
  simp only [config] at ok
  split at ok
  · split at ok
    · contradiction
    rename_i no
    simp at no
    exact ⟨empty _ no.1,empty _ no.2.1,empty _ no.2.2.1,empty _ no.2.2.2⟩
  · contradiction

#print axioms noSelf
#print axioms environments
#print axioms noInvention
end Wvn.PolicyWire
