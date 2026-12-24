import BonsaiProjection
import LoggedRequest

/- PS-WIRE-CHK-04 and PS-WIRE-LOG-03. Resolve publication against the
   actual request and three catalog objects. This joins the two sides
   of the off-lock derivation. It leaves heads, ad hoc status transitions
   and the authenticated caller to the append-time state machine. -/
namespace Wvn.PublicationBinding
open WireCbor (Data)
open SequenceWire (Digest)
open RecordCbor (decode)
open RecordEquality (same)
open EntryMerkle (Hash)
variable {hash : Hash}

structure Source where
  submit : ByteArray
  publish : ByteArray
  header : ByteArray
  tree : ByteArray
  intent : ByteArray

structure Roots where
  revision : Digest
  tree : Digest
  intent : Digest
  deriving DecidableEq

def project : Data → Option Roots
  | .array [_,.nat 10,.array (_::r::t::i::_)] =>
    return ⟨← Digest.read r,← Digest.read t,← Digest.read i⟩
  | _ => none

def related : Data → Data → Data → Bool
  | .array [_,_,q,caller],
    .array [r,.nat 10,.array [k,v,tree,intent,pre,post,status,_,actor,sponsor,token,_,auth]],
    .array [_,owner,id,_,_,_,root,why,_,_,_,.array (a::_::s::_),_] =>
      same 32 q (.array [.nat 1,r,k,v,tree,intent,pre,post,status,token]) &&
      same 32 caller auth && same 32 r owner && same 32 k id &&
      same 32 tree root && same 32 intent why && same 32 actor a && same 32 sponsor s
  | _,_,_ => false

def valid (h : Hash) (x : Source) (d : Roots) :=
  decide (MemberInput.identify h d.revision.alg 6 x.header = some d.revision ∧
          MemberInput.identify h d.tree.alg 1 x.tree = some d.tree ∧
          MemberInput.identify h d.intent.alg 7 x.intent = some d.intent ∧
          d.tree.alg = d.revision.alg ∧ d.intent.alg = d.revision.alg)

def resolve (h : Hash) (x : Source) : Option Roots := do
  let req ← decode x.submit
  let entry ← decode x.publish
  let header ← decode x.header
  guard (CompanionRecords.submit req)
  guard (LogSchemas.inspect entry = some 10)
  let d ← project entry
  guard ((LoggedRequest.check h d.revision.alg entry).isSome)
  guard (valid h x d)
  guard (related req entry header)
  return d

theorem linked (ok : resolve hash x = some d) :
    valid hash x d = true ∧ ∃ q e a raw,
      decode x.submit = some q ∧ CompanionRecords.submit q = true ∧
      decode x.publish = some e ∧ LogSchemas.inspect e = some 10 ∧ project e = some d ∧
      LoggedRequest.check hash d.revision.alg e = some raw ∧
      decode x.header = some a ∧ related q e a = true := by
  simp [resolve,guard,Option.bind_eq_some_iff,Option.isSome_iff_exists] at ok
  obtain ⟨q,r,e,p,a,h,u,v,d,k,⟨raw,uHash⟩,t,z,rfl⟩ := ok
  exact ⟨t,q,e,a,raw,r,u,p,v,k,uHash,h,z⟩

theorem closure (ok : resolve hash x = some d) :
    MemberInput.identify hash d.revision.alg 6 x.header = some d.revision ∧
    MemberInput.identify hash d.tree.alg 1 x.tree = some d.tree ∧
    MemberInput.identify hash d.intent.alg 7 x.intent = some d.intent ∧
    d.tree.alg = d.revision.alg ∧ d.intent.alg = d.revision.alg :=
  of_decide_eq_true (linked ok).1

theorem fields
    (ok : related
      (.array [v,session,q,proof])
      (.array [r,.nat 10,.array [k,rev,tree,why,pre,post,status,packs,actor,sponsor,token,req,auth]])
      (.array [w,owner,change,prev,parents,changes,root,intent,tip,o,desc,
        .array (a::kind::s::rest),clock]) = true) :
    q = .array [.nat 1,r,k,rev,tree,why,pre,post,status,token] ∧ proof = auth ∧
    r = owner ∧ k = change ∧ tree = root ∧ why = intent ∧ actor = a ∧ sponsor = s := by
  simp only [related,Bool.and_eq_true,and_assoc] at ok
  repeat' first | exact RecordEquality.equal ok.1 | exact RecordEquality.equal ok | constructor |
    replace ok := ok.2

theorem outsideHash :
    related (.array [v,one,q,a])
      (.array [r,.nat 10,.array [k,rev,t,y,b,h,s,p,u,x,i,d,w]])
      (.array [j,o,c,g,l,m,root,why,z,n,ds,.array (actor::kind::sponsor::rest),clock]) =
    related (.array [v,two,q,a])
      (.array [r,.nat 10,.array [k,rev,t,y,b,h,s,p,u,x,i,d,w]])
      (.array [j,o,c,g,l,m,root,why,z,n,ds,.array (actor::kind::sponsor::rest),clock]) := rfl

theorem cold (ok : resolve hash x = some d) :
    ∃ e raw q digest, decode x.publish = some e ∧ LoggedRequest.parsed e = some (q,digest) ∧
      JournalCbor.encodeAt 32 q = some raw ∧ digest.alg = d.revision.alg ∧
      hash d.revision.alg (LoggedRequest.input raw) = some digest.bytes := by
  obtain ⟨_,_,e,_,raw,_,_,dec,_,_,h,_⟩ := linked ok
  obtain ⟨q,id,p,a,alg,yes⟩ := LoggedRequest.issued h
  exact ⟨e,raw,q,id,dec,p,a,alg,yes⟩

-- PS-WIRE-VEC-02. A two-field request label cannot
-- stand in for canonical SubmitReq objects, irrespective of the label.
theorem shortLabel (tag : String) :
    CompanionRecords.submit (.array [.nat 1,.text tag]) = false := by
  simp [CompanionRecords.submit, SignedRecords.fields, RecordCbor.tuple]

theorem labelRejected (raw : Source) (h : decode raw.submit = some (.array [.nat 1,.text label])) :
    resolve hash raw = none := by
  cases result : resolve hash raw with
  | none => rfl
  | some d =>
    obtain ⟨_,q,e,a,b,inQ,ok,_⟩ := linked result
    rw [h] at inQ
    cases inQ
    rw [shortLabel] at ok
    contradiction

#print axioms linked
#print axioms closure
#print axioms fields
#print axioms outsideHash
#print axioms cold
#print axioms shortLabel
#print axioms labelRejected

end Wvn.PublicationBinding
