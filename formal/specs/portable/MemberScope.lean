import CatalogAudit
import NestedNames

/- PS-WIRE-REL-01. The privacy claim here is about typed Repository
   references in the journal and all Packs selected for disclosure.
   PolicyConfig.consumers is the explicit opt-in. User data is opaque.
   Visibility of counts, lengths and repeated commitments is separate.
   Check every representation, including unused catalog members. -/
namespace Wvn.MemberScope
open WireCbor (Data)
open EntryLinks (agree signedFields inside localTarget)
open EntryMerkle (Hash)
open PackLookup (Codec Cut)
open CatalogFrame (Source)

def receipt (s a : Data) := inside s 1 (signedFields a)

def outcome (s : Data) : Data → Bool
  | .array [.nat 0,a] => receipt s a
  | .array [.nat 1,.array (_::_::_::_::_::q::_)] => localTarget s q
  | .array [.nat 2,_] => true
  | .array [.nat 3,x] => SignedRecords.tombstone x
  | _ => false

def settlement (s : Data) (a : Data) : Bool :=
  match signedFields a with
  | some [_,.array (r::_),.array [_,_,_,_,_,_,_,q,_,_],result] =>
    agree s r && localTarget s q && outcome s result
  | _ => false

def fields (repo : String) (k : Nat) (bs : ByteArray) : Bool :=
  match k with
  | 6 => (RecordCbor.decode bs).any fun x => match x with
    | .array (_::r::_) => agree (.text repo) r
    | _ => false
  | 7 | 13 => NestedNames.member repo k bs
  | 8 => (RecordCbor.decode bs).any (settlement (.text repo))
  | 9 => (RecordCbor.decode bs).any (receipt (.text repo))
  | _ => decide (k ∈ [1,2,3,4,5,10,11,12,14,15,16])

def owned (hash : Hash) (codec : Codec) (repo : String) (ps : Cut) :=
  ps.all fun p => p.entries.all fun e =>
    (CatalogAudit.record hash codec ps p e).any (fields repo e.row.kind)

def verify (h : Hash) (c : Codec) (repo : String) (inputs : List Source) : Option Cut := do
  let ps ← CatalogAudit.verify h c repo inputs
  guard (owned h c repo ps)
  return ps

variable {h : Hash} {c : Codec} {ps : Cut} {inputs : List Source}

theorem directory (ok : verify h c r inputs = some ps) :
    CatalogAudit.verify h c r inputs = some ps ∧ owned h c r ps = true := by
  simpa [verify,guard,Option.bind_eq_some_iff] using ok

theorem allCopies (ok : verify h c r inputs = some ps)
    (pm : p ∈ ps) (em : e ∈ p.entries) :
    p.repo = r ∧ ∃ bytes, CatalogAudit.record h c ps p e = some bytes ∧
      fields r e.row.kind bytes = true := by
  obtain ⟨checked,good⟩ := directory ok
  refine ⟨(CatalogAudit.allMembers checked pm em).1,?_⟩
  simpa only [Option.any_eq_true] using List.all_eq_true.mp (List.all_eq_true.mp good p pm) e em

theorem rev (ok : fields repo 6 bs = true)
    (read : RecordCbor.decode bs = some (.array (v::r::fs))) : r = .text repo := by
  simp only [fields,read,Option.any_some] at ok
  exact (EntryLinks.sameLabel ok).symm

theorem assertion (ok : receipt s a = true) :
    ∃ xs, signedFields a = some xs ∧ xs[1]? = some s :=
  EntryLinks.signedLabel ok

theorem signedOrigin (ok : settlement s a = true)
    (read : signedFields a = some [v,.array (r::o),.array [a1,b,c1,d,e,f,g,q,i,u],result]) :
    s = r ∧ localTarget s q = true ∧ outcome s result = true := by
  simp only [settlement,read,Bool.and_eq_true] at ok
  exact ⟨EntryLinks.sameLabel ok.1.1,ok.1.2,ok.2⟩

theorem target (ok : localTarget s (.array (q::rest)) = true) : s = q :=
  EntryLinks.sameLabel ok

theorem failed (ok : outcome s (.array [.nat 1,.array (a::b::c1::d::e::.array (r::xs)::rest)]) =
    true) : s = r :=
  EntryLinks.sameLabel ok

theorem passed (ok : outcome s (.array [.nat 0,v]) = true) :
    ∃ xs, signedFields v = some xs ∧ xs[1]? = some s :=
  assertion ok

theorem signedClaim (ok : verify h c r inputs = some ps) (m : p ∈ ps) (k : e ∈ p.entries)
    (kind : e.row.kind = 9) :
    ∃ bs v xs, CatalogAudit.record h c ps p e = some bs ∧
      RecordCbor.decode bs = some v ∧ signedFields v = some xs ∧ xs[1]? = some (.text r) := by
  obtain ⟨_,bs,read,fieldsOk⟩ := allCopies ok m k
  rw [kind] at fieldsOk
  simp only [fields,Option.any_eq_true] at fieldsOk
  obtain ⟨v,parse,yes⟩ := fieldsOk
  obtain ⟨xs,wire,owner⟩ := assertion yes
  exact ⟨bs,v,xs,read,parse,wire,owner⟩

#print axioms directory
#print axioms allCopies
#print axioms rev
#print axioms assertion
#print axioms signedOrigin
#print axioms target
#print axioms failed
#print axioms passed
#print axioms signedClaim

end Wvn.MemberScope
