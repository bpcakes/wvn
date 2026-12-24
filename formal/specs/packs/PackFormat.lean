import CatalogAudit

/- Parser / emitter agreement, exact lookup and the byte committed
   by the catalog for any legal payload, directory order and ID width.
   An external compressor supplies a valid single stream if it is used. -/
namespace Wvn.PackFormat
open CorePack (Footer Row rowAt valid)
open CoreDirectory (Entry directory validate lookup)
open CoreEnvelope (parse zipped)
open RecordCbor (hashWidth)
open PackBytes (Bytes)

variable {payload : Bytes} {hash : CoreReader.Hash}

def emit (f : Footer) (es : List Entry) (payload : Bytes) :=
  payload ++ directory es ++ (CorePack.fields f).flatten

theorem suffixSize (ok : valid f size = true) : (CorePack.fields f).flatten.length = 64 := by
  rw [List.length_flatten,CorePack.widthsExact ok]
  rfl

theorem dimension (ok : valid f size = true) (check : validate f es (directory es) = true)
    (len : payload.length = f.offset) :
    (payload ++ directory es).length = size-64 ∧ (emit f es payload).length = size := by
  have known := of_decide_eq_true ok
  simp only [emit,List.length_append,len,suffixSize ok,CoreDirectory.directorySize check]
  omega

theorem roundTrip (ok : valid f size = true) (check : validate f es (directory es) = true)
    (len : payload.length = f.offset) (sum : hash (payload ++ directory es) = f.checksum) :
    CoreReader.inspect hash f.checksum (emit f es payload) = some (f,es) := by
  have le : 64 ≤ size := by have := CorePack.total ok; omega
  obtain ⟨header,sizeOK⟩ := dimension ok check len
  have parse : CorePack.parse (CorePack.fields f).flatten size = some f :=
    CorePack.parseIff.mpr ⟨ok,rfl⟩
  have a : (emit f es payload).drop (size-64) = (CorePack.fields f).flatten := List.drop_left' header
  have b : (emit f es payload).take (size-64) = payload ++ directory es := List.take_left' header
  simp [CoreReader.inspect,sizeOK,a,b,parse,le,sum,guard,List.drop_left' len,
        CoreReader.columnRound ok check,check]

theorem found (ok : validate f es table = true) (p : e ∈ es) :
    lookup f es f.alg e.id e.row.kind = some e := by
  cases h : lookup f es f.alg e.id e.row.kind with
  | none =>
    simp [lookup,List.find?_eq_none] at h
    exact False.elim (h e p rfl rfl)
  | some value =>
    obtain ⟨_,m,equal,_⟩ := CoreDirectory.role h
    exact congrArg some (CoreDirectory.uniqueEntry (CoreDirectory.strictIds ok).2 m p equal)

theorem readAny {hash : EntryMerkle.Hash} {codec : PackLookup.Codec}
    (audit : CatalogAudit.verify hash codec repo inputs = some ps) (pIn : p ∈ ps)
    (eIn : e ∈ p.entries) :
    ∃ env, CatalogFrame.read p (CatalogAudit.key p e) e.row.kind = some (e,env) := by
  obtain ⟨loaded,_,_,proof⟩ := CatalogAudit.checked audit
  obtain ⟨_,_,src⟩ := PackLookup.loaded loaded pIn
  obtain ⟨_,_,_,_,raw,_⟩ := CatalogFrame.inspected src
  have checked := (CoreReader.integrity raw).2.2.2
  obtain ⟨_,ok⟩ := proof p pIn e eIn
  simp [CatalogAudit.record,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨env,shape,_⟩ := ok
  have alg : (CatalogAudit.key p e).alg = p.footer.alg := rfl
  exact ⟨env,by simp [CatalogFrame.read,alg,CatalogAudit.exactId,found checked eIn,shape]⟩

variable {kind : UInt8} {body dict : List UInt8}

theorem raw (ok : rowAt f r = true) (k : kind.toNat = r.kind)
    (n : body.length = r.plain) (size : body.length + 3 = r.compressed) :
    parse f r (1::0::kind::body) = some ⟨0,none,body⟩ := by
  simp [parse,ok,k,n,←size,guard]

theorem stream (ok : rowAt f r = true) (k : kind.toNat = r.kind) (other : r.kind ≠ 5)
    (large : 64 < r.plain) (shrunk : body.length < r.plain)
    (size : body.length + 3 = r.compressed) (frame : zipped r.plain body = true) :
    parse f r (1::1::kind::body) = some ⟨1,none,body⟩ := by
  simp [parse,ok,k,other,large,shrunk,frame,←size,guard]

theorem withDictionary (ok : rowAt f r = true) (k : kind.toNat = r.kind) (other : r.kind ≠ 5)
    (large : 64 < r.plain) (shrunk : dict.length + body.length < r.plain)
    (size : dict.length + body.length + 3 = r.compressed) (frame : zipped r.plain body = true)
    (pos : 0 < dict.length) (more : 0 < body.length) (width : dict.length = hashWidth f.alg) :
    parse f r (1::3::kind::(dict ++ body)) = some ⟨3,some dict,body⟩ := by
  simp [parse,ok,k,other,large,shrunk,frame,←size,guard,←width,pos,more]

#print axioms suffixSize
#print axioms dimension
#print axioms roundTrip
#print axioms found
#print axioms readAny
#print axioms raw
#print axioms stream
#print axioms withDictionary

end Wvn.PackFormat
