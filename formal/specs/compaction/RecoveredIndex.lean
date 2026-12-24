import RetiredIndex

/- PS-CORE-05, PS-WIRE-PACK-02. The cold input is one archived
   CatalogedPackMeta, one RetiredPackRef and the bytes resolved under
   (widx_digest, 16) in the same Repository. No old payload is required. -/
namespace Wvn.RecoveredIndex
open WireCbor (Data)
open CorePack (Footer)
open CatalogFrame (octets Pack table)
open ArchiveDirectory (Listing extract)
open EntryMerkle (Hash)
open SequenceWire (Digest)

structure Origin where
  repo : String
  address : String
  size : Nat
  wid : Digest
  footer : Footer
  deriving DecidableEq

def Origin.reference (o : Origin) := Data.array
  [.text o.repo,.text o.address,.nat o.footer.category,.nat o.footer.alg,o.wid.wire]

def parse : Data → Option Origin
  | .array [.text key,.text repo,.array [.nat 1,.bytes checksum],wid,
      .nat cat,.nat alg,.nat n,.nat count,.nat off,.nat len] => do
    return ⟨repo,key,n,← Digest.read wid,⟨cat,alg,count,off,len,octets checksum⟩⟩
  | _ => none

def issued (p : Pack) : Origin := ⟨p.repo,p.key,p.raw.size,p.wid,p.footer⟩

def listing (o : Origin) (es : List CoreDirectory.Entry) : Listing :=
  ⟨o.repo,o.address,o.wid,es.map (fun e =>
    (⟨o.footer.alg,⟨(e.id.map UInt8.ofFin).toArray⟩⟩,e.row.kind))⟩

def restore (hash : Hash) (o : Origin) (raw : ByteArray) : Option Listing := do
  guard (CorePack.valid o.footer o.size)
  guard (MemberInput.identify hash o.footer.alg 16 raw = some o.wid)
  let es ← CoreReader.columns o.footer (octets raw)
  guard (CoreDirectory.validate o.footer es (octets raw))
  return listing o es

def read (hash : Hash) (repo : String) (m ref : Data) (raw : ByteArray) : Option Listing := do
  guard (SignedRecords.packMeta m && LogSchemas.retiredRef ref)
  let o ← parse m
  guard (o.repo = repo ∧ RecordEquality.same 32 ref o.reference = true)
  restore hash o raw

variable {hash : Hash}

theorem header (h : CatalogFrame.inspect hash repo src = some p) :
    ∃ sum, parse (CatalogFrame.canonical p.repo p.key sum p.wid p.footer p.raw.size) =
      some (issued p) := by
  obtain ⟨_,_,_,sum,_,_,ok,_⟩ := CatalogFrame.bound h
  refine ⟨sum,?_⟩
  simp [CatalogFrame.canonical,parse,Digest.read,Digest.wire,issued,←ok]

theorem projected (h : CatalogFrame.inspect hash repo src = some p) :
    restore hash (issued p) (table p.raw p.footer) = some (extract p) := by
  have shape := (CatalogFrame.bound h).2.1
  obtain ⟨valid,input,_⟩ := CatalogFrame.directoryBound h
  have cols := CoreReader.columnRound shape valid
  simp [restore,issued,guard,shape,input,cols,valid]
  rfl

theorem verified (h : read hash repo m ref raw = some xs) :
    ∃ o, parse m = some o ∧ o.repo = repo ∧ ref = o.reference ∧ restore hash o raw = some xs := by
  simp only [read,guard,bind,pure,failure,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,o,formed,_,eq,rest⟩ := h
  split at eq
  · rename_i both
    exact ⟨o,formed,both.1,RecordEquality.equal both.2,rest⟩
  · contradiction

theorem certified (h : restore hash o raw = some xs) :
    xs.repo = o.repo ∧ xs.address = o.address ∧ xs.wid = o.wid ∧
    MemberInput.identify hash o.footer.alg 16 raw = some o.wid ∧
    ∃ es, xs = listing o es ∧ CoreDirectory.validate o.footer es (octets raw) = true ∧
      CoreReader.columns o.footer (octets raw) = some es := by
  simp [restore,guard,Option.bind_eq_some_iff] at h
  obtain ⟨_,digest,es,cols,ok,rfl⟩ := h
  exact ⟨rfl,rfl,rfl,digest,es,rfl,ok,cols⟩

theorem layout (ok : restore hash o raw = some xs) :
    o.size = o.footer.offset + raw.size + 64 ∧ o.footer.index = raw.size ∧
    ∃ es, CoreDirectory.validate o.footer es (octets raw) = true ∧
      (CoreDirectory.arranged es |>.map CorePack.Row.compressed).sum = o.footer.offset ∧
      es.length = o.footer.count := by
  obtain ⟨_,_,_,_,es,_,good,_⟩ := certified ok
  have shape : CorePack.valid o.footer o.size = true := by
    simp [restore,guard,Option.bind_eq_some_iff] at ok
    exact ok.1
  have total := CorePack.total shape
  have len := CoreDirectory.directorySize good
  rw [CatalogFrame.size] at len
  have cov := CoreDirectory.exactCover (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp good).1).2
  have count := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).1).1).1
  simp only [CorePack.valid,decide_eq_true_eq] at shape
  exact ⟨by omega,by omega,es,good,by omega,eq_of_beq count⟩

-- The content-addressed store contract is local to this one
-- authenticated member. The digest primitive is an external interface.
def Authentic (hash : Hash) (p : Pack) :=
  ∀ raw, MemberInput.identify hash p.footer.alg 16 raw = some p.wid →
    raw = table p.raw p.footer

theorem historical (ok : CatalogFrame.inspect hash repo src = some p)
    (authenticated : Authentic hash p)
    (cold : restore hash (issued p) raw = some xs) : xs = extract p := by
  have same := authenticated raw (certified cold).2.2.2.1
  rw [same,projected ok] at cold
  exact (Option.some.inj cold).symm

theorem roleAtCut (ok : CatalogFrame.inspect hash repo src = some p)
    (authenticated : Authentic hash p)
    (cold : restore hash (issued p) raw = some xs) :
    (d,k) ∈ xs.entries ↔ (d,k) ∈ (extract p).entries := by
  rw [historical ok authenticated cold]

#print axioms header
#print axioms projected
#print axioms verified
#print axioms certified
#print axioms layout
#print axioms historical
#print axioms roleAtCut

end Wvn.RecoveredIndex
