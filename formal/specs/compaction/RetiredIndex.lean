import ArchiveDirectory
import RecordEquality
import LogSchemas

/- PS-WIRE-TOK-02 and PS-CORE-05. At retirement the writer holds an
   ordered list of inspected Packs. Match all five fields of each reference.
   After that comparison the directory can be used without the retired
   payloads. The signed log authenticates the bytes at the later cut. -/
namespace Wvn.RetiredIndex
open WireCbor (Data)
open CatalogFrame (Pack Source)
open ArchiveDirectory (Label Listing extract capture Slot authentic)
open CatalogAudit (verify key)
open EntryMerkle (Hash)
open PackLookup (Codec)
open RecordEquality (same equal)

def body (p : Pack) :=
  Data.array [.text p.repo,.text p.key,.nat p.footer.category,.nat p.footer.alg,
    p.wid.wire]

def check (p : Pack) (x : Data) :=
  LogSchemas.retiredRef x && same 32 x (body p)

def inspect (h : Hash) (c : Codec) (repo : String)
    (inputs : List Source) (raw : ByteArray) : Option (List Listing) := do
  let ps ← verify h c repo inputs
  let .array xs ← RecordCbor.decode raw | none
  guard (1 ≤ xs.length ∧ xs.length ≤ 256 ∧ ps.length = xs.length)
  guard ((ps.zip xs).all (fun t => check t.1 t.2))
  return capture ps

theorem certified (ok : check p x = true) :
    x = body p ∧ LogSchemas.retiredRef (body p) = true := by
  obtain ⟨wf,eq⟩ := Bool.and_eq_true_iff.mp ok
  cases equal eq
  exact ⟨rfl,wf⟩

theorem exactPairs {ps : List Pack} {xs : List Data}
    (ok : (ps.zip xs).all (fun t => check t.1 t.2) = true)
    (sizes : ps.length = xs.length) :
    xs = ps.map body ∧ ∀ x ∈ xs, LogSchemas.retiredRef x = true := by
  induction ps generalizing xs with
  | nil => cases xs <;> simp_all
  | cons p ps ih =>
    cases xs with
    | nil => simp at sizes
    | cons x xs =>
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at ok
      obtain ⟨eq,h⟩ := certified ok.1
      obtain ⟨sameTail,all⟩ := ih ok.2 (by simpa using sizes)
      refine ⟨by rw [eq,sameTail]; rfl,?_⟩
      intro q mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact eq.symm ▸ h
      · exact all q m

variable {h : Hash} {c : Codec}

theorem verified (ok : inspect h c repo inputs raw = some directory) :
    ∃ ps, verify h c repo inputs = some ps ∧
      RecordCbor.decode raw = some (.array (ps.map body)) ∧
      directory = capture ps ∧ 1 ≤ ps.length ∧ ps.length ≤ 256 := by
  simp [inspect,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨ps,pass,ds,decode,result⟩ := ok
  split at result
  · simp [Option.bind_eq_some_iff] at result
    obtain ⟨⟨lo,hi,count⟩,checks,rfl⟩ := result
    have eq := (exactPairs (List.all_eq_true.mpr (fun x mem => checks x.1 x.2 mem)) count).1
    rw [eq] at decode
    exact ⟨_,pass,decode,rfl,by omega,by omega⟩
  · contradiction

theorem labelIff (ok : inspect h c repo inputs raw = some directory)
    (admission : verify h c repo inputs = some ps) :
    ArchiveDirectory.contains directory (d,k) = true ↔
      (PackLookup.member h c ps d k).isSome = true := by
  obtain ⟨_,pass,_,eq,_⟩ := verified ok
  cases Option.some.inj (pass.symm.trans admission)
  rw [eq,ArchiveDirectory.resolves admission]

theorem payloadFree (ok : inspect h c repo inputs raw = some directory)
    (mem : item ∈ directory) :
    ∃ ps p, verify h c repo inputs = some ps ∧ p ∈ ps ∧
      item.repo = p.repo ∧ item.address = p.key ∧
      item.entries = p.entries.map (fun e => (key p e,e.row.kind)) := by
  obtain ⟨ps,pass,_,eq,_⟩ := verified ok
  rw [eq] at mem
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp mem
  exact ⟨_,_,pass,m,rfl,rfl,rfl⟩

#print axioms certified
#print axioms exactPairs
#print axioms verified
#print axioms labelIff
#print axioms payloadFree

end Wvn.RetiredIndex
