import CoreDirectory
import CoreEnvelope
import PackRecognition

/- PS-WIRE-PACK-02. Decode columns first, check against the unique
   directory serialization and then authenticate exact stored intervals.
   The footer checksum must equal the authenticated CatalogedPackMeta value
   as well as the supplied primitive over all bytes before the footer. -/
namespace Wvn.CoreReader
open PackBytes (Bytes split splitExact readLE putLE putLength roundTrip)
open CorePack (Footer Row rowFields rowAt valid)
open CoreDirectory (Entry directory validate)
open PackRecognition (vector vectorRound)

def one (raw : Bytes) : Option Row := do
  let some [off,len,plain,kind] := split [8,4,4,1] raw | none
  return ⟨readLE off,readLE len,readLE plain,readLE kind⟩

theorem rowRound (shape : valid f size = true) (check : rowAt f r = true) :
    one (rowFields r).flatten = some r := by
  have chunks : split [8,4,4,1] (rowFields r).flatten = some (rowFields r) :=
    (splitExact _ _ _).mpr ⟨by simp [rowFields,putLength],rfl⟩
  have kind : 1 ≤ r.kind ∧ r.kind ≤ 16 := by
    apply CorePack.partition.mp
    have code := (Bool.and_eq_true_iff.mp check).1
    have h := of_decide_eq_true shape
    have eq : f.category = 1 ∨ f.category = 2 := by omega
    rcases eq with e | e <;> rw [e] at code
    · exact .inl code
    · exact .inr code
  have sizeCap := CorePack.total shape
  have limits := CorePack.rowRead check
  rw [one,chunks]
  simp only [rowFields]
  rw [roundTrip (show r.offset < 256^8 by omega),
    roundTrip (show r.compressed < 256^4 by omega),
    roundTrip (show r.plain < 256^4 by omega),
    roundTrip (show r.kind < 256 by omega)]
  rfl

def columns (f : Footer) (table : Bytes) : Option (List Entry) := do
  let width := RecordCbor.hashWidth f.alg
  let idsEnd := width*f.count
  let body := table.drop 1024
  let ids ← vector width f.count some (body.take idsEnd)
  let rows ← vector 17 f.count one (body.drop idsEnd)
  return List.zipWith Entry.mk ids rows

theorem zip (entries : List Entry) :
    List.zipWith Entry.mk (entries.map Entry.id) (entries.map Entry.row) = entries := by
  induction entries <;> simp [*]

theorem columnRound (shape : valid f size = true) (ok : validate f es table = true) :
    columns f table = some es := by
  simp only [validate,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  have all := ok.1.1.1.2
  have keyWidths : ∀ i ∈ es.map Entry.id, i.length = RecordCbor.hashWidth f.alg := by
    intro i hi
    obtain ⟨x,p,rfl⟩ := List.mem_map.mp hi
    exact (all _ p).1
  have ids := vectorRound id some _ (es.map Entry.id) keyWidths (by simp)
  have sizeIds : (es.map Entry.id).flatten.length = RecordCbor.hashWidth f.alg * f.count := by
    have h := (PackRecognition.entries id some _ (es.map Entry.id) keyWidths (by simp)).1
    simpa [List.length_flatten,ok.1.1.1.1,Nat.mul_comm] using congrArg List.sum h
  have rows := vectorRound (fun r => (rowFields r).flatten) one 17 (es.map Entry.row)
    (fun r _ => CorePack.rowSize r) (by
      intro r m
      obtain ⟨x,p,rfl⟩ := List.mem_map.mp m
      exact rowRound shape (all _ p).2)
  simp only [List.length_map,ok.1.1.1.1,List.map_id] at ids rows
  rw [←ok.2]
  unfold columns directory
  simp only [List.append_assoc]
  have drop : ∀ after : Bytes, ((CoreDirectory.counts (es.map Entry.id)).flatten ++ after).drop 1024 = after :=
    fun after => by simpa only [CoreDirectory.fanoutSize] using
      List.drop_left (l₁ := (CoreDirectory.counts (es.map Entry.id)).flatten) (l₂ := after)
  simp only [drop,←sizeIds,List.take_left,List.drop_left,ids]
  simp only [List.map_map,Function.comp_def] at rows
  rw [rows]
  simp

def read (size : Nat) (footer table : Bytes) : Option (Footer × List Entry) := do
  let f ← CorePack.parse footer size
  let es ← columns f table
  guard (validate f es table)
  return (f,es)

theorem readIff : read size raw table = some (f,es) ↔
    valid f size = true ∧ (CorePack.fields f).flatten = raw ∧ validate f es table = true := by
  constructor
  · intro h
    simp [read,guard,bind,pure,failure,Option.bind_eq_some_iff] at h
    obtain ⟨_,ok,_,_,checked,rfl,rfl⟩ := h
    exact ⟨(CorePack.parseIff.mp ok).1,(CorePack.parseIff.mp ok).2,checked⟩
  · rintro ⟨shape,h,checked⟩
    have parsed := CorePack.parseIff.mpr ⟨shape,h⟩
    simp [read,guard,parsed,columnRound shape checked,checked]

abbrev Hash := Bytes → Bytes

def inspect (d : Hash) (expected raw : Bytes) : Option (Footer × List Entry) := do
  let size := raw.length
  guard (64 ≤ size)
  let f ← CorePack.parse (raw.drop (size-64)) size
  let body := raw.take (size-64)
  guard (f.checksum = expected ∧ d body = expected)
  let table := body.drop f.offset
  let es ← columns f table
  guard (validate f es table)
  return (f,es)

theorem integrity (ok : inspect d expected raw = some (f,es)) :
    f.checksum = expected ∧ d (raw.take (raw.length-64)) = expected ∧
    valid f raw.length = true ∧
    validate f es ((raw.take (raw.length-64)).drop f.offset) = true := by
  simp [inspect,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,foot,⟨a,b⟩,_,_,table,rfl,rfl⟩ := ok
  exact ⟨a,b,(CorePack.parseIff.mp foot).1,table⟩

#print axioms rowRound
#print axioms zip
#print axioms columnRound
#print axioms readIff
#print axioms integrity

end Wvn.CoreReader
