import WireCbor
/- sharded CORE-02. The protocol works on whole records. The test transport
   has an independent frame size and permits negative test arguments.
   Major type 1 is forbidden for all protocol records. -/
namespace Wvn.ProtocolCbor
open WireCbor

def allowed : Nat → Data → Bool
  | 0,_ => false
  | _+1,.nat n => decide (n < 2^64)
  | _+1,.neg _ => false
  | _+1,.bytes bs => decide (bs.size ≤ maxBlob)
  | _+1,.text s => decide (s.toUTF8.size ≤ maxText)
  | _+1,.null | _+1,.flag _ => true
  | k+1,.array xs => decide (xs.length ≤ maxArray) && xs.all (allowed k)
  | k+1,.map xs => decide (xs.length ≤ maxArray) &&
      xs.all (fun e => allowed k e.1 && allowed k e.2)

def read (raw : ByteArray) : Option Data := do
  let (value,s) ← (parseAt 16).run ⟨raw,0⟩
  guard (s.pos = raw.size ∧ allowed 16 value = true)
  let encoded ← encodeAt 16 value
  guard (encoded.data = raw.data)
  return value

def Canonical (raw : ByteArray) (x : Data) :=
  (∃ pos, (parseAt 16).run ⟨raw,0⟩ = some (x,pos) ∧ pos.pos = raw.size) ∧
  allowed 16 x = true ∧ encodeAt 16 x = some raw

theorem exact : read raw = some x ↔ Canonical raw x := by
  constructor
  · intro ok
    simp only [read,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨a,pos⟩,parsed,_,bound,b,emit,_,same,result⟩ := ok
    have checked : pos.pos = raw.size ∧ allowed 16 a = true := by split at bound <;> simp_all
    have eq : b = raw := by apply ByteArray.ext; split at same <;> simp_all
    cases Option.some.inj result
    exact ⟨⟨pos,parsed,checked.1⟩,checked.2,eq ▸ emit⟩
  · rintro ⟨⟨pos,parsed,full⟩,within,emit⟩
    simp [read,parsed,full,within,emit,guard]

theorem uniqueBytes (left : read raw = some v) (right : read other = some v) : raw = other :=
  Option.some.inj ((exact.mp left).2.2.symm.trans (exact.mp right).2.2)

theorem noNegative : read raw ≠ some (.neg n) := by
  intro ok
  have within := (exact.mp ok).2.1
  simp [allowed] at within

theorem arrayLimit (ok : read raw = some (.array xs)) :
    xs.length ≤ maxArray ∧ ∀ x ∈ xs, allowed 15 x = true := by
  simpa [allowed] using (exact.mp ok).2.1

theorem orderedMap (ok : read raw = some (.map xs)) :
    ∃ items, xs.mapM (fun (k,v) => do return (← encodeAt 15 k,← encodeAt 15 v)) = some items ∧
      ordered items ∧ (items.map fun p => p.1.toList).Nodup := by
  have encoded := (exact.mp ok).2.2
  rw [encodeAt] at encoded
  obtain ⟨items,entries,valid⟩ := Option.bind_eq_some_iff.mp encoded
  exact ⟨items,entries,(mapExact valid).2.1,distinct valid⟩

theorem excludesTrailing (atEnd : (parseAt 16).run ⟨raw,0⟩ = some (v,pos))
    (extra : pos.pos ≠ raw.size) : read raw = none := by
  cases h : read raw with
  | none => rfl
  | some x =>
    obtain ⟨p,hit,done⟩ := (exact.mp h).1
    rw [atEnd] at hit
    cases Option.some.inj hit
    exact False.elim (extra done)

#print axioms exact
#print axioms uniqueBytes
#print axioms noNegative
#print axioms arrayLimit
#print axioms orderedMap
#print axioms excludesTrailing
end Wvn.ProtocolCbor
