import PayloadWire
/- sharded WIRE-PACK-01 vs sharded MUT-READ-01.
   RFC 8878 §§3.1.1.1.1–3.1.1.1.4
   https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.1.4
   A two-bit flag selects a width. Requesting emission of a content size
   in an encoder API has a different meaning. Body consumption, checksum,
   dictionary identity and decompression must also be verified. -/
namespace Wvn.ZstdHeader

def width (flag : Nat) (single : Bool) :=
  match flag with
  | 0 => if single then 1 else 0
  | 1 => 2
  | 2 => 4
  | _ => 8

def size (flag : Nat) (single : Bool) (value : Nat) : Option Nat := do
  guard (flag < 4 ∧ width flag single > 0 ∧ value < 256^(width flag single))
  return if flag = 1 then 256+value else value

theorem twoBytes : size 1 single v = some n ↔ v < 65536 ∧ 256+v = n := by
  simp [size,width,guard,Option.bind_eq_some_iff]

theorem range : (∃ v, size 1 single v = some n) ↔ 256 ≤ n ∧ n ≤ 65791 := by
  simp only [twoBytes]
  constructor
  · rintro ⟨v,h,rfl⟩
    omega
  · intro h
    exact ⟨n-256,by omega,by omega⟩

theorem absent (v : Nat) : size 0 false v = none := by simp [size,width,guard]

theorem present (n : Nat) (cap : n ≤ 52428800) :
    size 2 false n = some n := by simp [size,width,guard,Option.bind_eq_some_iff]; omega

def mixed (n : Nat) := n ≤ 64 ∨ ∃ single v, size 1 single v = some n

theorem impossible : ¬mixed 88 ∧ ¬mixed 65792 ∧ ¬mixed 52428800 := by
  simp [mixed,range]

theorem classified : mixed n ↔ n ≤ 64 ∨ 256 ≤ n ∧ n ≤ 65791 := by
  simp [mixed,range]

def le : List UInt8 → Nat
  | [] => 0
  | x::xs => x.toNat+256*le xs

def windowBytes (w : UInt8) :=
  let base := 2^(10+w.toNat/8)
  base + (base/8)*(w.toNat%8)

def dictionaryWidth (f : Nat) := if f%4 = 3 then 4 else f%4

structure Fields where
  flag : Nat
  single : Bool
  word : Nat
  plain : Nat
  window : Nat
  dictionary : Nat
  checksum : Bool
  consumed : Nat

def parse (raw : List UInt8) : Option Fields := do
  let 40::181::47::253::desc::rest := raw | none
  let f := desc.toNat
  guard (!f.testBit 3)
  let single := f.testBit 5
  let flag := f/64
  let off := if single then 0 else 1
  let d := dictionaryWidth f
  let k := width flag single
  guard (off+d+k+3 ≤ rest.length)
  let word := le ((rest.drop (off+d)).take k)
  let plain ← size flag single word
  let w := if single then plain else windowBytes (rest.headD 0)
  return ⟨flag,single,word,plain,w,le ((rest.drop off).take d),f.testBit 2,5+off+d+k⟩

theorem decoded (ok : parse raw = some x) :
    size x.flag x.single x.word = some x.plain ∧ x.consumed + 3 ≤ raw.length ∧
    (x.single = true → x.window = x.plain) := by
  unfold parse at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,bound,plain,checked,rfl⟩ := ok
    refine ⟨checked,?_,?_⟩
    · simp only [List.length_cons]
      omega
    · intro yes
      simp only at yes
      simp [yes]
  · contradiction

def beforeDecode (row : IndexBounds.Record) (x : Fields) :=
  decide (x.window ≤ 8388608 ∧ x.plain = row.plain ∧ x.plain ≤ PackFormat.limit row.kind)

theorem literal (parsed : parse raw = some x) (ok : beforeDecode row x = true)
    (one : x.flag = 1) : 256 ≤ row.plain ∧ row.plain ≤ 65791 := by
  have h := (decoded parsed).1
  have n := (of_decide_eq_true ok).2.1
  rw [n,one] at h
  exact (range (single := x.single)).mp ⟨x.word,h⟩

theorem tooBig (parsed : parse raw = some x) (ok : beforeDecode row x = true)
    (large : 8388608 < row.plain) : x.single = false := by
  have checks := of_decide_eq_true ok
  apply Bool.eq_false_iff.mpr
  intro single
  have h := (decoded parsed).2.2 single
  omega

def accepted (row : IndexBounds.Record) (e : PayloadWire.Envelope) (z : PayloadWire.Decoded) :=
  (parse (e.contents.map (fun x => x.val.toUInt8))).any fun h =>
    beforeDecode row h && decide (h.window = z.window) && PayloadWire.decodedOK row e z

theorem bounded (ok : accepted r frame z = true) :
    z.window ≤ 8388608 ∧ z.plain.length = r.plain ∧ z.contentSize = r.plain ∧
    z.frames = 1 ∧ z.consumed = frame.contents.length ∧ r.plain ≤ PackFormat.limit r.kind := by
  unfold accepted at ok
  cases h : parse (frame.contents.map (fun x => x.val.toUInt8)) with
  | none => rw [h] at ok; contradiction
  | some hdr =>
    simp only [h,Option.any_some,Bool.and_eq_true] at ok
    have checks := of_decide_eq_true ok.1.1
    have body := PayloadWire.zstdBound ok.2
    exact ⟨body.1,body.2.1,body.2.2.1,body.2.2.2.1,body.2.2.2.2,by omega⟩

#print axioms twoBytes
#print axioms range
#print axioms absent
#print axioms present
#print axioms impossible
#print axioms classified
#print axioms decoded
#print axioms literal
#print axioms tooBig
#print axioms bounded
end Wvn.ZstdHeader
