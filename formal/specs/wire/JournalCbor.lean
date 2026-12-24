import WireCbor

/- PS-CORE-02. Protocol input is a complete stored record. Reuse
   primitive CBOR parsing, strict map ordering and UTF-8 recognition.
   Apply the transport's frame bound only at the oracle boundary.
   The consuming schema checks the type-specific byte string lengths. -/
namespace Wvn.JournalCbor
open WireCbor (Data maxArray maxText emitMap utf8)
open OracleCbor (lead takeBytes unsigned argument Read)

-- Binary .widx directories have no representation as large CBOR arrays.
def defaults : Nat → Data → Bool
  | 0,_ => false
  | k+1,.array xs => decide (xs.length ≤ maxArray) && xs.all (defaults k)
  | k+1,.map xs => decide (xs.length ≤ maxArray) && xs.all (fun (x,y) => defaults k x && defaults k y)
  | _+1,_ => true

theorem defaultCap (ok : defaults (k+1) (.array xs) = true) : xs.length ≤ 65536 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

def encodeAt : Nat → Data → Option ByteArray
  | 0,_ => none
  | _+1,.neg _ => none
  | _+1,.bytes bs => if bs.size < 2^64 then some (lead 2 bs.size ++ bs) else none
  | k+1,.array xs => do
    guard (xs.length ≤ maxArray)
    let blocks ← xs.mapM (encodeAt k)
    return blocks.foldl (· ++ ·) (lead 4 xs.length)
  | k+1,.map xs => do
    let items ← xs.mapM (fun (a,b) => do return (← encodeAt k a,← encodeAt k b))
    emitMap items
  | _+1,x => WireCbor.encodeAt 1 x

def parseAt : Nat → Read Data
  | 0 => failure
  | k+1 => do
    let tok := unsigned (← takeBytes 1)
    if tok = 244 then return .flag false
    if tok = 245 then return .flag true
    if tok = 246 then return .null
    let n ← argument (tok%32)
    match tok/32 with
    | 0 => return .nat n
    | 2 => return .bytes (← takeBytes n)
    | 3 =>
      guard (n ≤ maxText)
      let some s := utf8 (← takeBytes n) | failure
      return .text s
    | 4 =>
      guard (n ≤ maxArray)
      return .array (← (List.range n).mapM fun _ => parseAt k)
    | 5 =>
      guard (n ≤ maxArray)
      return .map (← (List.range n).mapM fun _ => do return (← parseAt k,← parseAt k))
    | _ => failure

def decode (depth : Nat) (raw : ByteArray) : Option Data := do
  let (value,s) ← (parseAt depth).run ⟨raw,0⟩
  guard (s.pos = raw.size)
  let encoded ← encodeAt depth value
  guard (encoded.data = raw.data)
  return value

theorem canonical : decode d raw = some x ↔
    encodeAt d x = some raw ∧
    ∃ last, (parseAt d).run ⟨raw,0⟩ = some (x,last) ∧ last.pos = raw.size := by
  constructor
  · intro ok
    simp [decode,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨value,last,h,done,bs,enc,same,rfl⟩ := ok
    exact ⟨(ByteArray.ext same : bs = raw) ▸ enc,last,h,done⟩
  · rintro ⟨h,last,read,done⟩
    simp [decode,read,done,h,guard]

theorem unique (p : decode d a = some x) (q : decode d b = some x) : a = b :=
  Option.some.inj ((canonical.mp p).1.symm.trans (canonical.mp q).1)

theorem order (ok : encodeAt (k+1) (.map xs) = some raw) :
    ∃ items, (xs.mapM (fun (a,b) => do return (← encodeAt k a,← encodeAt k b))) = some items ∧
      items.length ≤ 65536 ∧ WireCbor.ordered items ∧ (items.map (fun p => p.1.toList)).Nodup := by
  simp only [encodeAt,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨blocks,enc,test⟩ := ok
  obtain ⟨n,ord,_⟩ := WireCbor.mapExact test
  exact ⟨blocks,enc,n,ord,WireCbor.distinct test⟩

theorem overTransport (h : OracleCbor.maxFrame < raw.size)
    (enc : encodeAt d x = some raw)
    (parse : (parseAt d).run ⟨raw,0⟩ = some (x,last)) (endPos : last.pos = raw.size) :
    OracleCbor.decode raw = none ∧ decode d raw = some x :=
  ⟨OracleCbor.tooLarge h,canonical.mpr ⟨enc,last,parse,endPos⟩⟩

theorem largeFrame (within : bs.size ≤ 134217728) :
    encodeAt (d+1) (.bytes bs) = some (lead 2 bs.size ++ bs) := by
  simp [encodeAt,show bs.size < 2^64 by omega]

#print axioms defaultCap
#print axioms canonical
#print axioms unique
#print axioms order
#print axioms overTransport
#print axioms largeFrame

end Wvn.JournalCbor
