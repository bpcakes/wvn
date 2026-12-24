/- A small canonical CBOR transport for the differential oracle only.
   Values have definite lengths. Maps, floats, tags and text are outside
   this interface. This is not a product wire decoder. -/
namespace Wvn.OracleCbor

inductive Value where
  | nat (n : Nat)
  | neg (n : Nat)  -- encodes -(1+n)
  | bytes (b : ByteArray)
  | array (xs : List Value)
  | flag (b : Bool)
  | null

-- A complete history includes compressed Packs plus exact digest preimages.
def maxFrame := 4194304
def maxArray := 4096
def depth := 16

def unsigned (bs : ByteArray) :=
  bs.foldl (fun n b => n * 256 + b.toNat) 0

def bigEndian (width n : Nat) :=
  ((List.range width).reverse.map fun i => (n / 256^i).toUInt8).toByteArray

def lead (tag n : Nat) : ByteArray :=
  let mark := tag*32
  if n < 24 then [ (mark+n).toUInt8 ].toByteArray else
  let (info,width) := if n < 256 then (24,1) else if n < 65536 then (25,2)
                      else if n < 4294967296 then (26,4) else (27,8)
  [(mark+info).toUInt8].toByteArray ++ bigEndian width n

def encodeAt : Nat → Value → Option ByteArray
  | 0,_ => none
  | _+1,.nat n => if n < 2^64 then some (lead 0 n) else none
  | _+1,.neg n => if n < 2^64 then some (lead 1 n) else none
  | _+1,.flag b => some [if b then 245 else 244].toByteArray
  | _+1,.null => some [246].toByteArray
  | _+1,.bytes bs => if bs.size ≤ maxFrame then some (lead 2 bs.size ++ bs) else none
  | k+1,.array xs => do
    guard (xs.length ≤ maxArray)
    let blocks ← xs.mapM (encodeAt k)
    return blocks.foldl (· ++ ·) (lead 4 xs.length)

def encode := encodeAt depth

structure Cursor where
  input : ByteArray
  pos : Nat

abbrev Read := StateT Cursor Option

def takeBytes (n : Nat) : Read ByteArray := do
  let s ← get
  guard (s.pos + n ≤ s.input.size)
  set {s with pos := s.pos+n}
  return s.input.extract s.pos (s.pos+n)

def argument (info : Nat) : Read Nat := do
  if info < 24 then return info
  guard (info ≤ 27)
  let length := 2^(info-24)
  let n := unsigned (← takeBytes length)
  guard (if info = 24 then 24 ≤ n else 256^(length/2) ≤ n)
  return n

def parseAt : Nat → Read Value
  | 0 => failure
  | k+1 => do
    let token := unsigned (← takeBytes 1)
    if token = 244 then return .flag false
    if token = 245 then return .flag true
    if token = 246 then return .null
    let n ← argument (token % 32)
    match token/32 with
    | 0 => return .nat n
    | 1 => return .neg n
    | 2 => return .bytes (← takeBytes n)
    | 4 =>
      guard (n ≤ maxArray)
      return .array (← (List.range n).mapM fun _ => parseAt k)
    | _ => failure

def decode (raw : ByteArray) : Option Value := do
  guard (raw.size ≤ maxFrame)
  let (value,s) ← (parseAt depth).run ⟨raw,0⟩
  guard (s.pos = raw.size)
  let canonical ← encode value
  guard (canonical.data = raw.data)
  return value

theorem canonical (ok : decode raw = some x) :
    raw.size ≤ maxFrame ∧ encode x = some raw ∧
    ∃ endPos, (parseAt depth).run ⟨raw,0⟩ = some (x,endPos) ∧ endPos.pos = raw.size := by
  have ext (a b : ByteArray) (eq : a.data = b.data) : a = b := by
    cases a; cases b; congr
  simp only [decode,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,bound,⟨a,pos⟩,read,_,full,b,emit,_,same,result⟩ := ok
  have within : raw.size ≤ maxFrame := by split at bound <;> simp_all
  have done : pos.pos = raw.size := by split at full <;> simp_all
  have eq : b = raw := by apply ext; split at same <;> simp_all
  exact ⟨within,by rw [←Option.some.inj result,emit,eq],pos,by rw [←Option.some.inj result,read],done⟩

theorem unique (one : decode a = some x) (two : decode b = some x) : a = b :=
  Option.some.inj ((canonical one).2.1.symm.trans (canonical two).2.1)

theorem tooLarge (h : maxFrame < raw.size) : decode raw = none := by
  cases eq : decode raw with
  | none => rfl
  | some _ => exact False.elim (Nat.not_le_of_lt h (canonical eq).1)

#print axioms canonical
#print axioms unique
#print axioms tooLarge

end Wvn.OracleCbor
