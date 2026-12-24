import OracleCbor
/- §§3.2 and 6.4. The deterministic CBOR subset used in the reviewed
   records. The test decoder has finite resource limits. A successful
   parse must reproduce the complete input, including encoded key order.
   Application-specific field names and payload types are checked separately. -/
namespace Wvn.WireCbor
open OracleCbor (maxFrame lead takeBytes unsigned argument Read Cursor)

-- sharded CORE-02 has different item limits from the outer oracle transport.
def maxArray := 65536
def maxBlob := 16777216
def maxText := 65536

inductive Data where
  | nat (n : Nat)
  | neg (n : Nat)
  | flag (b : Bool)
  | null
  | bytes (b : ByteArray)
  | text (s : String)
  | array (items : List Data)
  | map (entries : List (Data × Data))

def utf8 (raw : ByteArray) : Option String := do
  let s ← String.fromUTF8? raw
  guard (s.toUTF8.data = raw.data)
  return s

theorem roundtrip (yes : utf8 bytes = some text) :
    String.fromUTF8? bytes = some text ∧ text.toUTF8 = bytes := by
  simp [utf8,guard,Option.bind_eq_some_iff] at yes
  exact ⟨yes.1,ByteArray.ext yes.2⟩

-- Compare neighbors once. The proof recovers the full strict order
-- needed for unique encoded keys, including nonadjacent pairs.
def adjacent (less : α → α → Bool) : List α → Bool
  | [] | [_] => true
  | a :: b :: xs => less a b && adjacent less (b :: xs)

theorem allPairs {less : α → α → Bool}
    (chain : ∀ a b c, less a b = true → less b c = true → less a c = true)
    (xs : List α) : adjacent less xs = true ↔ xs.Pairwise (fun a b => less a b = true) := by
  induction xs with
  | nil => simp [adjacent]
  | cons a xs ih =>
    cases xs with
    | nil => simp [adjacent]
    | cons b tail =>
      rw [adjacent,Bool.and_eq_true,ih,List.pairwise_cons (a := a)]
      constructor
      · rintro ⟨ab,pairs⟩
        refine ⟨?_,pairs⟩
        intro c hit
        rcases List.mem_cons.mp hit with same | later
        · exact same ▸ ab
        · exact chain a b c ab ((List.pairwise_cons.mp pairs).1 c later)
      · exact fun both => ⟨both.1 b (by simp),both.2⟩

def increasing (bytes : α → ByteArray) (xs : List α) :=
  adjacent (fun a b => decide ((bytes a).toList < (bytes b).toList)) xs

theorem increasingExact (bytes : α → ByteArray) (xs : List α) :
    increasing bytes xs = true ↔ xs.Pairwise (fun a b => (bytes a).toList < (bytes b).toList) := by
  have cmp : Trans (fun x y : UInt8 => x < y) (· < ·) (· < ·) := ⟨UInt8.lt_trans⟩
  unfold increasing
  rw [allPairs]
  · simp
  · intro a b c ab bc
    simp only [decide_eq_true_eq] at ab bc ⊢
    exact List.lt_trans ab bc

def ordered (items : List (ByteArray × ByteArray)) :=
  items.Pairwise (fun a b => a.1.toList < b.1.toList)

def emitMap (items : List (ByteArray × ByteArray)) : Option ByteArray := do
  guard (items.length ≤ maxArray ∧ increasing Prod.fst items = true)
  return items.foldl (fun bs pair => bs ++ pair.1 ++ pair.2) (lead 5 items.length)

theorem mapExact (yes : emitMap items = some bs) :
    items.length ≤ maxArray ∧ ordered items ∧
    bs = items.foldl (fun acc pair => acc ++ pair.1 ++ pair.2) (lead 5 items.length) := by
  simp [emitMap,guard,Option.bind_eq_some_iff,increasingExact] at yes
  exact ⟨yes.1.1,yes.1.2,yes.2.symm⟩

theorem distinct (yes : emitMap items = some bs) :
    (items.map (fun p => p.1.toList)).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  have inst : Std.Irrefl (fun (x y : UInt8) => x < y) := ⟨UInt8.lt_irrefl⟩
  apply (mapExact yes).2.1.imp
  intro a b lt eq
  rw [eq] at lt
  exact List.lt_irrefl _ lt

def encodeAt : Nat → Data → Option ByteArray
  | 0,_ => none
  | _+1,.nat n => if n < 2^64 then some (lead 0 n) else none
  | _+1,.neg n => if n < 2^64 then some (lead 1 n) else none
  | _+1,.flag b => some [if b then 245 else 244].toByteArray
  | _+1,.null => some [246].toByteArray
  | _+1,.bytes b => if b.size ≤ maxBlob then some (lead 2 b.size ++ b) else none
  | _+1,.text s =>
    if s.toUTF8.size ≤ maxText then some (lead 3 s.toUTF8.size ++ s.toUTF8) else none
  | n+1,.array xs => do
    guard (xs.length ≤ maxArray)
    let blocks ← xs.mapM (encodeAt n)
    return blocks.foldl (· ++ ·) (lead 4 xs.length)
  | n+1,.map pairs => do
    let encoded ← pairs.mapM (fun (k,v) => do return (← encodeAt n k,← encodeAt n v))
    emitMap encoded

def parseAt : Nat → Read Data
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
    | 2 =>
      guard (n ≤ maxBlob)
      return .bytes (← takeBytes n)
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
  guard (raw.size ≤ maxFrame)
  let (value,s) ← (parseAt depth).run ⟨raw,0⟩
  guard (s.pos = raw.size)
  let canonical ← encodeAt depth value
  guard (canonical.data = raw.data)
  return value

theorem canonical (ok : decode depth raw = some x) :
    raw.size ≤ maxFrame ∧ encodeAt depth x = some raw ∧
    ∃ endPos, (parseAt depth).run ⟨raw,0⟩ = some (x,endPos) ∧ endPos.pos = raw.size := by
  simp only [decode,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,bound,⟨a,pos⟩,read,_,full,b,emit,_,same,result⟩ := ok
  have within : raw.size ≤ maxFrame := by split at bound <;> simp_all
  have done : pos.pos = raw.size := by split at full <;> simp_all
  have eq : b = raw := by apply ByteArray.ext; split at same <;> simp_all
  exact ⟨within,by rw [←Option.some.inj result,emit,eq],pos,by rw [←Option.some.inj result,read],done⟩

theorem unique (aok : decode depth a = some x) (bok : decode depth b = some x) : a = b :=
  Option.some.inj ((canonical aok).2.1.symm.trans (canonical bok).2.1)

theorem topMap (ok : decode (n+1) raw = some (.map pairs)) :
    ∃ items, (pairs.mapM (fun (k,v) => do return (← encodeAt n k,← encodeAt n v))) = some items ∧
    ordered items ∧ (items.map fun p => p.1.toList).Nodup := by
  have encoded := (canonical ok).2.1
  rw [encodeAt] at encoded
  obtain ⟨items,entries,valid⟩ := Option.bind_eq_some_iff.mp encoded
  exact ⟨items,entries,(mapExact valid).2.1,distinct valid⟩

def field : Option Data → Data
  | none => .null
  | some d => d

theorem fieldSome (x : Data) : field (some x) = x := rfl
theorem fieldNone : field none = .null := rfl
theorem nonnullable (ok : ∀ x, v = some x → x ≠ .null) :
    field v = .null ↔ v = none := by
  cases v with
  | none => simp [field]
  | some x => simp [field,ok x rfl]

def variant (tag : Nat) (payload : Data) : Option Data :=
  if tag < 256 then some (.array [.nat tag,payload]) else none

theorem sumExact : variant tag body = some d ↔ tag < 256 ∧ d = .array [.nat tag,body] := by
  simp [variant,show Data.array [.nat tag,body] = d ↔ d = .array [.nat tag,body] from eq_comm]

inductive Domain where
  | tree | chunkManifest | externalOperation | blobTicket
  | frame | capability | settlement | receipt | recovery | revision | scope | operator | skeleton
  | checkSpec | envFingerprint | policy | lockGraph | release | traceState
  deriving DecidableEq

def domain : Domain → String
  | .tree => "wvn-tree-v1"
  | .chunkManifest => "wvn-chunk-manifest-v1"
  | .externalOperation => "wvn-ext-op-v1"
  | .blobTicket => "wvn-blob-read-v1"
  | .frame => "wvn-jframe-v1"
  | .capability => "wvn-cap-token-v1"
  | .settlement => "wvn-settlement-v1"
  | .receipt => "wvn-receipt-v1"
  | .recovery => "wvn-recover-job-v1"
  | .revision => "wvn-rev-v1"
  | .scope => "wvn-scope-v1"
  | .operator => "wvn-op-sign-v1"
  | .skeleton => "wvn-skeleton-v1"
  | .checkSpec => "wvn-check-spec-v1"
  | .envFingerprint => "wvn-env-fp-v1"
  | .policy => "wvn-policy-v1"
  | .lockGraph => "wvn-lock-graph-v1"
  | .release => "wvn-release-v1"
  | .traceState => "wvn-trace-state-v1"

def domains : List Domain := [.tree,.chunkManifest,.externalOperation,.blobTicket,.frame,
  .capability,.settlement,.receipt,.recovery,.revision,.scope,.operator,.skeleton,
  .checkSpec,.envFingerprint,.policy,.lockGraph,.release,.traceState]

theorem exhaustive (d : Domain) : d ∈ domains := by cases d <;> decide

theorem distinctDomains : (domains.map domain).Nodup := by decide

theorem prefixSizes : (domains.map fun d => (domain d).utf8ByteSize + 1) =
    [12,22,14,17,14,17,18,15,19,11,13,15,16,18,14,14,18,15,19] := by decide

def preimage (what : Domain) (raw : ByteArray) := (domain what).toUTF8.push 0 ++ raw

theorem separated : domain .tree ≠ domain .chunkManifest ∧
    domain .externalOperation ≠ domain .tree ∧
    domain .externalOperation ≠ domain .chunkManifest ∧
    domain .blobTicket ≠ domain .tree ∧ domain .blobTicket ≠ domain .chunkManifest ∧
    domain .blobTicket ≠ domain .externalOperation := by decide

#print axioms roundtrip
#print axioms allPairs
#print axioms increasingExact
#print axioms mapExact
#print axioms distinct
#print axioms canonical
#print axioms unique
#print axioms topMap
#print axioms fieldSome
#print axioms fieldNone
#print axioms nonnullable
#print axioms sumExact
#print axioms exhaustive
#print axioms distinctDomains
#print axioms prefixSizes
#print axioms separated
end Wvn.WireCbor
