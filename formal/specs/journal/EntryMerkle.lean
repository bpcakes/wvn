import LogSchemas
import BundleScope

/- PS-WIRE-JF-01. The ByteArray argument is the entire preimage passed
   to an external digest implementation. An absent observation or a result
   of the wrong width fails closed. All data and index bytes are formed here. -/
namespace Wvn.EntryMerkle
open WireCbor (Data)
open SequenceWire (Digest)
open BundleScope

abbrev Hash := Nat → ByteArray → Option ByteArray
abbrev Item := Entry Data
abbrev Node := Option Digest

def evaluate (hash : Hash) (alg : Nat) (msg : ByteArray) : Node := do
  let bs ← hash alg msg
  let d : Digest := ⟨alg,bs⟩
  guard (RecordCbor.digest d.wire)
  return d

def index (i : Nat) : ByteArray := ⟨#[UInt8.ofNat (i/256),UInt8.ofNat i]⟩

structure Context where
  ordinal : Nat
  seeds : List (String × ByteArray)

def ordinal (n : Nat) : ByteArray :=
  ⟨((List.range 8).map fun i => UInt8.ofNat (n / 256^(7-i))).toArray⟩

def scopeInput (c : Context) (i : Nat) : Option String → Option ByteArray
  | none => some ("wvn-jscope-global-v1".toUTF8.push 0 ++ ordinal c.ordinal ++ index i)
  | some repo => do
    let seed ← c.seeds.lookup repo
    guard (seed.size = 32)
    let name ← JournalCbor.encodeAt 32 (.text repo)
    return "wvn-jscope-repo-v1".toUTF8.push 0 ++ seed ++ ordinal c.ordinal ++ index i ++ name

def salt (c : Context) : Option String → Option ByteArray
  | none => some ByteArray.empty
  | some repo => do
    let seed ← c.seeds.lookup repo
    guard (seed.size = 32)
    return seed

def bodyInput (seed : ByteArray) (o i : Nat) (raw : ByteArray) :=
  "wvn-jbody-v1".toUTF8.push 0 ++ seed ++ ordinal o ++ index i ++ raw

def pair (hash : Hash) (c : Context) (alg i : Nat) (x : Item) : Option (Digest × Digest) := do
  let t ← evaluate hash alg (← scopeInput c i x.scope)
  let seed ← salt c x.scope
  let raw ← JournalCbor.encodeAt 32 x.body
  let b ← evaluate hash alg (bodyInput seed c.ordinal i raw)
  return (t,b)

def leaf (hash : Hash) (alg i : Nat) (p : Digest × Digest) : Node := do
  guard (i < 64 ∧ p.1.alg = alg ∧ p.2.alg = alg ∧
    RecordCbor.digest p.1.wire = true ∧ RecordCbor.digest p.2.wire = true)
  let raw ← JournalCbor.encodeAt 32 (.array [p.1.wire,p.2.wire])
  evaluate hash alg ("wvn-jentry-v1".toUTF8.push 0 ++ index i ++ raw)

def entry (hash : Hash) (c : Context) (alg i : Nat) (x : Item) : Node :=
  (pair hash c alg i x).bind (leaf hash alg i)

def parent (hash : Hash) (alg : Nat) (left right : Node) : Node := do
  let a ← left
  let b ← right
  let raw ← JournalCbor.encodeAt 32 (.array [a.wire,b.wire])
  evaluate hash alg ("wvn-jmerkle-v1".toUTF8.push 0 ++ raw)

def top (hash : Hash) (c : Context) (alg : Nat) (ss : List (Slot Data Node)) : Node :=
  (root (parent hash alg) (commits (entry hash c alg) 0 ss)).join

def disclose : Data → Option Item
  | e@(.array [s,_,_]) => do return ⟨← SequenceWire.readString s,e⟩
  | _ => none

def entriesRoot (hash : Hash) (c : Context) (alg : Nat) (es : List Data) : Node := do
  let rows ← es.mapM disclose
  top hash c alg (rows.map Slot.openEntry)

def frame (hash : Hash) (alg : Nat) (head : Data) : Node := do
  let raw ← JournalCbor.encodeAt 32 head
  evaluate hash alg ("wvn-jframe-v1".toUTF8.push 0 ++ raw)

variable {hash : Hash} {c : Context} {alg : Nat}

theorem observed (ok : evaluate hash alg msg = some d) :
    d.alg = alg ∧ hash alg msg = some d.bytes ∧ RecordCbor.digest d.wire = true := by
  simp only [evaluate,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨bs,read,_,test,eq⟩ := ok
  cases Option.some.inj eq
  exact ⟨rfl,read,by split at test <;> first | assumption | contradiction⟩

theorem repoInput (ok : scopeInput c i (some r) = some msg) :
    ∃ seed name, c.seeds.lookup r = some seed ∧ seed.size = 32 ∧
      JournalCbor.encodeAt 32 (.text r) = some name ∧
      msg = "wvn-jscope-repo-v1".toUTF8.push 0 ++ seed ++ ordinal c.ordinal ++ index i ++ name := by
  simp [scopeInput,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨s,h,le,t,k,rfl⟩ := ok
  exact ⟨s,t,h,le,k,rfl⟩

theorem privateSalt (ok : salt c (some r) = some seed) :
    c.seeds.lookup r = some seed ∧ seed.size = 32 := by
  simpa [salt,guard,Option.bind_eq_some_iff] using ok

theorem pairInput (ok : pair hash c alg i x = some p) :
    ∃ msg seed raw, scopeInput c i x.scope = some msg ∧
      hash alg msg = some p.1.bytes ∧ salt c x.scope = some seed ∧ JournalCbor.encodeAt 32 x.body = some raw ∧
      hash alg (bodyInput seed c.ordinal i raw) = some p.2.bytes := by
  simp only [pair,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨msg,h,t,ht,seed,used,raw,enc,b,hb,eq⟩ := ok
  cases Option.some.inj eq
  exact ⟨msg,seed,raw,h,(observed ht).2.1,used,enc,(observed hb).2.1⟩

theorem leafInput (ok : entry hash c alg i item = some d) :
    i < 64 ∧ ∃ p raw, pair hash c alg i item = some p ∧
      p.1.alg = alg ∧ p.2.alg = alg ∧
      JournalCbor.encodeAt 32 (.array [p.1.wire,p.2.wire]) = some raw ∧
      hash alg ("wvn-jentry-v1".toUTF8.push 0 ++ index i ++ raw) = some d.bytes := by
  obtain ⟨p,h,hp⟩ := Option.bind_eq_some_iff.mp ok
  simp [leaf,guard,Option.bind_eq_some_iff] at hp
  obtain ⟨⟨lt,a,b,_,_⟩,raw,enc,test⟩ := hp
  exact ⟨lt,p,raw,h,a,b,enc,(observed test).2.1⟩

theorem indexValue (lt : i < 64) : (index i)[1]!.toNat = i := by
  change i % 256 = i
  omega

theorem position (a : i < 64) (b : j < 64) (eq : index i = index j) : i = j := by
  rw [←indexValue a,eq,indexValue b]

theorem parentInput (ok : parent hash alg x y = some d) :
    ∃ a b raw, x = some a ∧ y = some b ∧
      JournalCbor.encodeAt 32 (.array [a.wire,b.wire]) = some raw ∧
      hash alg ("wvn-jmerkle-v1".toUTF8.push 0 ++ raw) = some d.bytes := by
  simp only [parent,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,left,b,right,raw,pair,test⟩ := ok
  exact ⟨a,b,raw,left,right,pair,(observed test).2.1⟩

theorem chainInput (ok : frame hash alg head = some d) :
    d.alg = alg ∧ ∃ raw, JournalCbor.encodeAt 32 head = some raw ∧
      hash alg ("wvn-jframe-v1".toUTF8.push 0 ++ raw) = some d.bytes := by
  simp only [frame,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨raw,h,test⟩ := ok
  exact ⟨(observed test).1,raw,h,(observed test).2.1⟩

theorem sameRoot (hash : Hash) (alg : Nat) (repo : Option String) (rows : List Item) :
    top hash c alg (mask (entry hash c alg) repo 0 rows) =
      top hash c alg (rows.map Slot.openEntry) :=
  congrArg Option.join (rootPreserved _ _ _ _)

theorem singleton (x : Item) :
    top hash c alg [.openEntry x] = entry hash c alg 0 x := by
  simp [top,commits,root]

theorem odd (a b x : Item) :
    top hash c alg [.openEntry a,.openEntry b,.openEntry x] =
      parent hash alg (parent hash alg (entry hash c alg 0 a) (entry hash c alg 1 b))
        (entry hash c alg 2 x) := by
  simp only [top,commits,promoted]; rfl

theorem completeLevel {xs : List Node} (ok : none ∉ level (parent hash alg) xs) :
    none ∉ xs := by
  induction xs using level.induct with
  | case1 => simp
  | case2 => exact ok
  | case3 a b xs ih =>
    rw [level,List.mem_cons] at ok
    have nonempty : parent hash alg a b ≠ none := Ne.symm fun h => ok (.inl h)
    have rest := ih (fun h => ok (.inr h))
    cases a <;> cases b <;> simp_all [parent]

theorem noMissing (xs : List Node) (ok : root (parent hash alg) xs = some (some d)) :
    none ∉ xs := by
  induction xs using root.induct (parent hash alg) with
  | case1 => simp
  | case2 x => simp [root] at ok; simp [ok]
  | case3 a b xs ih =>
    rw [root] at ok
    exact completeLevel (ih ok)

#print axioms observed
#print axioms repoInput
#print axioms privateSalt
#print axioms pairInput
#print axioms leafInput
#print axioms indexValue
#print axioms position
#print axioms parentInput
#print axioms chainInput
#print axioms sameRoot
#print axioms singleton
#print axioms odd
#print axioms completeLevel
#print axioms noMissing

end Wvn.EntryMerkle
