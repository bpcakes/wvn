import PackDecision
import PackWire
/- sharded WIRE-PACK-01..03. Validate offsets in physical order, then
   interpret every payload through the corresponding directory row.
   Decompression and member digests are independent of envelope parsing. -/
namespace Wvn.PayloadWire
open PackFormat PackRecognition PackBytes IndexBounds

def cover (stop : Nat) : Nat → List Record → Bool
  | start,[] => decide (start = stop)
  | start,r::rest => decide (r.offset = start ∧ 0 < r.packed ∧ start ≤ stop ∧ r.packed ≤ stop-start)
      && cover stop (start+r.packed) rest

def physical (rows : List Record) := rows.mergeSort (fun a b => decide (a.offset ≤ b.offset))

theorem allBytes (ok : cover stop start rows = true) (lo : start ≤ n) (hi : n < stop) :
    ∃ r ∈ rows, r.offset ≤ n ∧ n < r.offset + r.packed := by
  induction rows generalizing start with
  | nil => simp [cover] at ok; omega
  | cons r rs ih =>
    simp only [cover,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases inside : n < start+r.packed
    · exact ⟨r,by simp,by omega,by omega⟩
    · obtain ⟨a,hit,lt,gt⟩ := ih ok.2 (by omega)
      exact ⟨a,List.mem_cons_of_mem _ hit,lt,gt⟩

theorem consumed (ok : cover stop start rows = true) :
    start + (rows.map Record.packed).sum = stop := by
  induction rows generalizing start with
  | nil => simpa [cover] using ok
  | cons r rs ih =>
    simp only [cover,Bool.and_eq_true] at ok
    simpa [Nat.add_assoc] using ih ok.2

inductive Codec where
  | raw
  | independent
  | dictionary (id : Bytes)
  deriving DecidableEq

structure Envelope where
  codec : Codec
  contents : Bytes

def headerBytes (r : Record) (raw : Bytes) : Option Envelope := do
  let version::flags::kind::xs := raw | none
  guard (version = 1 ∧ kind.val = r.kind ∧ raw.length = r.packed ∧ r.plain ≤ limit r.kind)
  if flags = 0 then
    guard (xs.length = r.plain)
    return ⟨.raw,xs⟩
  guard (r.kind ≠ 5)
  if flags = 1 then
    guard (0 < xs.length)
    return ⟨.independent,xs⟩
  guard (flags = 3 ∧ 32 < xs.length)
  return ⟨.dictionary (xs.take 32),xs.drop 32⟩

def rowOK (data : Bytes) (r : Record) :=
  (headerBytes r (Range.get data r.offset r.packed)).isSome

def framed (p : Body) :=
  cover p.data.length 0 (physical p.rows) && p.rows.all (rowOK p.data)

def read (d : Bytes → Block 32) (raw : Bytes) :=
  (recognize d raw).filter framed

theorem exactInput : read d raw = some p ↔ Valid d p ∧ bytes p = raw ∧
    cover p.data.length 0 (physical p.rows) = true ∧ ∀ r ∈ p.rows, rowOK p.data r = true := by
  simp [read,Option.filter_eq_some_iff,PackRecognition.exactInput,framed,and_assoc]

theorem noGap (ok : read d raw = some p) (inside : n < p.footer.offset.val) :
    ∃ r ∈ p.rows, r.offset ≤ n ∧ n < r.offset + r.packed := by
  have proof := exactInput.mp ok
  rw [proof.1.atIndex] at inside
  obtain ⟨r,has,lo,hi⟩ := allBytes proof.2.2.1 (Nat.zero_le n) inside
  have perm : (physical p.rows).Perm p.rows := List.mergeSort_perm _ _
  exact ⟨r,perm.mem_iff.mp has,lo,hi⟩

theorem uniqueOwner (ok : read d raw = some p) (hr : r ∈ p.rows) (hs : s ∈ p.rows)
    (a : r.offset ≤ n) (b : n < r.offset+r.packed)
    (c : s.offset ≤ n) (f : n < s.offset+s.packed) : r = s := by
  apply Classical.byContradiction
  intro ne
  have sep := (exactInput.mp ok).1.separated
  let rel := fun a b => a ≠ b → apart a b
  have pair : rel r s := List.Pairwise.forall_of_forall_of_flip
    (R := rel) (fun _ _ h => False.elim (h rfl))
    (by apply sep.imp; intro x y h _; exact h)
    (by apply sep.imp; intro x y h _; exact Or.symm h) hr hs
  have apartRS := pair ne
  unfold apart at apartRS
  omega

theorem header (ok : read d raw = some p) (m : r ∈ p.rows) :
    ∃ e, headerBytes r (Range.get raw r.offset r.packed) = some e ∧
      (Range.get raw r.offset r.packed).length = r.packed ∧ r.plain ≤ limit r.kind := by
  obtain ⟨v,rfl,_,rows⟩ := exactInput.mp ok
  obtain ⟨_,_,eq,len,_⟩ := safeFrame v m
  have proof := rows r m
  rw [rowOK,Option.isSome_iff_exists] at proof
  obtain ⟨e,good⟩ := proof
  exact ⟨e,eq.symm ▸ good,len,(v.tags _ m).2.2⟩

theorem rawDict (h : headerBytes r raw = some e) (dict : r.kind = 5) :
    e.codec = .raw ∧ e.contents.length = r.plain ∧ r.packed = r.plain+3 ∧ r.plain ≤ 65536 := by
  unfold headerBytes at h
  split at h
  · simp [dict,guard,failure,limit,Option.bind_eq_some_iff] at h
    grind
  · contradiction

theorem manifestDictionary :
    (headerBytes ⟨0,36,128,2⟩ ([1,3,2] ++ List.replicate 33 0)).isSome = true := by decide

theorem bodyLength (ok : headerBytes r raw = some e) (isRaw : e.codec = .raw) :
    e.contents.length = r.plain := by
  unfold headerBytes at ok
  split at ok
  · simp [guard,failure,Option.bind_eq_some_iff] at ok
    grind
  · contradiction

-- A decoder result is admitted only after the row and header checks.
-- Requiring one consumed frame rules out accepting trailing Zstd bytes.
structure Decoded where
  plain : Bytes
  window : Nat
  contentSize : Nat
  consumed : Nat
  frames : Nat

def decodedOK (row : Record) (frame : Envelope) (z : Decoded) :=
  decide (z.window ≤ 8388608 ∧ z.plain.length = row.plain ∧ z.contentSize = row.plain ∧
          z.frames = 1 ∧ z.consumed = frame.contents.length)

theorem zstdBound {row : Record} (ok : decodedOK row frame z = true) :
    z.window ≤ 8388608 ∧ z.plain.length = row.plain ∧ z.contentSize = row.plain ∧
    z.frames = 1 ∧ z.consumed = frame.contents.length := of_decide_eq_true ok

#print axioms allBytes
#print axioms consumed
#print axioms exactInput
#print axioms noGap
#print axioms uniqueOwner
#print axioms header
#print axioms rawDict
#print axioms manifestDictionary
#print axioms bodyLength
#print axioms zstdBound
end Wvn.PayloadWire
