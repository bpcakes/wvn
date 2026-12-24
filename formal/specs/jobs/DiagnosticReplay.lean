import NegativeControl
import ArchiveLedger

/- PS-MUT-CHK-01 and PS-CORE-05. An authenticated later tombstone
   preserves a historical reference. It does not expose a diagnostic
   to the substring evaluator. A never-supplied diagnostic has no
   earlier membership at all. Make these three results observable. -/
namespace Wvn.DiagnosticReplay
open WireCbor (Data)
open SequenceWire (Digest)
open EntryMerkle (Hash)
open NegativeControl (includes substring)

structure Binding where
  needle : String
  pointer : Option Digest

def extract (h : Hash) (qualification negative : ByteArray) : Option Binding := do
  let slot ← RecordCbor.decode qualification
  guard (LogSchemas.inspect slot = some 15)
  let .array [.text repo,_,.array (.text check::spec::_::_::_::_::_::_::settlement::fixture::
    .text expected::_)] := slot | none
  let sid ← Digest.read settlement
  guard (MemberInput.identify h sid.alg 8 negative = some sid)
  let .array [.bytes payload,_] ← RecordCbor.decode negative | none
  let .array [_,.array [.text scope,_,.text name,_,_,_,_,_],_,.array [.nat 1,
    .array [_,tree,_,digest,_,.null,.nat code,.flag true,.flag true,.nat 0,_,blob]]] ←
    RecordCbor.decode payload | none
  guard (scope = repo ∧ check = name ∧ code > 0 ∧ Digest.read fixture = Digest.read tree ∧
    Digest.read spec = Digest.read digest)
  return ⟨expected,← SequenceWire.readDigest blob⟩

inductive Verdict where
  | denied
  | checked
  | attested
  deriving DecidableEq

def bodyOk (h : Hash) (d : Digest) (term : String) (raw : ByteArray) :=
  decide (MemberInput.identify h d.alg 3 raw = some d ∧ raw.size ≤ 262144) &&
    (NegativeControl.decodeText raw).any (fun s => includes term.toUTF8.toList s.toUTF8.toList)

-- The membership and erasure ordinal must come from the historical
-- projection. Current qualification cannot cite a past erasure.
def decideAt (h : Hash) (b : Binding) (cut : Nat) (member : Bool)
    (erased : Option (Digest × Nat)) (body : Option ByteArray) : Verdict :=
  if member then
    match b.pointer,erased,body with
    | some d,none,some raw => if bodyOk h d b.needle raw then .checked else .denied
    | some d,some (key,n),none =>
      if d = key ∧ cut < n ∧ n < LogBounds.M-2 then .attested else .denied
    | _,_,_ => .denied
  else .denied

variable {h : Hash}

theorem checked (ok : decideAt h b cut member erased body = .checked) :
    member = true ∧ erased = none ∧ ∃ d raw text,
      b.pointer = some d ∧ body = some raw ∧
      MemberInput.identify h d.alg 3 raw = some d ∧ raw.size ≤ 262144 ∧
      NegativeControl.decodeText raw = some text ∧ b.needle.toUTF8.toList <:+: text.toUTF8.toList := by
  unfold decideAt at ok
  split at ok
  · split at ok
    · split at ok
      · rename_i valid
        simp only [bodyOk,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,substring] at valid
        obtain ⟨⟨hashed,bound⟩,s,read,needle⟩ := valid
        exact ⟨by assumption,rfl,_,_,s,by assumption,rfl,hashed,bound,read,needle⟩
      · contradiction
    · split at ok <;> contradiction
    · contradiction
  · contradiction

theorem historical (ok : decideAt h b cut member erased body = .attested) :
    member = true ∧ body = none ∧ ∃ d n, b.pointer = some d ∧
      erased = some (d,n) ∧ cut < n ∧ n < LogBounds.M-2 := by
  unfold decideAt at ok
  split at ok
  · split at ok
    · split at ok <;> contradiction
    · split at ok
      · rename_i condition
        obtain ⟨rfl,more,room⟩ := condition
        exact ⟨by assumption,rfl,_,_,by assumption,rfl,more,room⟩
      · contradiction
    · contradiction
  · contradiction

theorem neverSupplied (no : b.pointer = none) :
    decideAt h b cut member erased body = .denied := by
  simp [decideAt,no]

theorem absence (empty : body = none) : decideAt h b cut member erased body ≠ .checked := by
  intro ok
  obtain ⟨_,_,_,_,_,_,found,_⟩ := checked ok
  simp [empty] at found

theorem erasedBefore (earlier : mark ≤ cut) :
    decideAt h b cut member (some (d,mark)) body = .denied := by
  cases eq : decideAt h b cut member (some (d,mark)) body with
  | denied => rfl
  | checked => have := (checked eq).2.1; contradiction
  | attested =>
    obtain ⟨_,_,_,_,_,same,late,_⟩ := historical eq
    simp at same
    omega

#print axioms checked
#print axioms historical
#print axioms neverSupplied
#print axioms absence
#print axioms erasedBefore

end Wvn.DiagnosticReplay
