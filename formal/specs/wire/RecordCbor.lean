import JournalCbor
import WireFields
import UnicodePath
import LogBounds

/- PS-CORE-02 and PS-CORE-04. The oracle's four MiB message bound is an
   execution limit, separate from the protocol's per-container limits.
   Inputs exceeding it are never evidence of a protocol-level rejection. -/
namespace Wvn.RecordCbor
open WireCbor (Data)
open LogBounds (M)

def wellText : Nat → Data → Bool
  | 0,_ => false
  | _+1,.text s => UnicodePath.canonical s
  | _+1,.neg _ => false
  | k+1,.array xs => xs.all (wellText k)
  | k+1,.map xs => xs.all (fun (key,value) => wellText k key && wellText k value)
  | _+1,_ => true

def decode (raw : ByteArray) : Option Data := do
  let value ← JournalCbor.decode 32 raw
  guard (wellText 32 value)
  return value

theorem decoded : decode raw = some x ↔
    JournalCbor.decode 32 raw = some x ∧ wellText 32 x = true := by
  simp [decode,guard,bind,pure,failure,Option.bind_eq_some_iff]

theorem canonical (ok : decode raw = some x) :
    JournalCbor.encodeAt 32 x = some raw ∧ wellText 32 x = true :=
  ⟨(JournalCbor.canonical.mp (decoded.mp ok).1).1,(decoded.mp ok).2⟩

theorem unique (p : decode a = some x) (q : decode b = some x) : a = b :=
  JournalCbor.unique (decoded.mp p).1 (decoded.mp q).1

theorem unsigned : decode raw ≠ some (.neg n) := by
  intro err
  have := (decoded.mp err).2
  contradiction

theorem mapChildren (ok : wellText (k+1) (.map xs) = true) (p : (x,y) ∈ xs) :
    wellText k x = true ∧ wellText k y = true := by
  simp only [wellText,List.all_eq_true] at ok
  exact Bool.and_eq_true_iff.mp (ok (x,y) p)

theorem normalized (h : wellText (k+1) (.text s) = true) :
    UnicodePath.nfc (UnicodePath.codes s) = UnicodePath.codes s :=
  of_decide_eq_true h

def segment : Data → Bool
  | .text s => WireFields.identifier true s
  | _ => false

def slash : Data → Bool
  | .text s => WireFields.identifier false s
  | _ => false

-- 26 digits have 130 positions. The two padding bits and bit 127
-- must be zero. Thus the highest digit is in 0..3.
def fixed (s : String) := WireFields.ulid s && s.toList.head?.any (fun c => "0123".toList.contains c)

theorem leading (ok : fixed s = true) :
    s.toList.length = 26 ∧ (∀ c ∈ s.toList, WireFields.crockford c = true) ∧
    ∃ c, s.toList.head? = some c ∧ c ∈ "0123".toList := by
  obtain ⟨syntax',bit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨size,chars⟩ := WireFields.fixedShape syntax'
  exact ⟨size,chars,by simpa [Option.any_eq_true] using bit⟩

def ulid : Data → Bool
  | .text s => fixed s
  | _ => false

def num (lo hi : Nat) : Data → Bool
  | .nat x => decide (lo ≤ x ∧ x ≤ hi)
  | _ => false

def counted (lo hi : Nat) : Data → Bool
  | .text s => decide (lo ≤ s.toUTF8.size ∧ s.toUTF8.size ≤ hi)
  | _ => false

def optional (f : Data → Bool) : Data → Bool
  | .null => true
  | x => f x

def many (lo hi : Nat) (f : Data → Bool) : Data → Bool
  | .array xs => decide (lo ≤ xs.length ∧ xs.length ≤ hi) && xs.all f
  | _ => false

def tuple : List (Data → Bool) → List Data → Bool
  | [], [] => true
  | f::fs,x::xs => f x && tuple fs xs
  | _,_ => false

def sized (width : Nat → Nat) : Data → Bool
  | .array [.nat i,.bytes bs] => decide (0 < width i ∧ bs.size = width i)
  | _ => false

def hashWidth (a : Nat) := if a = 1 then 32 else if a = 2 then 48 else if a = 3 then 64 else 0
def publicWidth (a : Nat) := if a = 1 then 2592 else if a = 2 then 64 else 0
def signatureWidth (a : Nat) := if a = 1 then 4627 else if a = 2 then 29792 else 0

def digest := sized hashWidth
def verifyingKey := sized publicWidth
def signature := sized signatureWidth
def integer := num 0 (M-1)
def positive := num 1 (M-1)
def idempotency := counted 1 256

theorem hashTable : 0 < hashWidth n ↔ n = 1 ∨ n = 2 ∨ n = 3 := by
  unfold hashWidth; (repeat' split) <;> omega

theorem digestWidth : digest (.array [.nat alg,.bytes bs]) = true ↔
    (alg = 1 ∧ bs.size = 32) ∨ (alg = 2 ∧ bs.size = 48) ∨ (alg = 3 ∧ bs.size = 64) := by
  simp only [digest,sized,decide_eq_true_eq,hashTable]
  unfold hashWidth; (repeat' split) <;> omega

def bindsFamily (vk sig : Data) :=
  match vk,sig with
  | .array [.nat a,_],.array [.nat b,_] => a == b && verifyingKey vk && signature sig
  | _,_ => false

theorem family : bindsFamily (.array [.nat a,.bytes pk]) (.array [.nat b,.bytes sig]) = true ↔
    a = b ∧ ((a = 1 ∧ pk.size = 2592 ∧ sig.size = 4627) ∨
      (a = 2 ∧ pk.size = 64 ∧ sig.size = 29792)) := by
  simp only [bindsFamily,verifyingKey,signature,sized, Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq]
  unfold publicWidth signatureWidth
  (repeat' split) <;> omega

-- Explicit external primitive boundary. Both predicates are supplied by
-- implementations, with matching algorithms and namespaced byte strings.
def authorizes (resolve : Data → Option Data) (verify : Data → ByteArray → Data → Bool)
    (key : Data) (message : ByteArray) (sig : Data) : Bool :=
  match resolve key with
  | none => false
  | some vk => digest key && bindsFamily vk sig && verify vk message sig

theorem binding (ok : authorizes resolve verify key message sig = true) :
    ∃ vk, resolve key = some vk ∧ digest key = true ∧ bindsFamily vk sig = true ∧
      verify vk message sig = true := by
  unfold authorizes at ok
  split at ok
  · contradiction
  · rename_i v eq
    simp only [Bool.and_eq_true] at ok
    exact ⟨v,eq,ok.1.1,ok.1.2,ok.2⟩

def names : List String := [
  "wvn-pubkey-v1",
  "wvn-cap-token-v1",
  "wvn-tok-repo-v1",
  "wvn-op-sign-v1",
  "wvn-approval-v1",
  "wvn-caller-auth-v1",
  "wvn-mod-auth-v1",
  "wvn-req-v1",
  "wvn-jscope-global-v1",
  "wvn-jscope-repo-v1",
  "wvn-jbody-v1",
  "wvn-jentry-v1",
  "wvn-jmerkle-v1",
  "wvn-jframe-v1",
  "wvn-jframe-sig-v1",
  "wvn-widx-v1",
  "wvn-tree-v1",
  "wvn-chunk-manifest-v1",
  "wvn-fastcdc-gear-v1",
  "wvn-fc-page-v1",
  "wvn-rev-v1",
  "wvn-intent-v1",
  "wvn-skeleton-v1",
  "wvn-scope-page-v1",
  "wvn-scope-v1",
  "wvn-check-spec-v1",
  "wvn-env-fp-v1",
  "wvn-job-req-v1",
  "wvn-upstream-bind-v1",
  "wvn-coland-v1",
  "wvn-receipt-v1",
  "wvn-settlement-v1",
  "wvn-recover-job-v1",
  "wvn-policy-v1",
  "wvn-release-v1",
  "wvn-bundle-page-v1",
  "wvn-bundle-v1"]

def domains := names.map fun d => d.toUTF8.data.toList

def nonzero (b : UInt8) : Bool := b != 0

theorem registry : domains.length = 37 ∧ domains.Nodup ∧
    domains.all (fun d => d.all nonzero) = true := by
  decide +kernel

def preimage (domain payload : List UInt8) := domain ++ (0::payload)

theorem domainRoundTrip (member : domain ∈ domains) :
    (preimage domain payload).takeWhile nonzero = domain := by
  have all := List.all_eq_true.mp registry.2.2 domain member
  rw [preimage,List.takeWhile_append_of_pos (List.all_eq_true.mp all)]
  simp [nonzero]

theorem separated (left : a ∈ domains) (right : b ∈ domains)
    (eq : preimage a x = preimage b y) : a = b ∧ x = y := by
  have e : a = b := by rw [←domainRoundTrip (payload := x) left,eq,domainRoundTrip right]
  subst b
  exact ⟨rfl,(List.cons.inj (List.append_cancel_left eq)).2⟩

#print axioms decoded
#print axioms canonical
#print axioms unique
#print axioms unsigned
#print axioms mapChildren
#print axioms normalized
#print axioms leading
#print axioms hashTable
#print axioms digestWidth
#print axioms family
#print axioms binding
#print axioms registry
#print axioms domainRoundTrip
#print axioms separated

end Wvn.RecordCbor
