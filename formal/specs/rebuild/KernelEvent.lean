import SignedRecords
/- PS-PROJ-00. A single ordinal and writer epoch. The test projection
   carries two states, model identities and arguments. Only the envelope
   has normative status. Primitives supply the state commitments. -/
namespace Wvn.KernelEvent
open RecordCbor
open WireCbor (Data)

def machines : List String := ["LogAppenderMachine",
  "FailoverCheckpointMachine",
  "IdentityTokenMachine",
  "PackRedactionMachine",
  "CheckSettlementMachine",
  "ParallelMergeTrainMachine",
  "ReleaseBisectMachine",
  "BundleVerifyMachine"]

structure Stamp where
  ordinal : Nat
  epoch : Nat

def legal (s : Stamp) :=
  decide (s.ordinal < LogBounds.M - 2 ∧ 0 < s.epoch ∧ s.epoch ≤ s.ordinal + 1)

def follows (a b : Stamp) :=
  decide (a.ordinal ≤ b.ordinal ∧ a.epoch ≤ b.epoch ∧
    b.epoch - a.epoch ≤ b.ordinal - a.ordinal)

theorem oneEpoch (h : follows a b = true) (same : a.ordinal = b.ordinal) :
    a.epoch = b.epoch := by
  simp only [follows,decide_eq_true_eq] at h
  omega

theorem transitive (x : follows a b = true) (y : follows b c = true) :
    follows a c = true := by
  simp only [follows,decide_eq_true_eq] at *
  omega

def describes (code : Nat) (before after : ByteArray) :=
  if code = 0 then decide (before.data ≠ after.data) else code == 1 && decide (before.data = after.data)

theorem stutters : describes 1 a b = true ↔ a = b := by cases a; cases b; simp [describes]

theorem action : describes 0 a b = true ↔ a ≠ b := by cases a; cases b; simp [describes]

abbrev Query := Nat × ByteArray × ByteArray

def matchesPoint (known : List Query) (state : ByteArray) : Data → Bool
  | .array [.nat alg,.bytes id] =>
    digest (.array [.nat alg,.bytes id]) &&
      known.any fun q => q.1 == alg && q.2.1.data == state.data && q.2.2.data == id.data
  | _ => false

def check (known : List Query) : Data → Bool
  | .array [.nat 1,.nat n,.nat e,.text name,.array [.nat k,label],p,q,
      .map [(.text "args",.array []),(.text "after",post),(.text "before",pre),
            (.text "cfg_sha256",.text cfg),(.text "tla_sha256",.text tla)]] =>
    let ok := legal ⟨n,e⟩ && machines.contains name && segment label &&
      cfg.utf8ByteSize == 64 && tla.utf8ByteSize == 64
    match JournalCbor.encodeAt 32 pre, JournalCbor.encodeAt 32 post with
    | some a,some b => ok && describes k a b && matchesPoint known a p && matchesPoint known b q
    | _,_ => false
  | _ => false

def inspect (known : List Query) (raw : ByteArray) := (decode raw).any (check known)

theorem canonicalEvent (ok : inspect points raw = true) :
    ∃ d, JournalCbor.encodeAt 32 d = some raw ∧ check points d = true := by
  cases h : decode raw with
  | none => simp [inspect,h] at ok
  | some d => exact ⟨d,(canonical h).1,by simpa [inspect,h] using ok⟩

#print axioms oneEpoch
#print axioms transitive
#print axioms stutters
#print axioms action
#print axioms canonicalEvent

end Wvn.KernelEvent
