import ReceiptWire
/- sharded WIRE-CHK-03 and sharded MUT-CHK-03. Report shape and binding are
   independent from the persistent local ledger that permits signing. -/
namespace Wvn.RecoverWire
open WireCbor WireFields WireSettlement

inductive State where
  | running
  | never
  | settled (kind code : Nat) (clean : Bool)
  deriving DecidableEq

def payload : Data → Option State
  | .array [.nat 0,.array []] => some .running
  | .array [.nat 1,.array [.flag true]] => some .never
  | .array [.nat 2,.array [.nat t,.nat code,.flag clean]] => do
    guard (t ≤ 2 ∧ code < 2^32 ∧ (t = 0 → code = 0) ∧ (t = 1 → 0 < code))
    return .settled t code clean
  | _ => none

theorem permanent : payload d = some .never ↔ d = .array [.nat 1,.array [.flag true]] := by
  constructor
  · intro h
    fun_cases payload d <;> simp [payload,guard,Option.bind_eq_some_iff] at h ⊢
  · rintro rfl; rfl

theorem result (ok : payload x = some (.settled t code clean)) :
    t ≤ 2 ∧ code < 2^32 ∧ (t = 0 → code = 0) ∧ (t = 1 → 0 < code) := by
  fun_cases payload x <;> simp [payload,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨bounds,rfl,rfl,rfl⟩ := ok
  exact ⟨bounds.1,bounds.2.1,bounds.2.2.1,fun t => Nat.pos_of_ne_zero (bounds.2.2.2 t)⟩

def read (verify : Verify) (o : Origin) (wire : ByteArray) : Option State := do
  let .array [.bytes raw,.bytes sig] ← ProtocolCbor.read wire | none
  guard (1 ≤ raw.size ∧ raw.size ≤ 8192 ∧ sig.size = 64 ∧
    verify o.signer (preimage .recovery raw) sig = true)
  let .array [.nat 1,job,t,x] ← ProtocolCbor.read raw | none
  guard (sql t = true ∧ o.valid = true ∧ origin job = some o)
  payload x

theorem signedOrigin (ok : read verify o wire = some st) :
    ∃ raw sig t x, ProtocolCbor.Canonical wire (envelope raw sig) ∧
      (1 ≤ raw.size ∧ raw.size ≤ 8192 ∧ sig.size = 64 ∧
        verify o.signer (preimage .recovery raw) sig = true) ∧
      ProtocolCbor.Canonical raw (.array [.nat 1,o.wire,t,x]) ∧
      sql t = true ∧ o.valid = true ∧ payload x = some st := by
  simp [read,Option.bind_eq_some_iff] at ok
  obtain ⟨_,env,rest⟩ := ok
  split at rest
  · simp [guard,Option.bind_eq_some_iff] at rest
    obtain ⟨size,_,doc,more⟩ := rest
    split at more
    · simp [Option.bind_eq_some_iff] at more
      obtain ⟨⟨t,v,key⟩,answer⟩ := more
      refine ⟨_,_,_,_,ProtocolCbor.exact.mp env,size,?_,t,v,answer⟩
      rw [originInverse key]; exact ProtocolCbor.exact.mp doc
    · contradiction
  · contradiction

def stopped : State → Bool
  | .running => false
  | .never => true
  | .settled _ _ clean => clean

structure Attempt where
  repo : String
  kind : Nat
  key : String
  attempt : Nat
  deriving DecidableEq

def key (o : Origin) : Attempt := ⟨o.repo,o.kind,o.key,o.attempt⟩

abbrev Ledger := Attempt → Option State

inductive Event where
  | launch (o : Origin)
  | query (o : Origin)
  | finish (o : Origin) (kind exit : Nat) (clean : Bool)
  | reboot

def store (s : Ledger) (o : Origin) (st : State) : Ledger :=
  fun i => if i = key o then some st else s i

-- A query of an unissued launch commits the tombstone before the reply.
-- A power cut before the commit leaves no signed reply.
def step (s : Ledger) : Event → Ledger
  | .launch o => if s (key o) = none then store s o .running else s
  | .query o => if s (key o) = none then store s o .never else s
  | .finish o t n c => if s (key o) = some .running then store s o (.settled t n c) else s
  | .reboot => s

def finalState : State → Prop
  | .running => False
  | _ => True

theorem remains (h : (s : Ledger) i = some st) (done : finalState st) (e : Event) : step s e i = some st := by
  have neq : st ≠ .running := by intro eq; cases eq; exact done
  cases e with
  | reboot => exact h
  | launch o | query o | finish o _ _ _ =>
    by_cases same : i = key o
    · subst i; simp [step,h,neq]
    · simp [step]; split <;> simp [store,same,h]

theorem permanentAfter (h : (s : Ledger) i = some st) (done : finalState st) (es : List Event) :
    es.foldl step s i = some st := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (remains h done e)

theorem neverLaunch (empty : (s : Ledger) (key o) = none) (same : key late = key o) (xs : List Event) :
    step (xs.foldl step (step s (.query o))) (.launch late) = xs.foldl step (step s (.query o)) := by
  have locked : step s (.query o) (key o) = some .never := by simp [step,store,empty]
  rw [step,same,permanentAfter locked (by simp [finalState]) xs]
  simp

theorem incompatible (h : (s : Ledger) (key o) = some (.settled 1 exit c)) (xs : List Event)
    (same : key r = key o) : xs.foldl step s (key r) ≠ some .never := by
  rw [same,permanentAfter h (by simp [finalState]) xs]
  simp

theorem reverseOrder (h : (s : Ledger) (key o) = some .never) (xs : List Event)
    (same : key r = key o) : xs.foldl step s (key r) ≠ some (.settled t n c) := by
  rw [same,permanentAfter h (by simp [finalState]) xs]
  simp

#print axioms permanent
#print axioms result
#print axioms signedOrigin
#print axioms remains
#print axioms permanentAfter
#print axioms neverLaunch
#print axioms incompatible
#print axioms reverseOrder
end Wvn.RecoverWire
