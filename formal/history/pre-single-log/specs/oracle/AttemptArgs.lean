import LiveAttempt
import OracleArgs
/- sharded MUT-QUE-03. Report the guarded write and its exact stack delta.
   Also return the outcome of counting the incoming authenticated row
   with the reuse veto disabled as a negative control. -/
namespace Wvn.AttemptArgs
open OracleCbor OracleArgs AttemptLedger

def record : Value → Option Record
  | .array [k,.nat base,.nat check,.nat digest,.nat attempt,.flag passed] =>
    return ⟨⟨← entryKey k,base,check,digest,attempt⟩,passed⟩
  | _ => none

def result (key : Option QueueAdmission.Key) (t : FailureSet.Target) (tip : Nat)
    (b c : Bool) (ledger : Ledger) (r : Record)
    (logs : List QueueDependencies.Owner) (queue : List QueueDependencies.Entry) : Value :=
  if Unique ledger then
    match LiveAttempt.events key t tip b c ledger r logs queue with
    | none => .null
    | some events =>
      let (xs,fire) := LiveAttempt.update key t tip b c ledger r
      let entered := (LiveAttempt.update key t tip b false ledger r).2
      .array [.array (xs.map fun x => .nat x.fields.attempt),.flag fire,.flag (pass t xs),
        .flag entered,.array (events.map fun e => .array [.nat e.id,.flag e.repair])]
  else .null

def bindingBytes (bs : ByteArray) : Option WireSettlement.Binding := do
  let q ← WireSettlement.binding (← ProtocolCbor.read bs)
  guard q.valid
  return q

def bound (bs : ByteArray) : Option FailureSet.Fields := do
  return AttemptProof.project AttemptProof.symbols (← bindingBytes bs)

def stored : Value → Option Record
  | .array [.bytes bs,.flag passed] => return ⟨← bound bs,passed⟩
  | _ => none

-- Each issued key binds the original wire value. The current SQLite
-- context supplies the five live entry fields plus the predecessor and
-- Check policy. The two Tree IDs here are inert because matching the
-- actual execution to the issued request is a premise of this operation.
def wireRun (w issuer expected : ByteArray) (active : Value) (base : ByteArray)
    (retries : Nat) (healthy reusable verified : Bool) (ledger : Value) : Value :=
  (do
    let issued ← WireSettlement.origin (← ProtocolCbor.read issuer)
    let q ← bindingBytes expected
    guard (issued.valid && decide (base.size = 32))
    let a ← optional (fun x => do bound (← bytes x)) active
    let f := AttemptProof.project AttemptProof.symbols q
    let rows ← vector stored ledger
    guard (Unique rows)
    let t : FailureSet.Target := ⟨f.entry,f.baseRev,f.check,f.digest,0,0,retries⟩
    let test (c : Bool) := LiveAttempt.signed (fun _ _ _ => verified) issued
      AttemptProof.symbols q w (a.map FailureSet.Fields.entry) t (WireAtoms.octets base) healthy c rows
    let (next,fires) := test reusable
    return Value.array [.flag (decide (next.length > rows.length)),.flag fires,.flag (test false).2]
  : Option Value).getD .null

theorem boundEqual (x : bound a = some f) (y : bound b = some f) :
    ∃ q, bindingBytes a = some q ∧ bindingBytes b = some q := by
  simp [bound,Option.bind_eq_some_iff] at x y
  obtain ⟨q,h,rfl⟩ := x
  obtain ⟨q',h',same⟩ := y
  exact ⟨q,h,(AttemptProof.concrete.mp same) ▸ h'⟩

theorem corrupt (bad : ¬ Unique xs) : result k t tip b c xs r logs queue = .null := by
  simp [result,bad]

theorem blocked (u : Unique xs) (failed : r.passed = false) :
    ∃ attempted, result k t tip b true xs r logs queue = .array [
      .array (xs.map fun x => .nat x.fields.attempt),.flag false,.flag (pass t xs),
      .flag attempted,.array []] := by
  have veto : LiveAttempt.update k t tip b true xs r = (xs,false) := by
    simp [LiveAttempt.update,fresh,failed]
  have no := LiveAttempt.quiet (logs := logs) (queue := queue)
    (show (LiveAttempt.update k t tip b true xs r).2 = false from congrArg Prod.snd veto)
  simp [result,u,no,veto]

#print axioms boundEqual
#print axioms corrupt
#print axioms blocked
end Wvn.AttemptArgs
