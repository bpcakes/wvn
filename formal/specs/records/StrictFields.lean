import LogSchemas

/- PS-CORE-01, PS-CORE-03, PS-WIRE-LOG-05. Type checks apply to
   the decoded CBOR constructors, including embedded commands. -/
namespace Wvn.StrictFields
open WireCbor (Data)
open LogBounds (M)
open RecordCbor SignedRecords

theorem scalar :
    num low high (.flag v) = false ∧ flag (.nat n) = false ∧
    tagged fields' (.array [.flag v,payload]) = false := by
  exact ⟨rfl,rfl,rfl⟩

theorem label :
    LogSchemas.inspect (.array [s,.flag v,b]) = none := rfl

theorem utf8 : counted low high (.text s) = true ↔
    low ≤ s.toUTF8.size ∧ s.toUTF8.size ≤ high := by simp [counted]

theorem above (n : Nat) (bound : M ≤ n) :
    integer (.nat n) = false ∧ positive (.nat n) = false := by
  simp [integer,positive,num,M] at *
  omega

theorem enrolled (ok : LogSchemas.queueOp (.array [.nat 0,.array
    [.nat n,b,c,h,parent,.array [gid,.bytes nonce,.nat width,d]]]) = true) :
    1 ≤ n ∧ n < M ∧ nonce.size = 32 ∧ 2 ≤ width ∧ width ≤ 16 := by
  simp [LogSchemas.queueOp,tagged,fields,tuple,RecordCbor.optional,positive,num,SignedRecords.bytes,M] at ok
  unfold M
  omega

theorem oldExit :
    LogSchemas.queueOp (.array [.nat 2,.array [b,c,n,reason,removed]]) = false := by
  simp [LogSchemas.queueOp,tagged,fields,tuple]

#print axioms scalar
#print axioms label
#print axioms utf8
#print axioms above
#print axioms enrolled
#print axioms oldExit
end Wvn.StrictFields
