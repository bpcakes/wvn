import OracleCbor
import PackBytes
namespace Wvn.OracleArgs
open OracleCbor

def nat : Value → Option Nat
  | .nat x => some x
  | _ => none

def signed : Value → Option Int
  | .nat x => some (Int.ofNat x)
  | .neg x => some (Int.negSucc x)
  | _ => none

def flag : Value → Option Bool
  | .flag x => some x
  | _ => none

def bytes : Value → Option ByteArray
  | .bytes s => some s
  | _ => none

def octets (v : Value) : Option PackBytes.Bytes := do
  return (← bytes v).toList.map UInt8.toFin

def vector {α : Type} (f : Value → Option α) : Value → Option (List α)
  | .array xs => xs.mapM f
  | _ => none

def optional {α : Type} (f : Value → Option α) : Value → Option (Option α)
  | .null => some none
  | x => (f x).map some

def numbers := vector nat
def count := optional nat
def pair : Value → Option (Nat × Nat)
  | .array [.nat i,.nat j] => some (i,j)
  | _ => none
theorem optionalZero : count .null = some none ∧ count (.nat 0) = some (some 0) :=
  ⟨rfl,rfl⟩

theorem rejectFlags (n : Nat) : flag (.nat n) = none ∧ nat (.flag true) = none := ⟨rfl,rfl⟩

#print axioms optionalZero
#print axioms rejectFlags

end Wvn.OracleArgs
