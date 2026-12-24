import ChunkWire
/- PS-WIRE-PACK-03. The mask is selected by the number of bytes
   consumed in this chunk, including the byte just added. Reset before
   the next byte. Only the authenticated GEAR table is an input. -/
namespace Wvn.FastCDC
open ChunkWire

abbrev Gear := UInt8 → UInt64

def input (b : UInt8) := "wvn-fastcdc-gear-v1".toUTF8.push 0 |>.push b

def little : List UInt8 → UInt64
  | [] => 0
  | x::xs => x.toUInt64 + (little xs <<< 8)

def table (raw : ByteArray) : Gear := fun b =>
  let offset := 8*b.toNat
  little (raw.extract offset (offset+8)).toList

def generated (digest : ByteArray → ByteArray) : Gear := fun b =>
  little ((digest (input b)).extract 0 8).toList

theorem primitive (h : ∀ b : UInt8, raw.extract (8*b.toNat) (8*b.toNat+8) =
    (digest (input b)).extract 0 8) : table raw = generated digest := by
  funext b
  simp [generated,table,h]

structure State where
  count : Nat
  fp : UInt64
  emitted : List Nat

def initial : State := ⟨0,0,[]⟩

def completeCuts (s : State) := s.emitted.reverse ++ (if s.count = 0 then [] else [s.count])
def invariant (s : State) := s.count < maximum ∧ (s.count = 0 → s.fp = 0) ∧
  ∀ n ∈ s.emitted, threshold ≤ n ∧ n ≤ maximum

theorem start : invariant initial := by simp [invariant,initial,maximum]

theorem add (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem rev (a : List Nat) : a.reverse.sum = a.sum := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [add,ih,Nat.add_comm]

#print axioms primitive
#print axioms start
#print axioms add
#print axioms rev

end Wvn.FastCDC
