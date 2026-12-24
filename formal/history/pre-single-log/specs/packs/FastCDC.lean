import ChunkWire
/- sharded WIRE-PACK-03. The mask is selected by the number of bytes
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

def smallMask : UInt64 := 0x0003d90f03530000
def largeMask : UInt64 := 0x0000d90f03530000

def select (n : Nat) (fp : UInt64) :=
  decide (maximum ≤ n ∨ (threshold ≤ n ∧
    (fp &&& (if n < 1048576 then smallMask else largeMask)) = 0))

structure State where
  count : Nat
  fp : UInt64
  emitted : List Nat

def initial : State := ⟨0,0,[]⟩

def step (g : Gear) (s : State) (b : UInt8) : State :=
  let n := s.count+1
  let fp := (s.fp <<< 1) + g b
  if select n fp then ⟨0,0,n::s.emitted⟩ else ⟨n,fp,s.emitted⟩

def scan (g : Gear) (s : State) (bs : List UInt8) := bs.foldl (step g) s

def completeCuts (s : State) := s.emitted.reverse ++ (if s.count = 0 then [] else [s.count])

def cuts (g : Gear) : Cut := fun bs => completeCuts (scan g initial bs)

def invariant (s : State) := s.count < maximum ∧ (s.count = 0 → s.fp = 0) ∧
  ∀ n ∈ s.emitted, threshold ≤ n ∧ n ≤ maximum

theorem start : invariant initial := by simp [invariant,initial,maximum]

theorem nextCut : (step g s b).count = 0 ↔
    maximum ≤ s.count+1 ∨ (threshold ≤ s.count+1 ∧ (((s.fp <<< 1) + g b) &&&
    (if s.count+1 < 1048576 then smallMask else largeMask)) = 0) := by
  simp only [step]
  split <;> simp_all [select]

theorem advance (ok : invariant s) (g : Gear) (b : UInt8) :
    invariant (step g s b) ∧
    (step g s b).emitted.sum + (step g s b).count = s.emitted.sum + s.count+1 := by
  obtain ⟨lt,_,bounded⟩ := ok
  simp only [step]
  split <;> rename_i cut <;> simp only [select,decide_eq_true_eq] at cut
  · simp only [invariant,List.forall_mem_cons,List.sum_cons]
    unfold threshold maximum at *
    refine ⟨⟨by omega,fun _ => trivial,⟨by omega,by omega⟩,bounded⟩,by omega⟩
  · simp only [invariant]
    refine ⟨⟨by omega,fun h => False.elim (by omega),bounded⟩,by omega⟩

theorem compositional (a b : List UInt8) :
    scan g s (a++b) = scan g (scan g s a) b := List.foldl_append

theorem consumed (ok : invariant s) (bs : List UInt8) :
    invariant (scan g s bs) ∧
    (scan g s bs).emitted.sum + (scan g s bs).count = s.emitted.sum+s.count+bs.length := by
  induction bs generalizing s with
  | nil => exact ⟨ok,rfl⟩
  | cons b bs ih =>
    obtain ⟨valid,eq⟩ := advance ok g b
    obtain ⟨h,n⟩ := ih valid
    exact ⟨h,by rw [show scan g s (b::bs) = scan g (step g s b) bs from rfl,n,eq,List.length_cons]; omega⟩

theorem add (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem rev (a : List Nat) : a.reverse.sum = a.sum := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [add,ih,Nat.add_comm]

theorem countBytes (g : Gear) (bs : List UInt8) : (cuts g bs).sum = bs.length := by
  have n := (consumed (g:=g) start bs).2
  simp only [initial,List.sum_nil,Nat.zero_add] at n
  unfold cuts completeCuts
  rw [add,rev]
  split <;> simp_all [initial]

theorem allPieces (g : Gear) (bs : List UInt8) :
    (∀ n ∈ cuts g bs, 0 < n ∧ n ≤ maximum) ∧
    (∀ n ∈ (cuts g bs).dropLast, threshold ≤ n) := by
  obtain ⟨lt,_,bound⟩ := (consumed (g:=g) start bs).1
  have pos : 0 < threshold := by decide
  unfold cuts completeCuts
  split
  · simp only [List.append_nil]
    constructor
    · intro n h
      have limits := bound n (List.mem_reverse.mp h)
      omega
    · intro n h
      exact (bound n (List.mem_reverse.mp (List.dropLast_subset _ h))).1
  · constructor
    · intro n h
      simp only [List.mem_append,List.mem_reverse,List.mem_singleton] at h
      rcases h with prev | rfl
      · have limits := bound n prev
        omega
      · omega
    · simp only [List.dropLast_concat,List.mem_reverse]
      exact fun n h => (bound n h).1

theorem splitInvariant {g : Gear} (s : State) (a b : List UInt8) :
    completeCuts (scan g s (a++b)) = completeCuts (scan g (scan g s a) b) :=
  congrArg completeCuts (compositional a b)

def read (get : Resolve) (d : Hash) (g : Gear) (raw : ByteArray) := do
  assemble get d (cuts g) (← parse raw)

theorem manifest {get : Resolve} (yes : read get d g raw = some bytes) :
    ∃ m : Manifest, ProtocolCbor.Canonical raw m.wire ∧ good m = true ∧
      bytes.length = m.size ∧ d bytes = m.whole ∧ cuts g bytes = m.chunks.map Piece.size ∧
      ∃ ps : List (List UInt8), bytes = ps.flatten ∧ ps.map List.length = m.chunks.map Piece.size ∧
        ps.map d = m.chunks.map Piece.id := by
  obtain ⟨m,parsed,built⟩ := Option.bind_eq_some_iff.mp yes
  exact ⟨m,(accepts.mp parsed).1,(accepts.mp parsed).2,complete built⟩

theorem exhaustion {get : Resolve} {m : Manifest} (known : parse raw = some m)
    (many : pieces < (cuts g bytes).length) : read get d g raw ≠ some bytes := by
  intro yes
  simp [read,known] at yes
  have h := (complete yes).2.2.1
  rw [h,List.length_map] at many
  exact Nat.not_lt_of_le (budget (accepts.mp known).2).2.1 many

#print axioms primitive
#print axioms start
#print axioms nextCut
#print axioms advance
#print axioms compositional
#print axioms consumed
#print axioms add
#print axioms rev
#print axioms countBytes
#print axioms allPieces
#print axioms splitInvariant
#print axioms manifest
#print axioms exhaustion
end Wvn.FastCDC
