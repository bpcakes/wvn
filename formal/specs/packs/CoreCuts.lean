import FastCDC

/- PS-WIRE-PACK-03. Reuse the authenticated gear table and byte counter.
   The auxiliary small-mask regression has a different cut law. -/
namespace Wvn.CoreCuts
open ChunkWire (threshold maximum pieces Cut)
open FastCDC (Gear State initial invariant start completeCuts add rev)
def smallMask : UInt64 := 0x003fd90f03530000
def largeMask : UInt64 := 0x0007d90f03530000

def select (n : Nat) (fp : UInt64) :=
  decide (maximum ≤ n ∨ (threshold ≤ n ∧
    (fp &&& (if n < 1048576 then smallMask else largeMask)) = 0))

def step (g : Gear) (s : State) (b : UInt8) : State :=
  let n := s.count+1
  let fp := (s.fp <<< 1) + g b
  if select n fp then ⟨0,0,n::s.emitted⟩ else ⟨n,fp,s.emitted⟩

def scan (g : Gear) (s : State) (bs : List UInt8) := bs.foldl (step g) s


def cuts (g : Gear) : Cut := fun bs => completeCuts (scan g initial bs)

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


theorem atMinimum : select 262143 0 = false ∧ select 262144 0 = true := by decide
theorem switches : select 1048575 0x0008000000000000 = false ∧
    select 1048576 0x0008000000000000 = true := by decide
theorem forceLast : select 4194303 0xffffffffffffffff = false ∧
    select 4194304 0xffffffffffffffff = true := by decide

theorem maxBytes (xs : List Nat) (ok : ∀ n ∈ xs, n ≤ maximum) : xs.sum ≤ xs.length * maximum := by
  induction xs with
  | nil => simp
  | cons n xs ih =>
    obtain ⟨le,k⟩ := List.forall_mem_cons.mp ok
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    have := ih k
    omega

theorem fileLimit (h : (cuts gear bs).length ≤ pieces) : bs.length ≤ 68719476736 := by
  have cap := maxBytes (cuts gear bs) (fun n mem => ((allPieces gear bs).1 n mem).2)
  rw [countBytes] at cap
  unfold pieces at h
  unfold maximum at cap
  omega

theorem tooLarge {bs : List UInt8} (gear : Gear) (h : 68719476736 < bs.length) :
    pieces < (cuts gear bs).length := by
  exact Nat.lt_of_not_ge (fun fit => (Nat.not_lt_of_le (fileLimit fit)) h)

def width (f : UInt64) := ((List.range 64).filter fun i => f.toNat.testBit i).length

theorem population : width smallMask = 21 ∧ width largeMask = 18 := by decide

#print axioms nextCut
#print axioms advance
#print axioms compositional
#print axioms consumed
#print axioms countBytes
#print axioms allPieces
#print axioms splitInvariant
#print axioms atMinimum
#print axioms switches
#print axioms forceLast
#print axioms maxBytes
#print axioms fileLimit
#print axioms tooLarge
#print axioms population

end Wvn.CoreCuts
