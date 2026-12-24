import DerivedBounds
import CoreCuts

/- PS-WIRE-PACK-03 and PS-WIRE-DER-01. The position of a symbol
   can be unrepresentable in an otherwise admissible text file.
   Use one repeated 4 MiB chunk. The gear word is independently
   regenerated from the published domain. No large buffer is needed. -/
namespace Wvn.WideSymbol
open FastCDC (Gear State initial completeCuts)
open CoreCuts (scan step select cuts compositional)

def space : UInt8 := 32
def word : UInt64 := 0xb673259a53fe298f
def stable : UInt64 := 0x498cda65ac01d671

def fp : Nat → UInt64
  | 0 => 0
  | n+1 => (fp n <<< 1) + word

set_option maxRecDepth 8192 in
theorem limit : fp 64 = stable ∧ (stable <<< 1) + word = stable ∧
    stable &&& CoreCuts.smallMask ≠ 0 ∧ stable &&& CoreCuts.largeMask ≠ 0 := by decide

theorem settled (long : 64 ≤ n) : fp n = stable := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 64 ≤ n
    · rw [fp,ih h,limit.2.1]
    · rw [show n + 1 = 64 by omega,limit.1]

theorem short (lt : n < 4194304) : select n (fp n) = false := by
  simp only [select,ChunkWire.maximum,ChunkWire.threshold,decide_eq_false_iff_not]
  intro bad
  rcases bad with high|⟨low,mask⟩
  · omega
  · rw [settled (by omega : 64 ≤ n)] at mask
    split at mask
    · exact limit.2.2.1 mask
    · exact limit.2.2.2 mask

def blanks (n : Nat) := List.replicate n space

theorem concat (m n : Nat) : blanks (m+n) = blanks m ++ blanks n := by
  induction m with
  | zero => simp [blanks]
  | succ m ih =>
    unfold blanks at *
    rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih,List.cons_append]

theorem more (n : Nat) : blanks (n+1) = blanks n ++ [space] := by
  exact concat n 1

theorem run (gear : g space = word) (lt : n < 4194304) (seen : List Nat) :
    scan g ⟨0,0,seen⟩ (blanks n) = ⟨n,fp n,seen⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [more,compositional,ih (by omega)]
    change step g ⟨n,fp n,seen⟩ space = _
    simp only [step,gear,show (fp n <<< 1) + word = fp (n+1) by rfl,short lt, Bool.false_eq_true,if_false]

theorem block (gear : g space = word) (seen : List Nat) :
    scan g ⟨0,0,seen⟩ (blanks 4194304) = ⟨0,0,4194304::seen⟩ := by
  rw [more,compositional,run gear (by decide)]
  change step g ⟨4194303,fp 4194303,seen⟩ space = _
  simp only [step,select,ChunkWire.maximum,Nat.le_refl,true_or,decide_true,if_true]

theorem repeats (gear : g space = word) (n : Nat) :
    scan g initial (blanks (4194304*n)) = ⟨0,0,List.replicate n 4194304⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, concat,
      compositional,ih,block gear,List.replicate_succ]

theorem suffix (g : Gear) (s : State) (tail : List UInt8)
    (lt : s.count + tail.length < 262144) :
    (scan g s tail).emitted = s.emitted ∧ (scan g s tail).count = s.count + tail.length := by
  induction tail generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at lt
    have advance : step g s x = ⟨s.count+1,(s.fp <<< 1)+g x,s.emitted⟩ := by
      simp only [step,select,ChunkWire.maximum,ChunkWire.threshold]
      rw [if_neg]
      simp only [decide_eq_true_eq]
      omega
    change (scan g (step g s x) xs).emitted = _ ∧ (scan g (step g s x) xs).count = _
    obtain ⟨a,b⟩ := ih (step g s x) (by rw [advance]; dsimp; omega)
    rw [a,b,advance,List.length_cons]
    exact ⟨rfl,by dsimp; omega⟩

def tailBytes := "fn f() {}\n".toUTF8.data.toList

def file (blocks : Nat) := blanks (4194304*blocks) ++ tailBytes

theorem offsets : (blanks (4194304*1024)).length = 2^32 ∧ tailBytes.length = 10 ∧
    DerivedBounds.representable 1 (2^32+3) (2^32+4) = true := by
  exact ⟨List.length_replicate,by decide,by decide⟩

theorem admitted (gear : g space = word) : (cuts g (file 1024)).length = 1025 ∧
    (cuts g (file 1024)).length ≤ 16384 ∧ (file 1024).length = 4294967306 := by
  have h := suffix g ⟨0,0,List.replicate 1024 4194304⟩ tailBytes
    (by change 0 + tailBytes.length < _; rw [offsets.2.1]; decide)
  have size : (cuts g (file 1024)).length = 1025 := by
    rw [cuts,file,compositional,repeats gear,completeCuts,h.1,h.2]
    simp only [offsets.2.1,Nat.zero_add,if_neg (show (10:Nat) ≠ 0 by decide),List.length_append,
      List.length_reverse,List.length_replicate,List.length_singleton]
  exact ⟨size,by omega,by rw [file,List.length_append,offsets.1,offsets.2.1]⟩

#print axioms limit
#print axioms settled
#print axioms short
#print axioms concat
#print axioms more
#print axioms run
#print axioms block
#print axioms repeats
#print axioms suffix
#print axioms offsets
#print axioms admitted

end Wvn.WideSymbol
