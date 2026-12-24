import DeleteAuthority
import LogOrder

/- PS-CORE-04. 26 Crockford digits encode the big-endian
   concatenation of the writer epoch and an unsigned 64-bit serial.
   An epoch-local serial is issued before any PUT. Losing that volatile serial requires a new writer epoch.
   Neither a wall clock nor a probabilistic uniqueness premise is used. -/
namespace Wvn.IncarnationCode
open LogBounds

def alphabet := "0123456789ABCDEFGHJKMNPQRSTVWXYZ".toList
def digit (i : Fin 32) := alphabet[i.val]?.getD '0'

theorem digits : ∀ i : Fin 32, WireFields.crockford (digit i) = true ∧
    alphabet.idxOf (digit i) = i.val := by decide +kernel

def render : Nat → Nat → List Char
  | 0,_ => []
  | n+1,x => digit ⟨x%32,Nat.mod_lt _ (by decide)⟩ :: render n (x/32)

def parse : List Char → Nat
  | [] => 0
  | c::xs => alphabet.idxOf c + 32 * parse xs

theorem shape (n x : Nat) :
    (render n x).length = n ∧ (render n x).all WireFields.crockford = true := by
  induction n generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨len,good⟩ := ih (x/32)
    simp only [render,List.length_cons,len,List.all_cons,(digits _).1,good]
    exact ⟨trivial,rfl⟩

theorem recover (limit : x < 32^n) : parse (render n x) = x := by
  induction n generalizing x with
  | zero => simp at limit; simp [render,parse]; omega
  | succ n ih =>
    rw [Nat.pow_succ] at limit
    have le : x/32 < 32^n := by omega
    rw [render,parse,(digits _).2,ih le]
    exact Nat.mod_add_div x 32

def U : Nat := 18446744073709551616
def code (e a : Nat) := e * U + a
def name (e a : Nat) := String.mk (render 26 (code e a)).reverse

def read (s : String) :=
  let v := parse s.toList.reverse
  (v / U,v % U)

theorem legal (e a : Nat) : WireFields.ulid (name e a) = true := by
  obtain ⟨le,he⟩ := shape 26 (code e a)
  simp [name,WireFields.ulid,le,he]

theorem topBit (epoch : e < M) (serial : a < U) : code e a < 2^127 := by
  unfold code U
  unfold M at epoch
  unfold U at serial
  omega

theorem firstAlphabet : ∀ i : Fin 32, i.val < 4 →
    "0123".toList.contains (digit i) = true := by decide +kernel

theorem leadingBound (n : Nat) (h : x < 4 * 32^n) :
    ∃ c, (render (n+1) x).reverse.head? = some c ∧ "0123".toList.contains c = true := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at h
    exact ⟨_,rfl,firstAlphabet _ (show x%32 < 4 by omega)⟩
  | succ n ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc] at h
    obtain ⟨c,head,bit⟩ := ih (x := x/32) (by omega)
    rw [render,List.reverse_cons,List.head?_append,head]
    exact ⟨c,rfl,bit⟩

theorem fixedShape (epoch : e < M) (serial : a < U) :
    RecordCbor.fixed (name e a) = true := by
  obtain ⟨c,h,bit⟩ := leadingBound 25 (x := code e a) (topBit epoch serial)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨legal e a,?_⟩
  change (render 26 (code e a)).reverse.head?.any _ = true
  rw [h]
  exact bit

theorem roundTrip (epoch : e < M) (serial : a < U) : read (name e a) = (e,a) := by
  have fit : 2^127 ≤ 32^26 := by decide
  have view : (name e a).toList = (render 26 (code e a)).reverse := rfl
  simp only [read,view,List.reverse_reverse,
    recover (Nat.lt_of_lt_of_le (topBit epoch serial) fit),Prod.mk.injEq]
  unfold code U
  unfold U at serial
  omega

theorem noCollision (one : e < M) (two : a < U) (three : f < M) (four : b < U)
    (same : name e a = name f b) : e = f ∧ a = b := by
  simpa only [roundTrip one two,roundTrip three four,Prod.mk.injEq] using congrArg read same

def validFor (e : Nat) (key : String) :=
  let (epoch,seq) := read key
  decide (epoch = e ∧ 0 < e ∧ e < M ∧ 0 < seq ∧ seq < U ∧ name e seq = key)

theorem accepted (ok : validFor e key = true) :
    0 < e ∧ e < M ∧ ∃ a, 0 < a ∧ a < U ∧ key = name e a := by
  simp only [validFor,decide_eq_true_eq] at ok
  exact ⟨ok.2.1,ok.2.2.1,_,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2.symm⟩

theorem representable (pos : 0 < e) (ep : e < M) (one : 0 < a) (lt : a < U) :
    validFor e (name e a) = true := by
  simp [validFor,roundTrip ep lt,pos,ep,one,lt]

theorem maxSerial : read (name 1 (U-1)) = (1,U-1) := roundTrip (by decide) (by decide)

structure State where
  epoch : Nat
  issued : Nat
  deriving DecidableEq

def bounded (s : State) := 0 < s.epoch ∧ s.epoch < M ∧ s.issued < U

def fresh (s : State) : Option (State × String) := do
  guard (0 < s.epoch ∧ s.epoch < M)
  guard (s.issued+1 < U)
  let next := s.issued+1
  return (⟨s.epoch,next⟩,name s.epoch next)

theorem alloc (ok : fresh s = some (t,idStr)) :
    bounded t ∧ t.epoch = s.epoch ∧ t.issued = s.issued+1 ∧ idStr = name t.epoch t.issued := by
  simp [fresh,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨h,lt,rfl,rfl⟩ := ok
  exact ⟨⟨h.1,h.2,lt⟩,rfl,rfl,rfl⟩

def used (s : State) (i : String) :=
  ∃ e a, 0 < e ∧ e < M ∧ 0 < a ∧ a < U ∧ i = name e a ∧
    (e < s.epoch ∨ (e = s.epoch ∧ a ≤ s.issued))

theorem newName (ok : fresh s = some (t,i)) : ¬used s i ∧ used t i ∧ RecordCbor.fixed i = true := by
  obtain ⟨⟨p,le,n⟩,same,inc,rfl⟩ := alloc ok
  refine ⟨?_,⟨_,_,p,le,by omega,n,rfl,Or.inr ⟨rfl,Nat.le_refl _⟩⟩,fixedShape le n⟩
  rintro ⟨e,a,_,he,_,ha,h,early⟩
  obtain ⟨rfl,rfl⟩ := noCollision le n he ha h
  omega

theorem takeover (step : LogOrder.step c h = some next) (claim : h.tags = [1]) (live : 0 < c.len)
    (epoch : s.epoch = c.epoch) (mem : used s i) : used ⟨next.epoch,0⟩ i := by
  obtain ⟨e,a,pe,he,pa,ha,idStr,prev⟩ := mem
  refine ⟨e,a,pe,he,pa,ha,idStr,Or.inl ?_⟩
  rcases LogOrder.handover step live with ⟨_,_,inc,_⟩ | ⟨no,_⟩
  · exact show e < next.epoch by omega
  · simp [claim] at no

theorem sameEpochReset : fresh ⟨1,0⟩ = some (⟨1,1⟩,name 1 1) ∧
    used ⟨1,1⟩ (name 1 1) := by
  have ex : fresh ⟨1,0⟩ = some (⟨1,1⟩,name 1 1) := by decide +kernel
  exact ⟨ex,(newName ex).2.1⟩

#print axioms digits
#print axioms shape
#print axioms recover
#print axioms legal
#print axioms topBit
#print axioms firstAlphabet
#print axioms leadingBound
#print axioms fixedShape
#print axioms roundTrip
#print axioms noCollision
#print axioms accepted
#print axioms representable
#print axioms maxSerial
#print axioms alloc
#print axioms newName
#print axioms takeover
#print axioms sameEpochReset

end Wvn.IncarnationCode
