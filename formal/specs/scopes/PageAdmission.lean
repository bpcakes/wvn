import ScopePaging
import JournalCbor
import CorePack

/- PS-WIRE-CHK-02. Slice the semantic raw-path order before sorting each
   page map for CBOR. Verify greedy E first, then D with E fixed. Each column
   carries the complete per-row encoded byte length, including the key. -/
namespace Wvn.PageAdmission
open ScopePaging (width enough)
open OracleCbor (lead)
abbrev Pair := ByteArray × ByteArray
def mass (x : Pair) := x.1.size + x.2.size
def bytes (p e d entries listings : Nat) :=
  (lead 4 4).size + (lead 0 1).size + (lead 0 p).size +
    (lead 5 e).size + entries + (lead 4 d).size + listings

theorem append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  simp [ByteArray.size,ByteArray.append,ByteArray.copySlice]

theorem totals (xs : List Pair) (init : ByteArray) :
    (xs.foldl (fun bs x => bs ++ x.1 ++ x.2) init).size =
      init.size + (xs.map mass).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,append,List.map_cons,List.sum_cons,mass]; omega

theorem array (xs : List ByteArray) (init : ByteArray) :
    (xs.foldl (· ++ ·) init).size = init.size + (xs.map ByteArray.size).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,append,List.map_cons,List.sum_cons]; omega

theorem invariant {xs ys : List Pair} (perm : xs.Perm ys) :
    (xs.map mass).sum = (ys.map mass).sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ a b => exact a.trans b

def emit (p : Nat) (m : ByteArray) (ds : List ByteArray) :=
  [lead 0 1,lead 0 p,m,ds.foldl (· ++ ·) (lead 4 ds.length)].foldl (· ++ ·) (lead 4 4)

theorem measured (p : Nat) (ds : List ByteArray) (perm : xs.Perm ys)
    (ok : WireCbor.emitMap xs = some m) :
    (emit p m ds).size =
      bytes p ys.length ds.length (ys.map mass).sum (ds.map ByteArray.size).sum := by
  rw [(WireCbor.mapExact ok).2.2]
  simp only [emit,bytes,List.foldl_cons,List.foldl_nil,append,totals,array,
    perm.length_eq,invariant perm]
  omega

def budget := 25165824
def pages := 64
abbrev Slice := List Nat × List Nat

-- Use a tail-recursive accumulator for columns up to 65,536 rows.
theorem addRows (xs : List Nat) (init : Nat) :
    xs.foldl (· + ·) init = init + xs.sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,List.sum_cons]; omega

def total (xs : List Nat) := xs.foldl (· + ·) 0
theorem totalEq (xs : List Nat) : total xs = xs.sum := by simp [total,addRows]

def fits (p : Nat) (e d : List Nat) :=
  decide (e.length ≤ width ∧ d.length ≤ width ∧ bytes p e.length d.length (total e) (total d) ≤ budget)

def blocked (test : List Nat → Bool) (taken left : List Nat) :=
  match left with
  | [] => true
  | x :: _ => !(test (taken ++ [x]))

def entries (xs : List Slice) := xs.flatMap Prod.fst
def dirs (xs : List Slice) := xs.flatMap Prod.snd
def valid (p : Nat) (e d : List Nat) (tail : List Slice) :=
  (!e.isEmpty || !d.isEmpty) && fits p e d &&
  blocked (fun more => fits p more []) e (entries tail) &&
  blocked (fits p e) d (dirs tail)

def greedy : Nat → List Slice → Bool
  | _,[] => true
  | p,(es,ds)::tail => valid p es ds tail && greedy (p+1) tail

def admit (e d : Nat) (xs : List Slice) :=
  enough e d && decide (0 < d ∧ 1 ≤ xs.length ∧ xs.length ≤ pages ∧
    (entries xs).length = e ∧ (dirs xs).length = d) && greedy 0 xs

theorem exact (ok : admit e d blocks = true) :
    1 ≤ blocks.length ∧ blocks.length ≤ 64 ∧ (entries blocks).length = e ∧
    (dirs blocks).length = d ∧ greedy 0 blocks = true := by
  simp only [admit,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.2.2.1,ok.1.2.2.2.1,ok.1.2.2.2.2.1,ok.1.2.2.2.2.2,ok.2⟩

theorem each (ok : greedy p (start ++ (e,d)::tail) = true) :
    valid (p+start.length) e d tail = true := by
  induction start generalizing p with
  | nil => simpa [greedy] using (Bool.and_eq_true_iff.mp ok).1
  | cons a xs ih =>
    rcases a with ⟨a,b⟩
    rw [List.cons_append,greedy] at ok
    rw [List.length_cons,show p + (xs.length + 1) = p+1+xs.length by omega]
    exact ih (Bool.and_eq_true_iff.mp ok).2

theorem full (ok : valid p e d tail = true) :
    fits p e d = true ∧
    (∀ x xs, entries tail = x::xs → fits p (e ++ [x]) [] = false) ∧
    (∀ x xs, dirs tail = x::xs → fits p e (d ++ [x]) = false) := by
  simp only [valid,Bool.and_eq_true] at ok
  refine ⟨ok.1.1.2,?_,?_⟩
  · intro x xs eq
    simpa [blocked,eq] using ok.1.2
  · intro x xs eq
    simpa [blocked,eq] using ok.2

-- Account for count headers changing at 24, 256 and 65,536. A page
-- passing the verifier fits both the tighter schema and the frame cap.
theorem checked (ok : valid p (ys.map mass) (ds.map ByteArray.size) tail = true)
    (perm : xs.Perm ys) (encoded : WireCbor.emitMap xs = some m) :
    (emit p m ds).size ≤ budget ∧ (emit p m ds).size < CorePack.cap 14 := by
  have fit := (full ok).1
  simp only [fits,totalEq,List.length_map,decide_eq_true_eq] at fit
  rw [measured p ds perm encoded]
  exact ⟨fit.2.2,Nat.lt_of_le_of_lt fit.2.2 (by decide)⟩

theorem noEmpty (ok : valid p e d tail = true) : e ≠ [] ∨ d ≠ [] := by
  simp [valid] at ok
  exact ok.1.1.1

theorem loopSize (xs : List UInt8) (bs : ByteArray) :
    (List.toByteArray.loop xs bs).size = bs.size + xs.length := by
  induction xs generalizing bs with
  | nil => simp [List.toByteArray.loop]
  | cons h t ih =>
    rw [List.toByteArray.loop,ih,List.length_cons]
    have push : (bs.push h).size = bs.size + 1 := by simp [ByteArray.size,ByteArray.push]
    omega

theorem dataSize (xs : List UInt8) : xs.toByteArray.size = xs.length := by
  rw [List.toByteArray,loopSize]
  exact Nat.zero_add _

theorem monotoneHeader (a : i ≤ j) :
    (lead t i).size ≤ (lead t j).size := by
  have sizes (n : Nat) : (lead t n).size =
      if n < 24 then 1 else if n < 256 then 2 else if n < 65536 then 3
      else if n < 4294967296 then 5 else 9 := by
    have short (n m : Nat) : (OracleCbor.bigEndian n m).size = n := by
      simp [OracleCbor.bigEndian,dataSize]
    by_cases h : n < 24
    · simp [lead,h,dataSize]
    by_cases k : n < 256
    · simp [lead,h,k,append,short,dataSize]
    by_cases s : n < 65536
    · simp [lead,h,k,s,append,short,dataSize]
    by_cases b : n < 4294967296 <;> simp [lead,h,k,s,b,append,short,dataSize]
  rw [sizes,sizes]
  repeat' first | omega | split

theorem sumAppend (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih,Nat.add_assoc]

theorem smaller {e d a b : List Nat}
    (ok : fits p (e ++ a) (d ++ b) = true) : fits p e d = true := by
  have he := monotoneHeader (t := 5) (show e.length ≤ e.length+a.length by omega)
  have hd := monotoneHeader (t := 4) (show d.length ≤ d.length+b.length by omega)
  simp only [fits,totalEq,bytes,decide_eq_true_eq,List.length_append,sumAppend] at *
  omega

theorem prefixEqual (test : List Nat → Bool)
    (down : ∀ a b, test (a ++ b) = true → test a = true)
    (eq : a ++ r = b ++ s) (left : test a = true) (right : test b = true)
    (aStop : blocked test a r = true) (bStop : blocked test b s = true) : a = b := by
  have noMore (x y rest : List Nat) (f : test (x ++ y) = true)
      (stop : blocked test x (y ++ rest) = true) : y = [] := by
    cases y with
    | nil => rfl
    | cons h t =>
      have fitsOne := down (x ++ [h]) t (by simpa using f)
      simp [blocked,fitsOne] at stop
  rcases List.append_eq_append_iff.mp eq with ⟨u,rfl,rfl⟩ | ⟨u,rfl,rfl⟩
  · rw [noMore _ _ _ right aStop,List.append_nil]
  · rw [noMore _ _ _ left bStop,List.append_nil]

theorem determined (a : greedy p xs = true) (b : greedy p ys = true)
    (e : entries xs = entries ys) (d : dirs xs = dirs ys) : xs = ys := by
  induction xs generalizing ys p with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rcases y with ⟨y,z⟩
      have ne := noEmpty (p := p) (e := y) (d := z) (tail := ys) (Bool.and_eq_true_iff.mp b).1
      simp [entries,dirs] at e d
      simp_all
  | cons x xs ih =>
    rcases x with ⟨x,u⟩
    cases ys with
    | nil =>
      have ne := noEmpty (p := p) (e := x) (d := u) (tail := xs) (Bool.and_eq_true_iff.mp a).1
      simp [entries,dirs] at e d
      simp_all
    | cons y ys =>
      rcases y with ⟨y,v⟩
      change x ++ entries xs = y ++ entries ys at e
      change u ++ dirs xs = v ++ dirs ys at d
      simp only [greedy,valid,Bool.and_eq_true] at a b
      have front (es ds : List Nat) (h : fits p es ds = true) : fits p es [] = true :=
        smaller (a := []) (b := ds) (by simpa)
      have ex := prefixEqual (fun z => fits p z [])
        (fun _ _ h => smaller (b := []) h) e (front _ _ a.1.1.1.2) (front _ _ b.1.1.1.2)
        a.1.1.2 b.1.1.2
      subst y
      have dx := prefixEqual (fits p x)
        (fun _ _ h => smaller (a := []) (by simpa using h)) d a.1.1.1.2 b.1.1.1.2 a.1.2 b.1.2
      subst v
      rw [ih a.2 b.2 (List.append_cancel_left e) (List.append_cancel_left d)]

-- Root has 8,192 five-byte symlinks with 4,096-byte targets.
-- The old fixed-count layout would generate a 33,701,900-byte member.
theorem boundary :
    bytes 0 6126 0 (4108*6126) 0 ≤ budget ∧
    budget < bytes 0 6127 0 (4108*6127) 0 ∧
    bytes 1 (8192-6126) 1 (4108*(8192-6126)) (5+6*8192) ≤ budget ∧
    ScopePaging.pageBytes 8192 = 33701900 := by decide

#print axioms append
#print axioms totals
#print axioms array
#print axioms invariant
#print axioms measured
#print axioms addRows
#print axioms totalEq
#print axioms exact
#print axioms each
#print axioms full
#print axioms checked
#print axioms noEmpty
#print axioms loopSize
#print axioms dataSize
#print axioms monotoneHeader
#print axioms sumAppend
#print axioms smaller
#print axioms prefixEqual
#print axioms determined
#print axioms boundary

end Wvn.PageAdmission
