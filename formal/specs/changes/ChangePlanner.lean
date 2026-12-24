import WireCapacity
import GreedyBound
/- PS-CORE-03 and PS-WIRE-TREE-02.
   A Tree budget cannot account for repeated CopyInfo paths. Scan the
   actual encoded edit widths in the supplied order and stop before the
   first row that exceeds either limit. The schedule minimizes page count
   for this order. The empty sequence can always be encoded inline. -/
namespace Wvn.ChangePlanner
open OracleCbor (lead)
open PageAdmission (budget blocked sumAppend total totalEq)
open ScopePaging (width)

def wire (p count bytes : Nat) :=
  (lead 4 3).size + (lead 0 1).size + (lead 0 p).size + (lead 5 count).size + bytes

def allows (p count bytes : Nat) := decide (count ≤ width ∧ wire p count bytes ≤ budget)
def fits (p : Nat) (rs : List Nat) := allows p rs.length rs.sum

theorem smaller (ok : fits j (a ++ xs ++ b) = true) (order : i ≤ j) :
    fits i xs = true := by
  have n := PageAdmission.monotoneHeader (t:=0) order
  have m := PageAdmission.monotoneHeader (t:=5)
    (show xs.length ≤ a.length + xs.length + b.length by omega)
  simp only [fits,allows,decide_eq_true_eq,wire,List.length_append,sumAppend] at *
  omega

theorem earlier (ok : fits j xs = true) (order : i ≤ j) : fits i xs = true := by
  exact smaller (a:=[]) (b:=[]) (by simpa) order

theorem right (ok : fits i (a ++ b) = true) : fits i b = true :=
  smaller (a:=a) (b:=[]) (by simpa) (Nat.le_refl i)

theorem left (ok : fits i (a ++ b) = true) : fits i a = true :=
  smaller (a:=[]) (b:=b) (by simpa) (Nat.le_refl i)

-- One pass over a page, keeping the count and payload bytes in registers.
def rest (p : Nat) : Nat → Nat → List Nat → List Nat
  | _,_,[] => []
  | n,z,x::xs =>
    if allows p (n+1) (z+x) then rest p (n+1) (z+x) xs
    else x::xs

theorem empty : fits p [] = true := by
  have := GreedyBound.header 0 p
  have cap : (lead 4 3).size = 1 ∧ (lead 0 1).size = 1 ∧ (lead 5 0).size = 1 := by decide
  simp only [fits,allows,decide_eq_true_eq,wire,List.length_nil,List.sum_nil,budget,width]
  omega

theorem consumes (p : Nat) (xs acc : List Nat) (ok : fits p acc = true) :
    let tail := rest p acc.length acc.sum xs
    ∃ ys, xs = ys ++ tail ∧ fits p (acc ++ ys) = true ∧
      blocked (fits p) (acc ++ ys) tail = true := by
  induction xs generalizing acc with
  | nil => exact ⟨[],rfl,by simpa,rfl⟩
  | cons x xs ih =>
    have e : fits p (acc ++ [x]) = allows p (acc.length+1) (acc.sum+x) := by
      simp [fits,sumAppend]
    simp only [rest]
    split
    · rename_i h
      obtain ⟨ys,ts,hit,done⟩ := ih (acc ++ [x]) (e.trans h)
      refine ⟨x::ys,?_,?_,?_⟩
      · simp only [List.length_append,List.length_cons,List.length_nil,sumAppend,
          List.sum_cons,List.sum_nil,Nat.add_zero] at ts
        exact congrArg (x :: ·) ts
      · simpa using hit
      · simpa [sumAppend] using done
    · rename_i h
      exact ⟨[],rfl,by simpa,by simp [blocked,e,h]⟩

def suffix (p : Nat) (xs : List Nat) := rest p 0 0 xs

theorem result (p : Nat) (xs : List Nat) :
    ∃ ys, xs = ys ++ suffix p xs ∧ fits p ys = true ∧
      blocked (fits p) ys (suffix p xs) = true := by
  simpa only [suffix,List.length_nil,List.sum_nil,List.nil_append] using consumes p xs [] empty

theorem maximal (ok : fits p a = true) (eq : a ++ r = b ++ t)
    (endPage : blocked (fits p) b t = true) : ∃ lost, r = lost ++ t := by
  rcases List.append_eq_append_iff.mp eq with ⟨u,rfl,rfl⟩ | ⟨u,rfl,rfl⟩
  · exact ⟨u,rfl⟩
  · cases u with
    | nil => exact ⟨[],rfl⟩
    | cons h xs =>
      have one : fits p (b ++ [h]) = true := left (b:=xs) (by simpa using ok)
      simp [blocked,one] at endPage

-- Padding with empty blocks is only a way to express "at most fuel".
def Possible : Nat → Nat → List Nat → Prop
  | 0,_,xs => xs = []
  | fuel+1,p,xs => ∃ a b, xs = a ++ b ∧ fits p a = true ∧ Possible fuel (p+1) b

theorem suffixClosed (ok : Possible fuel p (drop ++ xs)) : Possible fuel p xs := by
  induction fuel generalizing p drop xs with
  | zero =>
    rw [Possible] at *
    exact (List.append_eq_nil_iff.mp ok).2
  | succ fuel ih =>
    rw [Possible] at ok ⊢
    obtain ⟨a,b,eq,head,tail⟩ := ok
    rcases List.append_eq_append_iff.mp eq with ⟨u,rfl,rfl⟩ | ⟨u,rfl,rfl⟩
    · exact ⟨u,b,rfl,right head,tail⟩
    · exact ⟨[],xs,rfl,empty,ih tail⟩

def feasible : Nat → Nat → List Nat → Bool
  | 0,_,xs => xs.isEmpty
  | fuel+1,p,xs => feasible fuel (p+1) (suffix p xs)

theorem precise : feasible fuel p xs = true ↔ Possible fuel p xs := by
  induction fuel generalizing p xs with
  | zero => simp [feasible,Possible]
  | succ fuel ih =>
    rw [feasible,ih,Possible]
    obtain ⟨ys,ts,fit,stop⟩ := result p xs
    constructor
    · exact fun next => ⟨ys,suffix p xs,ts,fit,next⟩
    · rintro ⟨a,b,eq,h,tail⟩
      obtain ⟨u,rfl⟩ := maximal h (eq.symm.trans ts) stop
      exact suffixClosed tail

def schedule : Nat → Nat → List Nat → List (List Nat)
  | 0,_,_ => []
  | _+1,_,[] => []
  | fuel+1,p,x::xs =>
    let left := suffix p (x::xs)
    ((x::xs).take (xs.length+1-left.length)) :: schedule fuel (p+1) left

def legal : Nat → List (List Nat) → Prop
  | _,[] => True
  | p,x::xs => x ≠ [] ∧ fits p x = true ∧ legal (p+1) xs

theorem begins (ok : Possible fuel p (x::xs)) : fits p [x] = true := by
  induction fuel generalizing p with
  | zero => contradiction
  | succ b ih =>
    rw [Possible] at ok
    obtain ⟨a,r,eq,fit,t⟩ := ok
    cases a with
    | nil =>
      simp at eq
      subst r
      exact earlier (ih t) (Nat.le_succ p)
    | cons h hs =>
      obtain ⟨rfl,_⟩ := List.cons.inj eq
      exact left (a:=[x]) (b:=hs) fit

theorem exact (ok : feasible fuel p xs = true) :
    let plan := schedule fuel p xs
    plan.length ≤ fuel ∧ plan.flatten = xs ∧ legal p plan := by
  induction fuel generalizing p xs with
  | zero =>
    simp [feasible] at ok
    simp [schedule,ok,legal]
  | succ b ih =>
    cases xs with
    | nil => simp [schedule,legal]
    | cons x xs =>
      obtain ⟨ys,eq,fit,stop⟩ := result p (x::xs)
      have next := ih (p:=p+1) (xs:=suffix p (x::xs)) ok
      have positive : ys ≠ [] := by
        intro none
        have starts := begins (precise.mp ok)
        rw [none,List.nil_append] at eq
        rw [none,←eq] at stop
        simp [blocked,starts] at stop
      have cut : (x::xs).take (xs.length+1-(suffix p (x::xs)).length) = ys := by
        have counts := congrArg List.length eq
        simp only [List.length_cons,List.length_append] at counts
        rw [show xs.length+1-(suffix p (x::xs)).length = ys.length by omega]
        exact Eq.trans (congrArg (List.take ys.length) eq) (by simp)
      simp only [schedule,cut,List.flatten_cons,List.length_cons,legal,next.2.1]
      exact ⟨Nat.succ_le_succ next.1,eq.symm,positive,fit,next.2.2⟩

theorem representable (legalPlan : legal p ps) (len : ps.length ≤ fuel) :
    Possible fuel p ps.flatten := by
  induction fuel generalizing ps p with
  | zero =>
    have : ps = [] := by simpa using len
    simp [this,Possible]
  | succ b ih =>
    rw [Possible]
    cases ps with
    | nil => exact ⟨[],[],rfl,empty,ih (p:=p+1) (ps:=[]) trivial (by simp)⟩
    | cons a xs =>
      rw [legal] at legalPlan
      exact ⟨a,xs.flatten,rfl,legalPlan.2.1,ih legalPlan.2.2 (by simpa using len)⟩

def accepts (xs : List Nat) := decide (xs.length ≤ 1048576 ∧ total xs ≤ 268435456) && feasible 64 0 xs

theorem exactly :
    accepts xs = true ↔ (xs.length ≤ 1048576 ∧ xs.sum ≤ 268435456) ∧
    ∃ ps, ps.length ≤ 64 ∧ ps.flatten = xs ∧ legal 0 ps := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,totalEq]
  constructor
  · exact fun ok => ⟨ok.1,_,exact ok.2⟩
  · rintro ⟨cap,ps,lim,rfl,admit⟩
    exact ⟨cap,precise.mpr (representable admit lim)⟩

theorem charged (ok : accepts rows = true) :
    rows.length ≤ 1048576 ∧ rows.sum ≤ 268435456 := (exactly.mp ok).1

theorem noOverspend (bad : 268435456 < rows.sum) : accepts rows = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact Nat.not_le.mpr bad (charged ok).2

-- The emitted map is in canonical CBOR order. The schedule uses the
-- decoded RepoPath order, so its per-page byte bill is permutation-invariant.
def emit (p : Nat) (m : ByteArray) :=
  [lead 0 1,lead 0 p,m].foldl (· ++ ·) (lead 4 3)

theorem measured (p : Nat) (perm : xs.Perm ys) (ok : WireCbor.emitMap xs = some m) :
    (emit p m).size = wire p ys.length (ys.map PageAdmission.mass).sum := by
  rw [(WireCbor.mapExact ok).2.2]
  simp only [emit,wire,List.foldl_cons,List.foldl_nil,PageAdmission.append,PageAdmission.totals,
    perm.length_eq,PageAdmission.invariant perm]
  omega

theorem atIndex (admit : legal p (prefixPages ++ rows::tail)) :
    fits (p+prefixPages.length) rows = true := by
  induction prefixPages generalizing p with
  | nil => exact admit.2.1
  | cons x xs ih =>
    rw [List.cons_append,legal] at admit
    have fit := ih admit.2.2
    simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using fit

theorem fitsFrame (ok : accepts rows = true)
    (position : schedule 64 0 rows = before ++ ys.map PageAdmission.mass :: after)
    (perm : xs.Perm ys) (body : WireCbor.emitMap xs = some m) :
    before.length < 64 ∧ (emit before.length m).size ≤ budget ∧
      (emit before.length m).size < CorePack.cap 15 := by
  obtain ⟨len,_,layout⟩ := exact (Bool.and_eq_true_iff.mp ok).2
  rw [position] at len layout
  have fit := atIndex layout
  simp only [Nat.zero_add,fits,allows,List.length_map,decide_eq_true_eq] at fit
  rw [measured _ perm body]
  simp only [List.length_append,List.length_cons] at len
  exact ⟨by omega,fit.2,Nat.lt_of_le_of_lt fit.2 (by decide)⟩

theorem widthCount (ok : accepts rows = true) :
    (schedule 64 0 rows).flatten = rows ∧ (schedule 64 0 rows).length ≤ 64 := by
  have shape := exact (Bool.and_eq_true_iff.mp ok).2
  exact ⟨shape.2.1,shape.1⟩

#print axioms smaller
#print axioms earlier
#print axioms right
#print axioms left
#print axioms empty
#print axioms consumes
#print axioms result
#print axioms maximal
#print axioms suffixClosed
#print axioms precise
#print axioms begins
#print axioms exact
#print axioms representable
#print axioms exactly
#print axioms charged
#print axioms noOverspend
#print axioms measured
#print axioms atIndex
#print axioms fitsFrame
#print axioms widthCount

end Wvn.ChangePlanner
