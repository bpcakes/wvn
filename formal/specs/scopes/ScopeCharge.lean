import GreedyBound
/- PS-WIRE-TREE-01 and PS-WIRE-CHK-02. A selected leaf is charged its
   path and inline payload once. Each incoming child name is charged to
   the parent directory listing once. Use byte lengths after NFC, and
   occurrences after DAG expansion. ScopeMaterial rejects conflicts. -/
namespace Wvn.ScopeCharge
open PageAdmission (budget entries dirs greedy admit)
open OracleCbor (lead)

inductive Leaf where
  | file (digestWidth size : Nat)
  | link (targetBytes : Nat)
  | git (oidWidth : Nat)

def Leaf.valid : Leaf → Prop
  | .file w _ => w = 32 ∨ w = 48 ∨ w = 64
  | .link n => 1 ≤ n ∧ n ≤ 4096
  | .git n => n = 20 ∨ n = 32

def Leaf.charge : Leaf → Nat
  | .file .. => 80
  | .link n => n + 32
  | .git _ => 64

def str (n : Nat) := (lead 3 n).size+n

-- [tag,[payload]]. File has a two-field digest, boolean and u64.
def Leaf.payload : Leaf → Nat
  | .file w size => 3 + 2 + (lead 2 w).size + w + 1 + (lead 0 size).size
  | .link n => 3 + (lead 2 n).size + n
  | .git n => 3 + 2 + (lead 2 n).size + n

theorem leafCost {l : Leaf} (ok : l.valid) : l.payload ≤ l.charge + 10 ∧ l.payload ≤ 4108 := by
  cases l with
  | file w n =>
    have := GreedyBound.header 0 n
    have := GreedyBound.header 2 w
    simp only [Leaf.valid,Leaf.charge,Leaf.payload] at *
    omega
  | link n =>
    have := GreedyBound.header 2 n
    simp only [Leaf.valid,Leaf.charge,Leaf.payload] at *
    omega
  | git n =>
    have := GreedyBound.header 2 n
    simp only [Leaf.valid,Leaf.charge,Leaf.payload] at *
    omega

abbrev File := Nat × Leaf
abbrev Dir := Nat × List Nat

def fileCost (f : File) := str f.1 + f.2.payload
def fileBill (f : File) := f.1 + f.2.charge
def validFile (f : File) := f.1 ≤ 4096 ∧ f.2.valid

def dirCost (d : Dir) :=
  1 + (if d.1 = 0 then 1 else str d.1) +
  (lead 4 d.2.length).size + (d.2.map str).sum
def dirBill (d : Dir) := d.1 + d.2.sum
def validDir (d : Dir) :=
  d.1 ≤ 4096 ∧ d.2.length ≤ 65536 ∧ ∀ n ∈ d.2, n ≤ 255

theorem file (ok : validFile f) : fileCost f ≤ 9000 ∧ fileCost f ≤ fileBill f + 19 := by
  have h := leafCost ok.2
  have a := ok.1
  have := GreedyBound.header 3 f.1
  unfold fileCost str fileBill
  omega

theorem names (xs : List Nat) (ok : ∀ n ∈ xs, n ≤ 255) :
    (xs.map str).sum ≤ 264*xs.length ∧ (xs.map str).sum ≤ xs.sum + 9*xs.length := by
  induction xs with
  | nil => simp
  | cons n xs ih =>
    have h := ih (fun y m => ok y (List.mem_cons_of_mem _ m))
    have cap := ok n List.mem_cons_self
    have := GreedyBound.header 3 n
    simp only [List.map_cons,List.sum_cons,List.length_cons,str]
    omega

theorem short (n : Nat) (small : n ≤ 255) : str n ≤ 257 := by
  have short (n m : Nat) : (OracleCbor.bigEndian n m).size = n := by
    simp [OracleCbor.bigEndian,PageAdmission.dataSize]
  by_cases a : n < 24
  · simp [str,OracleCbor.lead,a,PageAdmission.dataSize]; omega
  have b : n < 256 := by omega
  simp [str,OracleCbor.lead,a,b,short,PageAdmission.append,PageAdmission.dataSize]
  omega

theorem shortNames (xs : List Nat) (ok : ∀ n ∈ xs, n ≤ 255) :
    (xs.map str).sum ≤ 257*xs.length := by
  induction xs with
  | nil => simp
  | cons n xs ih =>
    have h := ih (fun y m => ok y (List.mem_cons_of_mem _ m))
    have cap := short n (ok n List.mem_cons_self)
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem directory (ok : validDir d) :
    dirCost d ≤ 17000000 ∧ dirCost d ≤ dirBill d + (19 + 9*d.2.length) := by
  obtain ⟨len,card,ns⟩ := ok
  have h := (names d.2 ns).2
  have k := shortNames d.2 ns
  have a := GreedyBound.header 3 d.1
  have b := GreedyBound.header 4 d.2.length
  unfold dirCost dirBill
  rw [show str d.1 = (lead 3 d.1).size + d.1 from rfl]
  split <;> omega

theorem aggregate (xs : List α) (measure bill count : α → Nat)
    (bound : ∀ x ∈ xs, measure x ≤ bill x + count x) :
    (xs.map measure).sum ≤ (xs.map bill).sum + (xs.map count).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun y m => bound y (List.mem_cons_of_mem _ m))
    have b := bound x List.mem_cons_self
    simp only [List.map_cons,List.sum_cons]
    omega

structure Selected (fs : List File) (ds : List Dir) : Prop where
  files : fs.length ≤ 1048576
  dirs : ds.length ≤ 1048576
  root : ds ≠ []
  leaves : ∀ f ∈ fs, validFile f
  lists : ∀ d ∈ ds, validDir d
  names : (ds.map (fun d => d.2.length)).sum ≤ fs.length + ds.length
  paid : (fs.map fileBill).sum + (ds.map dirBill).sum ≤ 268435456

theorem within (s : Selected fs ds) :
    GreedyBound.within (fs.map fileCost) (ds.map dirCost) := by
  have f := aggregate fs fileCost fileBill (fun _ => 19)
    (fun x m => (file (s.leaves x m)).2)
  have d := aggregate ds dirCost dirBill (fun x => 19 + 9*x.2.length)
    (fun x m => (directory (s.lists x m)).2)
  have n (xs : List Dir) :
      (xs.map (fun d => 19 + 9*d.2.length)).sum = 19*xs.length + 9*(xs.map (fun d => d.2.length)).sum := by
    induction xs <;> simp [*,Nat.left_distrib] <;> omega
  have k (xs : List File) : (xs.map (fun _ => 19)).sum = 19*xs.length := by
    induction xs <;> simp [*,Nat.left_distrib,Nat.add_comm]
  rw [n] at d
  rw [k] at f
  simp only [GreedyBound.within,List.length_map,GreedyBound.rowsBound,List.mem_map,
    GreedyBound.cost,List.ne_nil_iff_length_pos]
  refine ⟨s.files,s.dirs,by simpa using List.length_pos_iff.mpr s.root,?_,?_,?_⟩
  · rintro _ ⟨x,m,rfl⟩; exact (file (s.leaves x m)).1
  · rintro _ ⟨x,m,rfl⟩; exact (directory (s.lists x m)).1
  · have := s.names
    have := s.paid
    omega

theorem pagesFit (s : Selected fs ds) :
    ∃ ps, entries ps = fs.map fileCost ∧ dirs ps = ds.map dirCost ∧
      admit fs.length ds.length ps = true ∧
      ∀ qs, entries qs = fs.map fileCost → dirs qs = ds.map dirCost →
        greedy 0 qs = true → ps = qs := by
  simpa only [List.length_map] using GreedyBound.sufficient (within s)

#print axioms leafCost
#print axioms file
#print axioms names
#print axioms short
#print axioms shortNames
#print axioms directory
#print axioms aggregate
#print axioms within
#print axioms pagesFit

end Wvn.ScopeCharge
