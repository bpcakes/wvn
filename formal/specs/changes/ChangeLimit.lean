import ChangePlanner

/- PS-CORE-03. Count-limited pages can precede byte-limited pages.
   All lengths here include the two encoded map fields, before the
   page and map headers charged by ChangePlanner. -/
namespace Wvn.ChangeLimit
open ScopePaging (width)
open PageAdmission (budget sumAppend blocked)
open ChangePlanner

def paid := 25065000
def rowLimit := 100000

-- A conservative width for all five variants, with nine bytes per
-- CBOR head. The largest term can hold a 4096-byte symlink. Each
-- of 16 positive sides also carries its own origin.
def str (n : Nat) := 9+n
def path := str 4096
def digest := 9+9+str 64
def copy := 9+digest+path
def term := 27 + max (2*digest+2+9) (max (str 4096) (18+str 32))
def origin := 9+str 128+digest+9+str 256
def variants :=
  [2*digest+2+9+copy+digest, str 4096+copy, 18+str 32, term+9+16*(9+term+origin), 0]

theorem ceiling : ∀ n ∈ variants, path+27+n ≤ rowLimit := by
  simp [variants,path,str,digest,copy,term,origin,rowLimit]

def pagesFor (xs : List Nat) := (xs.length-1)/width + xs.sum/paid + 1

theorem upper (count : xs.length ≤ 1048576) (cap : xs.sum ≤ 268435456) :
    pagesFor xs ≤ 26 := by
  unfold pagesFor width paid
  omega

theorem stop (h : blocked (fits p) ys (n::more) = true) (small : n ≤ rowLimit) :
    width ≤ ys.length ∨ paid ≤ ys.sum := by
  by_cases full : width ≤ ys.length
  · exact Or.inl full
  right
  have large := GreedyBound.header 0 p
  have count := GreedyBound.header 5 (ys.length+1)
  have fixed : (OracleCbor.lead 4 3).size = 1 ∧ (OracleCbor.lead 0 1).size = 1 := by decide
  simp only [blocked,Bool.not_eq_true',fits,allows,decide_eq_false_iff_not,
    wire,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,sumAppend,
    List.sum_nil,List.sum_cons,budget] at h
  unfold rowLimit at small
  unfold paid
  omega

theorem progress (blockedHere : blocked (fits p) ys (n::more) = true) (small : n ≤ rowLimit) :
    pagesFor (n::more) + 1 ≤ pagesFor (ys ++ (n::more)) := by
  have s := stop blockedHere small
  simp only [pagesFor, List.length_append,List.length_cons,sumAppend,List.sum_cons]
  unfold width paid at *
  omega

theorem packable (room : pagesFor xs ≤ fuel) (rows : ∀ x ∈ xs, x ≤ rowLimit) :
    feasible fuel p xs = true := by
  induction fuel generalizing p xs with
  | zero => simp [pagesFor] at room
  | succ n ih =>
    rw [feasible]
    obtain ⟨ys,eq,_,stop⟩ := result p xs
    cases t : suffix p xs with
    | nil =>
      apply precise.mpr
      exact representable (p:=p+1) (ps:=[]) trivial (by simp)
    | cons h more =>
      rw [t] at eq stop
      rw [eq] at rows room
      have sub : ∀ x ∈ h::more, x ≤ rowLimit := fun _ m => rows _ (List.mem_append_right _ m)
      have dec := progress stop (sub _ List.mem_cons_self)
      exact ih (by omega) sub

theorem enough (count : xs.length ≤ 1048576) (cap : xs.sum ≤ 268435456)
    (rows : ∀ x ∈ xs, x ≤ rowLimit) :
    accepts xs = true ∧ ∃ ps, ps.length ≤ 26 ∧ ps.flatten = xs ∧ legal 0 ps := by
  have len := upper count cap
  refine ⟨?_,_,exact (packable (p:=0) len rows)⟩
  have possible := packable (p:=0) (fuel:=64) (xs:=xs) (by omega) rows
  simpa only [accepts,PageAdmission.totalEq,possible,Bool.and_true,decide_eq_true_eq]
    using And.intro count cap

theorem prefixPages (ok : legal p ps) (n : Nat) :
    legal p (ps.take n) ∧ legal (p+n) (ps.drop n) := by
  induction n generalizing p ps with
  | zero => simpa [legal]
  | succ n ih =>
    cases ps with
    | nil => simp [legal]
    | cons h xs =>
      obtain ⟨ne,fit,rest⟩ := ok
      obtain ⟨a,b⟩ := ih rest
      rw [List.take_succ_cons,List.drop_succ_cons,show p+(n+1)=p+1+n by omega]
      exact ⟨⟨ne,fit,a⟩,b⟩

theorem perPage (ok : legal p ps) :
    ps.flatten.length ≤ width*ps.length ∧ ps.flatten.sum ≤ budget*ps.length := by
  induction ps generalizing p with
  | nil => simp
  | cons h xs ih =>
    obtain ⟨_,fit,rest⟩ := ok
    have totals := ih rest
    simp only [fits,allows,wire,decide_eq_true_eq] at fit
    simp only [List.flatten_cons,List.length_append,sumAppend,List.length_cons,Nat.mul_succ]
    omega

-- With all paths the same byte length, encoded and decoded key order
-- coincide. At most 15 full pages can precede the expensive suffix.
theorem orderBound (ok : legal p ps) (eq : ps.flatten = cheap ++ heavy)
    (first : 15*width ≤ cheap.length) (last : k*budget < heavy.sum) :
    k+16 ≤ ps.length := by
  obtain ⟨front,back⟩ := prefixPages ok 15
  have before := (perPage front).1
  have after := (perPage back).2
  rw [List.length_take] at before
  rw [List.length_drop] at after
  have tape : (ps.take 15).flatten ++ (ps.drop 15).flatten = cheap ++ heavy := by
    rw [←List.flatten_append,List.take_append_drop,eq]
  rcases List.append_eq_append_iff.mp tape with ⟨z,l,r⟩|⟨z,l,r⟩
  · rw [r,sumAppend] at after
    unfold budget at *
    omega
  · rw [l,List.length_append] at before
    unfold width at before first
    have zero := List.length_eq_zero_iff.mp (show z.length = 0 by omega)
    rw [zero,List.nil_append] at r
    rw [r] at last
    unfold budget at *
    omega

theorem orderedLower (ok : legal p ps) (eq : ps.flatten = cheap ++ heavy)
    (first : 15*width ≤ cheap.length) (last : 2*budget < heavy.sum) :
    18 ≤ ps.length := orderBound ok eq first last

theorem repeatedSum (n v : Nat) : (List.replicate n v).sum = n*v := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]

theorem byteExample :
    15*65536 + 65536 = 1048576 ∧ 15*65536*14 + 65536*1042 = 82051072 ∧
    82051072 ≤ 268435456 ∧ 2*budget < 65536*1042 ∧
    fits 14 (List.replicate 65536 14) = true := by
  simp only [fits,List.length_replicate,repeatedSum]
  decide

-- Unused fuel cannot change the greedy split once the list is exhausted.
theorem padding (ok : feasible fuel p xs = true) (extra : Nat) :
    schedule (fuel + extra) p xs = schedule fuel p xs := by
  induction fuel generalizing p xs with
  | zero =>
    simp [feasible] at ok
    cases extra <;> simp [schedule,ok]
  | succ k ih =>
    rw [Nat.succ_add]
    cases xs with
    | nil => simp [schedule]
    | cons h t =>
      rw [feasible] at ok
      simp only [schedule,ih ok]

theorem greedyUpper (count : xs.length ≤ 1048576) (cap : xs.sum ≤ 268435456)
    (rows : ∀ x ∈ xs, x ≤ rowLimit) :
    (schedule 64 0 xs).length ≤ 26 := by
  have enoughFuel := packable (p:=0) (upper count cap) rows
  rw [show 64 = 26+38 by decide,padding enoughFuel 38]
  exact (ChangePlanner.exact enoughFuel).1

-- The first 60 directories lose 16,384 leaves apiece. Sixteen new
-- directories each gain 4,096 symlinks. All keys are 10 ASCII bytes.
-- Target bytes are 16 components of 240 bytes with 15 slash separators.
-- Keep the counts as inputs. A concrete global list would be
-- allocated at startup even for oracle requests about unrelated rules.
def editRuns (removed added : Nat) := List.replicate removed 14 ++ List.replicate added 3873

theorem target :
    60 * 16384 = 983040 ∧ 16 * 4096 = 65536 ∧
    16*240 + 15 = 3855 ∧ 3855 + 18 = 3873 ∧ 3855 ≤ 4096 ∧
    65536*(10+3855) + 16*(3+4096*6) + 16*3 = 253689952 ∧
    253689952 + 17*32 ≤ 268435456 := by decide

theorem chargedWitness :
    (editRuns 983040 65536).length = 1048576 ∧ (editRuns 983040 65536).sum = 267583488 ∧
    (∀ x ∈ (editRuns 983040 65536), x ≤ rowLimit) := by
  simp only [editRuns,List.length_append,List.length_replicate,
    sumAppend,repeatedSum,List.mem_append,List.mem_replicate,rowLimit]
  refine ⟨trivial,trivial,?_⟩
  intro x h
  omega

theorem lowerWitness (ok : legal p ps) (eq : ps.flatten = (editRuns 983040 65536)) : 26 ≤ ps.length := by
  apply orderBound (cheap:=List.replicate 983040 14) (heavy:=List.replicate 65536 3873) (k:=10) ok eq
  · rw [List.length_replicate]
    decide
  · rw [repeatedSum]
    decide

theorem tight :
    accepts (editRuns 983040 65536) = true ∧ (schedule 64 0 (editRuns 983040 65536)).length = 26 ∧
    (∀ ps, legal 0 ps → ps.flatten = (editRuns 983040 65536) → 26 ≤ ps.length) := by
  obtain ⟨len,vol,small⟩ := chargedWitness
  have count := Nat.le_of_eq len
  have cap : (editRuns 983040 65536).sum ≤ 268435456 := Nat.le_trans (Nat.le_of_eq vol) (by decide)
  have OK := (enough count cap small).1
  obtain ⟨_,eq,valid⟩ := ChangePlanner.exact (Bool.and_eq_true_iff.mp OK).2
  exact ⟨OK,Nat.le_antisymm (greedyUpper count cap small) (lowerWitness valid eq),
    fun _ legalPlan flat => lowerWitness legalPlan flat⟩

#print axioms ceiling
#print axioms upper
#print axioms stop
#print axioms progress
#print axioms packable
#print axioms enough
#print axioms prefixPages
#print axioms perPage
#print axioms orderBound
#print axioms orderedLower
#print axioms repeatedSum
#print axioms byteExample
#print axioms padding
#print axioms greedyUpper
#print axioms target
#print axioms chargedWitness
#print axioms lowerWitness
#print axioms tight

end Wvn.ChangeLimit
