import SealCoverage
/- sharded WIRE-CTL-09. Only tagged ShardId keys are authoritative. The
   first bit is the negative-control result with text-only keys. -/
namespace Wvn.CutVector
open WireCbor WireFields JournalFrame

structure Member where
  repo : String
  created : Nat
  cursor : Nat

abbrev Cell := Option String × Nat

def wanted (n : Nat) (rs : List Member) : List Cell :=
  (none,n) :: (rs.filter fun r => decide (r.created < n)).map fun r => (some r.repo,r.cursor)

theorem control : (none,t) ∈ wanted n rs ↔ t = n := by simp [wanted]

theorem repo {id : String} : (some id,t) ∈ wanted n rs ↔
    ∃ r ∈ rs, r.created < n ∧ r.repo = id ∧ r.cursor = t := by
  simp [wanted,and_assoc]

-- Match unordered cut coordinates without repeated linear scans.
def byRepo (x y : String) := decide (x ≤ y)

def unique (xs : List String) : Bool :=
  adjacent (fun x y => decide (x ≤ y ∧ x ≠ y)) (xs.mergeSort byRepo)

theorem uniqueExact (xs : List String) : unique xs = true ↔ xs.Nodup := by
  have monotone : ∀ a b c : String, byRepo a b = true → byRepo b c = true → byRepo a c = true := by
    intro a b c
    simp only [byRepo,decide_eq_true_eq]
    exact String.le_trans
  have total : ∀ a b, (byRepo a b || byRepo b a) = true := by
    simpa [byRepo] using String.le_total
  have increasing : (xs.mergeSort byRepo).Pairwise (fun a b => a ≤ b) := by
    simpa [byRepo] using List.sorted_mergeSort monotone total xs
  have chain : ∀ a b c : String, decide (a ≤ b ∧ a ≠ b) = true →
      decide (b ≤ c ∧ b ≠ c) = true → decide (a ≤ c ∧ a ≠ c) = true := by
    simp only [decide_eq_true_eq]
    intro a b c ab bc
    refine ⟨String.le_trans ab.1 bc.1, ?_⟩
    rintro rfl
    exact ab.2 (String.le_antisymm ab.1 bc.1)
  unfold unique
  rw [allPairs chain]
  simp only [decide_eq_true_eq,List.pairwise_and_iff,increasing,true_and]
  exact (List.mergeSort_perm xs byRepo).nodup_iff

def keyLE : Option String → Option String → Bool
  | none,_ => true
  | some _,none => false
  | some x,some y => decide (x ≤ y)

theorem keyTrans (a b c : Option String) :
    keyLE a b = true → keyLE b c = true → keyLE a c = true := by
  cases a <;> cases b <;> cases c <;> simp [keyLE]
  exact String.le_trans

theorem keyTotal (a b : Option String) : (keyLE a b || keyLE b a) = true := by
  cases a <;> cases b <;> simp [keyLE,String.le_total]

theorem keyUnique (a b : Option String) :
    keyLE a b = true → keyLE b a = true → a = b := by
  cases a <;> cases b <;> simp [keyLE]
  exact String.le_antisymm

-- The secondary order by cursor makes this comparison exact even for
-- arbitrary lists with repeated keys, independently of CBOR admission.
def byCell (a b : Cell) :=
  keyLE a.1 b.1 && decide (a.1 = b.1 → a.2 ≤ b.2)

theorem cellTrans (a b c : Cell) :
    byCell a b = true → byCell b c = true → byCell a c = true := by
  simp only [byCell,Bool.and_eq_true,decide_eq_true_eq]
  intro ab bc
  refine ⟨keyTrans _ _ _ ab.1 bc.1, fun eq => ?_⟩
  have first := keyUnique _ _ ab.1 (eq.symm ▸ bc.1)
  exact Nat.le_trans (ab.2 first) (bc.2 (first.symm.trans eq))

theorem cellTotal (a b : Cell) : (byCell a b || byCell b a) = true := by
  have total := keyTotal a.1 b.1
  by_cases eq : a.1 = b.1
  · rw [eq] at total
    simp at total
    simp [byCell,eq,total,Nat.le_total]
  · simpa [byCell,eq,Ne.symm eq] using total

theorem cellUnique (a b : Cell) : byCell a b = true → byCell b a = true → a = b := by
  simp only [byCell,Bool.and_eq_true,decide_eq_true_eq]
  intro ab ba
  have same := keyUnique _ _ ab.1 ba.1
  exact Prod.ext same (Nat.le_antisymm (ab.2 same) (ba.2 same.symm))

theorem sortedUnique {xs ys : List Cell}
    (a : xs.Pairwise (fun x y => byCell x y = true))
    (b : ys.Pairwise (fun x y => byCell x y = true)) (p : xs.Perm ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at p
    | cons y ys =>
      rw [List.pairwise_cons] at a b
      have same : x = y := by
        have m1 := p.mem_iff.mp (List.mem_cons_self (a := x) (l := xs))
        have m2 := p.mem_iff.mpr (List.mem_cons_self (a := y) (l := ys))
        rcases List.mem_cons.mp m1 with e | right
        · exact e
        rcases List.mem_cons.mp m2 with e | left
        · exact e.symm
        exact cellUnique x y (a.1 y left) (b.1 x right)
      subst y
      exact congrArg (List.cons x) (ih a.2 b.2 p.cons_inv)

def sameCells (xs ys : List Cell) := xs.mergeSort byCell == ys.mergeSort byCell

theorem sameCellsExact (xs ys : List Cell) : sameCells xs ys = true ↔ xs.Perm ys := by
  simp only [sameCells,beq_iff_eq]
  have px := List.mergeSort_perm xs byCell
  have py := List.mergeSort_perm ys byCell
  constructor
  · intro eq
    rw [eq] at px
    exact px.symm.trans py
  · intro p
    exact sortedUnique (List.sorted_mergeSort cellTrans cellTotal xs)
      (List.sorted_mergeSort cellTrans cellTotal ys) (px.trans (p.trans py.symm))

def legal (n : Nat) (rs : List Member) :=
  decide (n < maxSQL ∧ rs.length ≤ 65535) && unique (rs.map Member.repo) &&
  rs.all fun r => identifier true r.repo && decide (1 ≤ r.created ∧ r.created < maxSQL-1 ∧ r.cursor < maxSQL)

theorem legalExact (n : Nat) (rs : List Member) :
    legal n rs = true ↔ (n < maxSQL ∧ rs.length ≤ 65535 ∧ (rs.map Member.repo).Nodup) ∧
      ∀ r ∈ rs, identifier true r.repo = true ∧
        1 ≤ r.created ∧ r.created < maxSQL-1 ∧ r.cursor < maxSQL := by
  simp [legal,uniqueExact,and_assoc]

def typed : Data × Data → Option Cell
  | (key,.nat n) => do
    guard (n < maxSQL)
    match ← FrameWire.readShard key with
    | .ctl => return (none,n)
    | .repo name => return (some name,n)
  | _ => none

def taggedCut (n : Nat) (rs : List Member) : Data → Bool
  | .map xs => legal n rs && (xs.mapM typed).any (fun ys => sameCells ys (wanted n rs))
  | _ => false

def textOnly (n : Nat) (rs : List Member) : Data → Bool
  | .map [(.text "control",.nat high)] => legal n rs && decide (wanted n rs = [(none,high)])
  | _ => false

def atCut (n : Nat) (rs : List Member) (raw : ByteArray) :=
  match ProtocolCbor.read raw with
  | some d => (textOnly n rs d,taggedCut n rs d)
  | none => (false,false)

theorem preCut (r : Member) (has : r ∈ rs) (created : r.created < n) :
    (atCut n rs raw).1 = false := by
  have required : (some r.repo,r.cursor) ∈ wanted n rs := repo.mpr ⟨r,has,created,rfl,rfl⟩
  have no (x : Nat) : wanted n rs ≠ [(none,x)] := by
    intro eq
    simp [eq] at required
  unfold atCut
  split
  · rename_i d _
    change textOnly n rs d = false
    unfold textOnly
    split <;> simp [no]
  · rfl

theorem payload (ok : (atCut n rs raw).2 = true) :
    ∃ xs ys, ProtocolCbor.Canonical raw (.map xs) ∧ legal n rs = true ∧
      xs.mapM typed = some ys ∧ ys.Perm (wanted n rs) := by
  unfold atCut at ok
  split at ok
  · rename_i d read
    change taggedCut n rs d = true at ok
    unfold taggedCut at ok
    split at ok
    · rename_i xs
      cases h : xs.mapM typed with
      | none => simp [h] at ok
      | some ys =>
        simp [h,sameCellsExact] at ok
        exact ⟨xs,ys,ProtocolCbor.exact.mp read,ok.1,h,ok.2⟩
    · contradiction
  · contradiction

theorem acceptance :
    (atCut n rs raw).2 = true ↔
      ∃ xs ys, ProtocolCbor.Canonical raw (.map xs) ∧ legal n rs = true ∧
        xs.mapM typed = some ys ∧ ys.Perm (wanted n rs) := by
  refine ⟨payload, ?_⟩
  rintro ⟨xs,ys,read,valid,mapped,perm⟩
  simp [atCut,ProtocolCbor.exact.mpr read,taggedCut,valid,mapped,sameCellsExact,perm]

theorem reorder (p : rs.Perm more) : (atCut n rs raw).2 = (atCut n more raw).2 := by
  have perm : (wanted n rs).Perm (wanted n more) :=
    List.Perm.cons _ ((p.filter _).map _)
  have same : legal n rs = true ↔ legal n more = true := by
    rw [legalExact,legalExact,p.length_eq,(p.map _).nodup_iff]
    simp only [p.mem_iff]
  apply Bool.eq_iff_iff.mpr
  rw [acceptance,acceptance]
  have equiv (a : List Cell) : a.Perm (wanted n rs) ↔ a.Perm (wanted n more) :=
    ⟨fun h => h.trans perm, fun h => h.trans perm.symm⟩
  simp only [same,equiv]

theorem endpoints (ok : (atCut n rs raw).2 = true) :
    ∃ xs ys, ProtocolCbor.read raw = some (.map xs) ∧ xs.mapM typed = some ys ∧
      (∀ m, (none,m) ∈ ys ↔ m = n) ∧
      (∀ id t, (some id,t) ∈ ys ↔
        ∃ r ∈ rs, r.created < n ∧ r.repo = id ∧ r.cursor = t) := by
  obtain ⟨xs,ys,read,_,mapped,perm⟩ := payload ok
  exact ⟨xs,ys,ProtocolCbor.exact.mpr read,mapped,
    fun _ => perm.mem_iff.trans control,fun _ _ => perm.mem_iff.trans repo⟩

theorem exactRoster (ok : (atCut n rs raw).2 = true) :
    (rs.filter fun r => decide (r.created < n)).length ≤ 65535 := by
  obtain ⟨xs,ys,read,_,mapped,perm⟩ := payload ok
  have bound : xs.length ≤ maxArray := by
    have allowed := read.2.1
    simp only [ProtocolCbor.allowed,Bool.and_eq_true,decide_eq_true_eq] at allowed
    exact allowed.1
  have size : ∀ (ps : List (Data × Data)) (cs : List Cell), ps.mapM typed = some cs →
      ps.length = cs.length := by
    intro ps
    induction ps with
    | nil => simp
    | cons x tail ih =>
      intro cs eq
      simp [Option.bind_eq_some_iff] at eq
      obtain ⟨_,_,_,_,rest,rfl⟩ := eq
      simp [ih _ rest]
  have equal := (size _ _ mapped).trans perm.length_eq
  simp [wanted] at equal
  simp [maxArray] at bound
  omega

theorem differentKeys (name : String) (used : identifier true name = true) (h : k < maxSQL) :
    typed (.array [.nat 0,.array []],.nat k) = some (none,k) ∧
    typed (.array [.nat 1,.text name],.nat k) = some (some name,k) := by
  simp [typed,FrameWire.readShard,used,h,guard]

theorem noAlias :
    typed (.array [.nat 0,.array []],.nat 0) ≠
    typed (.array [.nat 1,.text "control"],.nat 0) := by decide

def parseMember : Data → Option Member
  | .array [.text repo,.nat created,.nat cursor] => some ⟨repo,created,cursor⟩
  | _ => none

def run (n : Nat) (roster raw : ByteArray) : Option (Bool × Bool) := do
  let .array xs ← ProtocolCbor.read roster | none
  return atCut n (← xs.mapM parseMember) raw

#print axioms control
#print axioms repo
#print axioms uniqueExact
#print axioms keyTrans
#print axioms keyTotal
#print axioms keyUnique
#print axioms cellTrans
#print axioms cellTotal
#print axioms cellUnique
#print axioms sortedUnique
#print axioms sameCellsExact
#print axioms legalExact
#print axioms preCut
#print axioms payload
#print axioms acceptance
#print axioms reorder
#print axioms endpoints
#print axioms exactRoster
#print axioms differentKeys
#print axioms noAlias
end Wvn.CutVector
