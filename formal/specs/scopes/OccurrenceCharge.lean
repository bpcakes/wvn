import ScopeCharge
import TreeExpansion
/- PS-WIRE-TREE-01 and PS-WIRE-CHK-02. Induct over occurrences of
   outgoing edges, rather than distinct TreeIds. Keep the root listing
   aside so its child names and every slash under a new prefix are
   counted once. Skip represents any unselected file or subtree. -/
namespace Wvn.OccurrenceCharge
open ScopeCharge (Leaf File Dir fileBill dirBill validFile validDir)
open TreeExpansion (Size root add leaf under fits prefixCost)

structure Rows where
  files : List File := []
  dirs : List Dir := []
  names : List Nat := []

def parent (v : Rows) : Dir := (0,v.names)
def listings (v : Rows) := parent v :: v.dirs
def bill (v : Rows) := (v.files.map fileBill).sum + (v.dirs.map dirBill).sum + v.names.sum

def attach {α : Type} (n : Nat) (p : Nat × α) := (n+1+p.1,p.2)
def pick (v : Rows) (n : Nat) (l : Leaf) : Rows :=
  ⟨(n,l)::v.files,v.dirs,n::v.names⟩
def descend (v : Rows) (n : Nat) (w : Rows) : Rows :=
  ⟨v.files ++ w.files.map (attach n),
   v.dirs ++ (n,w.names) :: w.dirs.map (attach n),n::v.names⟩

def namesUsed (ds : List Dir) := (ds.map fun d => d.2.length).sum

structure Bound (s : Size) (v : Rows) : Prop where
  files : v.files.length ≤ s.files
  dirs : v.dirs.length+1 ≤ s.dirs
  paid : bill v ≤ s.charged
  count : v.names.length + namesUsed v.dirs = v.files.length + v.dirs.length
  names : ∀ n ∈ v.names, 1 ≤ n ∧ n ≤ 255
  paths : ∀ f ∈ v.files, 0 < f.1 ∧ f.1 ≤ s.span ∧ f.2.valid
  listed : ∀ d ∈ v.dirs, 0 < d.1 ∧ d.1 ≤ s.span ∧ d.2.length ≤ 65536 ∧ ∀ n ∈ d.2, n ≤ 255

theorem initial : Bound root {} := by
  constructor <;> simp [root,namesUsed,bill]

theorem skip (ok : Bound s v) (a : Size) : Bound (add s a) v := by
  refine ⟨Nat.le_add_right_of_le ok.files,Nat.le_add_right_of_le ok.dirs,
    Nat.le_add_right_of_le ok.paid,ok.count,ok.names,?_,?_⟩
  · intro f m
    obtain ⟨pos,len,shape⟩ := ok.paths f m
    exact ⟨pos,Nat.le_trans len (Nat.le_max_left _ _),shape⟩
  · intro d m
    obtain ⟨pos,len,shape⟩ := ok.listed d m
    exact ⟨pos,Nat.le_trans len (Nat.le_max_left _ _),shape⟩

theorem includeFile (ok : Bound s v) (small : 1 ≤ n ∧ n ≤ 255) (valid : l.valid) :
    Bound (add s (leaf n l.charge)) (pick v n l) := by
  have before := skip ok (leaf n l.charge)
  refine ⟨Nat.add_le_add_right ok.files 1,before.dirs,?_,?_,?_,?_,before.listed⟩
  · have was := ok.paid
    simp only [bill,pick,add,leaf,List.map_cons,List.sum_cons,fileBill] at *
    omega
  · have was := ok.count
    simp only [pick,List.length_cons]
    omega
  · intro x mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact small
    · exact ok.names _ m
  · intro f mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨small.1,Nat.le_max_right _ _,valid⟩
    · exact before.paths _ m

theorem shiftedFiles (n : Nat) (xs : List File) :
    ((xs.map (attach n)).map fileBill).sum = (xs.map fileBill).sum + (n+1)*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,fileBill,attach,Nat.mul_succ]
    omega

theorem shiftedDirs (n : Nat) (xs : List Dir) :
    ((xs.map (attach n)).map dirBill).sum = (xs.map dirBill).sum + (n+1)*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,dirBill,attach,Nat.mul_succ]
    omega

theorem allBills (n : Nat) (v w : Rows) :
    bill (descend v n w) = bill v + bill w + n + n + (n+1)*(w.files.length+w.dirs.length) := by
  simp only [bill,descend,List.map_append,PageAdmission.sumAppend,List.map_cons,List.sum_cons,
    shiftedFiles,shiftedDirs,dirBill,Nat.mul_add]
  omega

theorem allNames (n : Nat) (xs : List Dir) : namesUsed (xs.map (attach n)) = namesUsed xs := by
  simp [namesUsed,attach,Function.comp_def]

theorem nameCount (a : Bound s v) (b : Bound t w) (n : Nat) :
    let z := descend v n w
    z.names.length + namesUsed z.dirs = z.files.length + z.dirs.length := by
  have left := a.count
  have right := b.count
  have more := allNames n w.dirs
  simp only [namesUsed] at more left right
  simp only [descend,namesUsed,List.length_cons,List.map_append,List.map_cons,PageAdmission.sumAppend,
    List.sum_cons,List.length_append,List.length_map]
  omega

theorem liftPath (pos : 0 < d) (span : d ≤ t.span) (n : Nat) :
    n+1+d ≤ (under n t).span := by
  simp [under,show t.span ≠ 0 by omega]
  omega

theorem includeDir (a : Bound s v) (b : Bound t w) (small : 1 ≤ n ∧ n ≤ 255)
    (degree : w.names.length ≤ 65536) : Bound (add s (under n t)) (descend v n w) := by
  have before := skip a (under n t)
  have f := a.files
  have g := b.files
  have d := a.dirs
  have e := b.dirs
  refine ⟨?_,?_,?_,nameCount a b n,?_,?_,?_⟩
  · simp only [descend,List.length_append,List.length_map,add,under]; omega
  · simp only [descend,List.length_append,List.length_cons,List.length_map,add,under]; omega
  · have old := a.paid
    have child := b.paid
    have prefixBound := Nat.mul_le_mul_left (n+1)
      (show w.files.length + w.dirs.length ≤ t.files+t.dirs-1 by omega)
    rw [allBills]
    simp only [add,under,prefixCost]
    omega
  · intro x mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact small
    · exact a.names _ m
  · intro y mem
    rcases List.mem_append.mp mem with m|m
    · exact before.paths _ m
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp m
    obtain ⟨pos,span,valid⟩ := b.paths x hit
    exact ⟨by simp only [attach]; omega,Nat.le_trans (liftPath pos span n) (Nat.le_max_right _ _),valid⟩
  · intro y mem
    rcases List.mem_append.mp mem with m|m
    · exact before.listed _ m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨small.1,Nat.le_trans (Nat.le_add_right n _) (Nat.le_max_right _ _),degree,
        fun x mem => (b.names x mem).2⟩
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp m
    obtain ⟨pos,span,valid⟩ := b.listed x hit
    exact ⟨by simp only [attach]; omega,Nat.le_trans (liftPath pos span n) (Nat.le_max_right _ _),valid⟩

theorem selection (ok : Bound s v) (limit : fits s) (degree : v.names.length ≤ 65536) :
    ScopeCharge.Selected v.files (listings v) := by
  obtain ⟨files,dirs,span,paid⟩ := limit
  refine ⟨Nat.le_trans ok.files files,Nat.le_trans ok.dirs dirs,List.cons_ne_nil _ _,?_,?_,?_,?_⟩
  · intro f m
    obtain ⟨_,len,shape⟩ := ok.paths f m
    exact ⟨Nat.le_trans len span,shape⟩
  · intro d m
    rcases List.mem_cons.mp m with rfl|mem
    · exact ⟨by simp [parent],degree,fun n h => (ok.names n h).2⟩
    obtain ⟨_,len,shape⟩ := ok.listed d mem
    exact ⟨Nat.le_trans len span,shape⟩
  · have count := ok.count
    simp only [listings,namesUsed,List.map_cons,List.sum_cons,List.length_cons,parent] at *
    omega
  · have charge := Nat.le_trans ok.paid paid
    simp only [listings,parent,List.map_cons,List.sum_cons,bill,dirBill] at *
    omega

#print axioms initial
#print axioms skip
#print axioms includeFile
#print axioms shiftedFiles
#print axioms shiftedDirs
#print axioms allBills
#print axioms allNames
#print axioms nameCount
#print axioms liftPath
#print axioms includeDir
#print axioms selection

end Wvn.OccurrenceCharge
