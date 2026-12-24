import ColumnBytes
/- PS-WIRE-CHK-02. Read a page into the same row sizes used in the
   capacity proof. The result is independent of the actual bytes of
   a value, except for the encoded natural size and string lengths.
   CoreRevision.page separately checks content and canonical ordering. -/
namespace Wvn.ColumnShape
open ScopeCharge (Leaf File Dir str fileCost dirCost)
open ColumnBytes (Measured indices)
open WireCbor (Data)
open CoreRevision (rowBytes)
open JournalCbor (encodeAt)

def leaf : Data → Option Leaf
  | .array [.nat 0,.array [.array [.nat alg,.bytes b],.flag _,.nat n]] =>
    if alg < 24 ∧ b.size ≤ 64 ∧ n < 2^64 then some (.file b.size n) else none
  | .array [.nat 1,.array [.bytes b]] =>
    if b.size ≤ 4096 then some (.link b.size) else none
  | .array [.nat 2,.array [.array [.nat alg,.bytes b]]] =>
    if alg < 2 ∧ b.size ≤ 32 then some (.git b.size) else none
  | _ => none

theorem leafExact (ok : leaf v = some l) : Measured 32 v l.payload := by
  unfold leaf at ok
  split at ok
  · split at ok
    · rename_i alg b exec n fit
      cases ok
      exact ColumnBytes.file (k:=28) fit.1 fit.2.1 exec fit.2.2
    · contradiction
  · split at ok
    · rename_i b fit
      cases ok
      exact ColumnBytes.link (k:=29) fit
    · contradiction
  · split at ok
    · rename_i alg b fit
      cases ok
      exact ColumnBytes.git (k:=28) fit.1 fit.2
    · contradiction
  · contradiction

def field : Data × Data → Option File
  | (.text p,v) =>
    if p.toUTF8.size ≤ 4096 then (leaf v).map (fun l => (p.toUTF8.size,l)) else none
  | _ => none

theorem fileExact (ok : field x = some f) : rowBytes x = some (fileCost f) := by
  unfold field at ok
  split at ok
  · split at ok
    · obtain ⟨l,h,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact ColumnBytes.entry _ (by assumption) (leafExact h)
    · contradiction
  · contradiction

def name : Data → Option String
  | .text n => if n.toUTF8.size ≤ 255 then some n else none
  | _ => none

theorem names {xs : List Data} (ok : xs.mapM name = some ns) :
    xs = ns.map Data.text ∧ ∀ n ∈ ns, n.toUTF8.size ≤ 255 := by
  induction xs generalizing ns with
  | nil => simp at ok; simp [ok]
  | cons x xs ih =>
    cases h : name x
    · simp [List.mapM_cons,h] at ok
    cases t : xs.mapM name
    · simp [List.mapM_cons,h,t] at ok
    simp [List.mapM_cons,h,t] at ok
    subst ns
    obtain ⟨rfl,all⟩ := ih t
    unfold name at h
    split at h
    · split at h
      · cases h
        simp only [List.map_cons,true_and,List.forall_mem_cons]
        exact ⟨by assumption,all⟩
      · contradiction
    · contradiction

def parent : Data → Option Nat
  | .null => some 0
  | .text p => if 0 < p.toUTF8.size ∧ p.toUTF8.size ≤ 4096 then some p.toUTF8.size else none
  | _ => none

theorem parentExact (ok : parent p = some d) :
    Measured 31 p (if d = 0 then 1 else str d) := by
  unfold parent at ok
  split at ok
  · cases ok
    exact ColumnBytes.nonePath
  · split at ok
    · rename_i p h
      cases ok
      rw [if_neg (Nat.ne_of_gt h.1)]
      exact ColumnBytes.text p h.2
    · contradiction
  · contradiction

def listing : Data → Option Dir
  | .array [p,.array xs] => do
    guard (xs.length ≤ 65536)
    return (← parent p,indices (← xs.mapM name))
  | _ => none

def emitted (d : Data) := (encodeAt 32 d).map ByteArray.size

theorem dirExact (ok : listing x = some d) : emitted x = some (dirCost d) := by
  unfold listing at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨len,p,h,ns,t,rfl⟩ := ok
    obtain ⟨rfl,all⟩ := names t
    obtain ⟨b,eq,r⟩ := ColumnBytes.listing (k:=29) (parentExact h) ns (by simpa using len) all
    simp [emitted,eq,r]
  · contradiction

theorem lengths {α β : Type} {xs : List α} {ys : List β} {measure : α → Option β}
    {dom : α → Option Nat} (g : β → Nat)
    (each : ∀ {x y}, measure x = some y → dom x = some (g y))
    (ok : xs.mapM measure = some ys) : xs.mapM dom = some (ys.map g) := by
  induction xs generalizing ys with
  | nil => simp at ok; simp [ok]
  | cons x xs ih =>
    cases h : measure x
    · simp [List.mapM_cons,h] at ok
    cases s : xs.mapM measure
    · simp [List.mapM_cons,h,s] at ok
    simp [List.mapM_cons,h,s] at ok
    subst ys
    simp [List.mapM_cons,each h,ih s]

def ranked (es : List (Data × Data)) :=
  es.mergeSort fun a b => decide (CoreRevision.ord a ≤ CoreRevision.ord b)

def project : Data → Option (List File × List Dir)
  | .array [_,_,.map es,.array ds] => do return (← (ranked es).mapM field,← ds.mapM listing)
  | _ => none

theorem computed (ok : project (.array [v,.nat n,.map es,.array ds]) = some (fs,ls))
    (admitted : CoreRevision.page (.array [v,.nat n,.map es,.array ds]) = true) :
    CoreRevision.stats (.array [v,.nat n,.map es,.array ds],n) =
      some (fs.map fileCost,ls.map dirCost) := by
  simp [project,Option.bind_eq_some_iff] at ok
  have ef := lengths fileCost fileExact ok.1
  have ed := lengths dirCost dirExact ok.2
  simp only [CoreRevision.stats,guard,admitted,eq_self, and_self,if_true]
  change (do let a ← (ranked es).mapM rowBytes
             return (a,← ds.mapM emitted)) = _
  rw [ef]
  simp [ed]

theorem layout {ls : List Data} (p : ChargedPages.Pruning xs r) (degree : xs.length ≤ 65536)
    (ok : TreeExpansion.fold TreeExpansion.root xs = some s)
    (files : r.files.Perm fs) (names : (OccurrenceCharge.listings r).Perm ds)
    (a : (ranked es).mapM field = some fs) (b : ls.mapM listing = some ds) :
    ∃ ps, (ranked es).mapM rowBytes = some (PageAdmission.entries ps) ∧
      ls.mapM emitted = some (PageAdmission.dirs ps) ∧
      PageAdmission.admit fs.length ds.length ps = true ∧
      ∀ qs, PageAdmission.entries qs = PageAdmission.entries ps →
        PageAdmission.dirs qs = PageAdmission.dirs ps →
        PageAdmission.greedy 0 qs = true → ps = qs := by
  obtain ⟨ps,u,v,g,t⟩ := ChargedPages.admission p degree ok files names
  refine ⟨ps,?_,?_,g,?_⟩
  · rw [u]; exact lengths fileCost fileExact a
  · rw [v]; exact lengths dirCost dirExact b
  · rw [u,v]; exact t

#print axioms leafExact
#print axioms fileExact
#print axioms names
#print axioms parentExact
#print axioms dirExact
#print axioms lengths
#print axioms computed
#print axioms layout

end Wvn.ColumnShape
