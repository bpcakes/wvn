import TreeCatalog
import DelegationCut
import RecordEquality
/- PS-WIRE-TREE-02 and PS-MUT-PUB-01. The old and new flattened Trees
   are supplied by the Tree resolver. An edit changes a complete named
   leaf, retaining copy and pointer provenance in the Revision. For
   replacement across file/directory boundaries this candidate removes
   overlapping old leaves and checks every affected path. -/
namespace Wvn.BonsaiProjection
open WireCbor (Data)
open RepositoryAccess (Path Lanes write mutates)
open SequenceWire (Digest)
open RecordCbor (decode)

structure Change where
  path : Path
  value : Option Data
  copied : Option (Digest × Path)
  pointer : Option Digest

def copy : Data → Option (Option (Digest × Path))
  | .null => some none
  | .array [rev,.text src] => return some (← Digest.read rev,← RepoPath.normalized src.toUTF8)
  | _ => none

def project (p : Path) : Data → Option Change
  | .array [.nat 0,.array [b,r,k,x,n,src,lfs]] => do
    return ⟨p,some (.array [.nat 0,.array [b,r,k,x,n]]),← copy src,← SequenceWire.readDigest lfs⟩
  | .array [.nat 1,.array [dest,src]] => do
    return ⟨p,some (.array [.nat 1,.array [dest]]),← copy src,none⟩
  | .array [.nat 2,git] => some ⟨p,some (.array [.nat 3,git]),none,none⟩
  | .array [.nat 3,conflict] => some ⟨p,some (.array [.nat 4,conflict]),none,none⟩
  | .array [.nat 4,.array []] => some ⟨p,none,none,none⟩
  | _ => none

theorem sideOrder : project p (.array [.nat 3,.array [base,.array sides]]) =
    some ⟨p,some (.array [.nat 4,.array [base,.array sides]]),none,none⟩ := rfl

theorem format : project p (.array [.nat 2,.array [git]]) =
    some ⟨p,some (.array [.nat 3,.array [git]]),none,none⟩ := rfl

theorem file (copied : copy src = some fromPath) (ptr : SequenceWire.readDigest lfs = some link) :
    project p (.array [.nat 0,.array [b,r,k,x,n,src,lfs]]) =
    some ⟨p,some (.array [.nat 0,.array [b,r,k,x,n]]),fromPath,link⟩ := by
  simp [project,copied,ptr]

def row : Data × Data → Option Change
  | (.text name,item) => do project (← RepoPath.normalized name.toUTF8) item
  | _ => none

def changes (delta : Data) : Option (List Change) := do
  guard (CoreRevision.paths CoreRevision.change delta)
  let .map rows := delta | none
  rows.mapM row

abbrev Leaf := Path × Data

def leaf : Data × Data → Option Leaf
  | (.text name,item) => do return (← RepoPath.normalized name.toUTF8,item)
  | _ => none

def nondirectory (item : Data) :=
  CoreTree.entry item && match item with | .array [.nat 2,_] => false | _ => true

def flatten (flat : Data) : Option (List Leaf) := do
  guard (CoreRevision.paths nondirectory flat)
  let .map rows := flat | none
  rows.mapM leaf

def touches (edits : List Change) (p : Path) := edits.any fun x => RepoPath.overlaps x.path p

def affected (before : List Leaf) (edits : List Change) :=
  (edits.map Change.path) ++
  (edits.filterMap (fun x => x.copied.map Prod.snd)) ++
  ((before.map Prod.fst).filter (touches edits))

def put (x : Change) : Option Leaf := x.value.map (x.path,·)
def splice (before : List Leaf) (edits : List Change) :=
  before.filter (fun x => !(touches edits x.1)) ++ edits.filterMap put

theorem inserted (mem : x ∈ edits) (value : x.value = some v) :
    (x.path,v) ∈ splice prior edits := by
  exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨x,mem,by simp [put,value]⟩)

theorem origin (mem : (p,v) ∈ splice before edits) :
    ((p,v) ∈ before ∧ touches edits p = false) ∨
    ∃ x ∈ edits, x.value = some v ∧ x.path = p := by
  simpa [splice,put] using mem

theorem unchanged (prior : (p,v) ∈ before) (clean : touches edits p = false) :
    (p,v) ∈ splice before edits :=
  List.mem_append_left _ (List.mem_filter.mpr ⟨prior,by simp [clean]⟩)

theorem copyLane (hit : x ∈ edits) (copied : x.copied = some (rev,p)) :
    p ∈ affected before edits := by
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr
    ⟨x,hit,by simp [copied]⟩))

theorem checked (link : g ∈ chain)
    (ok : DelegationCut.approve s q chain = true) (mutation : q.verb ≠ 0)
    (exactPaths : q.touched = affected before edits)
    (hit : p ∈ affected before edits) : write p g.lanes = true :=
  RepositoryAccess.writeIff.mpr (DelegationCut.noWidening ok mutation link (exactPaths.symm ▸ hit))

theorem protectedLeaf (ok : mutates (affected before edits) lanes = true)
    (hold : (p,v) ∈ before) (denied : write p lanes = false) :
    (p,v) ∈ splice before edits := by
  apply unchanged hold
  apply Bool.eq_false_iff.mpr
  intro hit
  have m : p ∈ affected before edits :=
    List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(p,v),hold,rfl⟩,hit⟩)
  have grant := List.all_eq_true.mp ok p m
  rw [denied] at grant
  contradiction

def contains (xs : List Leaf) (item : Leaf) :=
  xs.any fun x => decide (x.1 = item.1) && RecordEquality.same 32 x.2 item.2

theorem member (yes : contains xs item = true) : item ∈ xs := by
  simp only [contains,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨x,h,a,b⟩ := yes
  have eq := Prod.ext a (RecordEquality.equal b)
  exact eq ▸ h

def valid (l : Lanes) (before after : List Leaf) (edits : List Change) :=
  mutates (affected before edits) l &&
    (splice before edits).all (contains after) && after.all (contains (splice before edits))

theorem exactPost (ok : valid l before after edits = true) :
    ∀ x, x ∈ after ↔ x ∈ splice before edits := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at ok
  exact fun x => ⟨fun h => member (ok.2 x h),fun h => member (ok.1.2 x h)⟩

theorem preserved (ok : valid l before after edits = true)
    (hold : (p,v) ∈ before) (denied : write p l = false) : (p,v) ∈ after :=
  (exactPost ok _).mpr (protectedLeaf (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1 hold denied)

def inspect (bs : ByteArray) : Bool :=
  (do
    let .array [allow,deny,base,delta,post] ← decode bs | none
    guard (SignedRecords.rule allow && SignedRecords.rule deny)
    let .array a := allow | none
    let .array d := deny | none
    let l : Lanes := ⟨← a.mapM DelegatedGrant.rule,← d.mapM DelegatedGrant.rule⟩
    return valid l (← flatten base) (← flatten post) (← changes delta) : Option Bool).getD false

#print axioms sideOrder
#print axioms format
#print axioms file
#print axioms inserted
#print axioms origin
#print axioms unchanged
#print axioms copyLane
#print axioms checked
#print axioms protectedLeaf
#print axioms member
#print axioms exactPost
#print axioms preserved

end Wvn.BonsaiProjection
