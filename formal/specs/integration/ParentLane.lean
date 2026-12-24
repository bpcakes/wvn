import SubmitClosure
import RevisionBasis
import RestackTrees

/- PS-WIRE-LOG-03. A delegated publication inherits changes relative
   to each consumed head’s own base. Each modifying head must project to
   the same submitted leaf. Unmodified paths follow the new base. -/
namespace Wvn.ParentLane
open DelegatedGrant (Grant)
open TreeSplice (Leaves)
open RepositoryAccess (Path Lanes write)
open ResidualFiles (Diff changed same)
open EvidenceClosure (Reader opened)
open SequenceWire (Digest)
open SubmitClosure (History locate)

-- A side-parent may document ancestry. Only a consumed live head that
-- has never landed can contribute a path delta, including after a retraction.
def consumed (heads parents everLanded : List Digest) :=
  parents.filter (fun d => decide (d ∈ heads ∧ d ∉ everLanded))

theorem eligible : d ∈ consumed heads parents ever ↔ d ∈ parents ∧ d ∈ heads ∧ d ∉ ever := by
  simp [consumed]

theorem extra (absent : d ∉ heads) :
    consumed heads (parents ++ [d]) ever = consumed heads parents ever := by
  simp [consumed,absent]

theorem excluded (landed : d ∈ ever) : d ∉ consumed heads parents ever :=
  fun found => (eligible.mp found).2.2 landed

theorem monotone (extendsHistory : ∀ id ∈ ever, id ∈ next) :
    ∀ id ∈ consumed heads parents next, id ∈ consumed heads parents ever := by
  intro id h
  obtain ⟨parent,head,absent⟩ := eligible.mp h
  exact eligible.mpr ⟨parent,head,fun m => absent (extendsHistory id m)⟩

#print axioms excluded
#print axioms monotone
#print axioms eligible
#print axioms extra

def read (h : History) (id : Digest) : Option Diff := do
  let hdr ← RevisionBasis.fetch h.before.hash id (← opened h.before id 6)
  return ⟨← SubmitClosure.base h hdr.base,← locate h id⟩

def modified (p : Path) (d : Diff) := !same (d.prior.lookup p) (d.output.lookup p)

def inherits (r : Reader) (ps : List Diff) (d : Diff) (p : Path) :=
  match ps.filter (modified p) with
  | [] => same (d.prior.lookup p) (d.output.lookup p)
  | h::t => (h::t).all fun x => RestackTrees.atPath r ⟨x.prior,x.output,d.prior,d.output⟩ p

def respects (r : Reader) (lanes : Lanes) (ps : List Diff) (d : Diff) :=
  (changed d ++ ps.flatMap changed).all fun p => write p lanes || inherits r ps d p

def all (r : Reader) (h : History) (ids : List Digest)
    (prior after : Leaves) (chain : List Grant) :=
  (ids.mapM (read h)).any fun ps => chain.all fun g => respects r g.lanes ps ⟨prior,after⟩

theorem authenticated (ok : read h id' = some x) :
    id' ∈ h.earlier ∧ locate h id' = some x.output ∧
    ∃ raw hdr, opened h.before id' 6 = some raw ∧
      RevisionBasis.fetch h.before.hash id' raw = some hdr ∧
      SubmitClosure.base h hdr.base = some x.prior := by
  simp [read,Option.bind_eq_some_iff] at ok
  obtain ⟨raw,found,hdr,key,b,prior,a,hit,rfl⟩ := ok
  exact ⟨(SubmitClosure.originally hit).1,hit,raw,hdr,found,key,prior⟩

theorem included {ids : List Digest} (ok : ids.mapM (read h) = some ps) (parentId : d ∈ ids) :
    ∃ x ∈ ps, read h d = some x := by
  induction ids generalizing ps with
  | nil => contradiction
  | cons a xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨value,head,tail,rest,rfl⟩ := ok
    rcases List.mem_cons.mp parentId with rfl | m
    · exact ⟨value,List.mem_cons_self,head⟩
    · obtain ⟨y,mem,hit⟩ := ih rest m
      exact ⟨y,List.mem_cons_of_mem _ mem,hit⟩

theorem outside (ok : respects r l ps d = true) (no : write p l = false)
    (inPaths : p ∈ changed d ++ ps.flatMap changed) : inherits r ps d p = true := by
  simpa only [no,Bool.false_or] using List.all_eq_true.mp ok _ inPaths

theorem untouched (ok : respects r l ps d = true) (no : write p l = false)
    (stable : ∀ x ∈ ps, modified p x = false) : d.prior.lookup p = d.output.lookup p := by
  apply Classical.byContradiction
  intro delta
  have inherited := outside ok no (List.mem_append_left _ (ResidualFiles.complete delta))
  have clear : ps.filter (modified p) = [] := by
    exact List.filter_eq_nil_iff.mpr (fun x mem => by simp [stable x mem])
  simp only [inherits,clear] at inherited
  exact delta (ResidualFiles.compared inherited)

theorem retained (ok : respects r l ps d = true) (no : write p l = false)
    (m : x ∈ ps) (delta : x.prior.lookup p ≠ x.output.lookup p) :
    RestackTrees.atPath r ⟨x.prior,x.output,d.prior,d.output⟩ p = true := by
  have inherited := outside ok no (List.mem_append_right _ <|
    List.mem_flatMap.mpr ⟨x,m,ResidualFiles.complete delta⟩)
  have here : x ∈ ps.filter (modified p) := List.mem_filter.mpr ⟨m,
    by simp only [modified,Bool.not_eq_true']; exact Bool.eq_false_iff.mpr fun eq => delta (ResidualFiles.compared eq)⟩
  unfold inherits at inherited
  split at inherited <;> rename_i eq <;> rw [eq] at here
  · contradiction
  · exact List.all_eq_true.mp inherited _ here

theorem everyGrant (ok : all r h ids before after chain = true) (m : g ∈ chain) :
    ∃ ps, ids.mapM (read h) = some ps ∧ respects r g.lanes ps ⟨before,after⟩ = true := by
  simp only [all,Option.any_eq_true] at ok
  obtain ⟨ps,hit,good⟩ := ok
  exact ⟨_,hit,List.all_eq_true.mp good _ m⟩

theorem parent (ok : all r h ids before after chain = true) (parentId : id' ∈ ids)
    (m : g ∈ chain) (no : write p g.lanes = false) :
    ∃ x, read h id' = some x ∧ id' ∈ h.earlier ∧
      (x.prior.lookup p ≠ x.output.lookup p →
        RestackTrees.atPath r ⟨x.prior,x.output,before,after⟩ p = true) := by
  obtain ⟨_,ps,valid⟩ := everyGrant ok m
  obtain ⟨x,hit,found⟩ := included ps parentId
  exact ⟨x,found,(authenticated found).1,retained valid no hit⟩

#print axioms authenticated
#print axioms included
#print axioms outside
#print axioms untouched
#print axioms retained
#print axioms everyGrant
#print axioms parent

end Wvn.ParentLane
