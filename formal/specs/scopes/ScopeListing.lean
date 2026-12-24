import CoreRevision
/- PS-CORE-04 and PS-WIRE-CHK-02.
   A directory list can include several ancestors of a selected leaf.
   Apply strict prefix separation to leaves, distinctness to directories
   and use the authenticated source Tree for directory membership. -/
namespace Wvn.ScopeListing
open WireCbor (Data)
abbrev Path := List String

def prefixes : Path → List (Path × String)
  | [] => []
  | x::xs => ([],x) :: (prefixes xs).map fun (p,child) => (x::p,child)

theorem exact : (p,c) ∈ prefixes xs ↔ ∃ rest, xs = p ++ c::rest := by
  induction xs generalizing p with
  | nil => simp [prefixes]
  | cons x xs ih =>
    cases p with
    | nil => simp [prefixes,eq_comm]
    | cons h t =>
      simp [prefixes,ih]
      rw [and_comm]

def acceptable (entries : List Path) (dirs : List Path) (source : Path → List String) : Bool :=
  RepoPath.separate entries && RepoPath.spellings entries &&
  decide dirs.Nodup &&
  entries.all fun leaf => (prefixes leaf).all fun (p,c) =>
    decide (p ∈ dirs ∧ c ∈ source p)

theorem coverage (ok : acceptable entries dirs source = true)
    (included : p ++ c::rest ∈ entries) : p ∈ dirs ∧ c ∈ source p := by
  simp only [acceptable,Bool.and_eq_true,List.all_eq_true] at ok
  have step := ok.2 _ included (p,c) (exact.mpr ⟨rest,rfl⟩)
  exact of_decide_eq_true step

theorem alwaysRoot (ok : acceptable entries dirs source = true) (h : x::xs ∈ entries) :
    [] ∈ dirs ∧ x ∈ source [] := coverage ok (p := []) h

theorem separation (ok : acceptable entries dirs source = true) : RepoPath.safeSet entries := by
  simp only [acceptable,Bool.and_eq_true,RepoPath.separateExact,RepoPath.spellingExact] at ok
  exact ok.1.1

theorem needsAncestors (ok : acceptable entries dirs source = true)
    (h : ["src","lib","file"] ∈ entries) :
    ["src"] ∈ dirs ∧ ["src","lib"] ∈ dirs ∧ ["src"] <+: ["src","lib"] := by
  exact ⟨(coverage ok (p := ["src"]) (c := "lib") (rest := ["file"]) h).1,
    (coverage ok (p := ["src","lib"]) (c := "file") (rest := []) h).1,⟨["lib"],rfl⟩⟩

def selected (leaves : List Path) (p : Path) (name : String) : Bool :=
  leaves.any fun leaf => decide ((p,name) ∈ prefixes leaf)

theorem exactSelected : selected leaves p name = true ↔ ∃ leaf ∈ leaves, ∃ rest, leaf = p ++ name::rest := by
  simp [selected,exact]

theorem noUnselected (h : ∀ leaf ∈ leaves, ∀ rest, leaf ≠ p ++ name::rest) :
    selected leaves p name = false := by
  apply Bool.eq_false_iff.mpr
  simpa [exactSelected] using h

theorem siblingChanged : selected [["a"]] [] "b" = false ∧
    selected [["a"],["b"]] [] "b" = true := by decide

def listPath : Data → Option ByteArray
  | .array [.null,_] => some ByteArray.empty
  | .array [.text p,_] => some p.toUTF8
  | _ => none

def group : Data → Option (List ByteArray × List ByteArray)
  | .array [_,_,.map pairs,.array dirs] => do
    let entries ← pairs.mapM (CoreRevision.row CoreRevision.scopedEntry)
    return (CoreRevision.raw entries,← dirs.mapM listPath)
  | _ => none

def ordered (blocks : List (List ByteArray × List ByteArray)) :=
  RepoPath.check (blocks.flatMap Prod.fst) && WireCbor.increasing id (blocks.flatMap Prod.snd)

def bundle : Data → Bool
  | .array [header,.array ps] =>
    CoreRevision.bundle (.array [header,.array ps]) && (ps.mapM group).any ordered
  | _ => false

theorem across (hit : bundle (.array [header,.array ps]) = true) :
    ∃ blocks, ps.mapM group = some blocks ∧
      RepoPath.check (blocks.flatMap Prod.fst) = true ∧
      (blocks.flatMap Prod.snd).Pairwise (fun a b => a.toList < b.toList) := by
  simp only [bundle,ordered,Bool.and_eq_true,Option.any_eq_true,WireCbor.increasingExact] at hit
  exact hit.2

#print axioms exact
#print axioms coverage
#print axioms alwaysRoot
#print axioms separation
#print axioms needsAncestors
#print axioms exactSelected
#print axioms noUnselected
#print axioms siblingChanged
#print axioms across

end Wvn.ScopeListing
