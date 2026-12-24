import ApprovalDecision
import RepoPath
/- §7.1. Conservative filename filter on normalized RepoPath segments.
   Exclusions are checked at every depth, including folded aliases. A
   valid .md extension alone gives no authority. The driver set and
   classified bytes are joined to this guard by the residual check. -/
namespace Wvn.ProseGuard
open Approval

def stems := ["agents","claude","gemini","skill","copilot","cursor"]

def restricted (s : String) : Bool :=
  let n := UnicodePath.fold s
  [".claude",".codex",".agents",".github",".cursor",".wvn","tests","__tests__"].contains n ||
    (n.endsWith ".md" && stems.any n.startsWith)

def filename (name : String) :=
  let n := UnicodePath.fold name
  n != ".md" && n.endsWith ".md" && !n.endsWith ".test.md" && !(stems.any n.startsWith)

def permitted (xs : List String) := xs.getLast?.any filename && !(xs.any restricted)

theorem basename (ok : permitted xs = true) (last : xs.getLast? = some n) :
    (UnicodePath.fold n).endsWith ".md" = true ∧
    (UnicodePath.fold n).endsWith ".test.md" = false ∧
    ∀ stem ∈ stems, (UnicodePath.fold n).startsWith stem = false := by
  have good := (Bool.and_eq_true_iff.mp ok).1
  simp [last,filename,and_assoc,List.any_eq_false] at good
  exact good.2

theorem nonemptyStem (ok : permitted xs = true) (last : xs.getLast? = some n) :
    UnicodePath.fold n ≠ ".md" := by
  have good := (Bool.and_eq_true_iff.mp ok).1
  simp [last,filename,and_assoc] at good
  exact good.1

theorem protectedSegment (mem : n ∈ xs) (listed : stem ∈ stems)
    (starts : (UnicodePath.fold n).startsWith stem = true)
    (ext : (UnicodePath.fold n).endsWith ".md" = true) : permitted xs = false := by
  have anyStem : stems.any (UnicodePath.fold n).startsWith = true :=
    List.any_eq_true.mpr ⟨stem,listed,starts⟩
  have bad : xs.any restricted = true :=
    List.any_eq_true.mpr ⟨n,mem,by simp [restricted,ext,anyStem]⟩
  simp [permitted,bad]

def site (parts : List String) (driver executable syntaxOK : Bool) (kind : Region) : ChangeSite :=
  ⟨kind,permitted parts,driver,executable,syntaxOK⟩

def eligible (opt : Bool) (raw : ByteArray) (driver executable syntaxOK : Bool) (kind : Region) :=
  opt && (RepoPath.normalized raw).any fun parts => permitted parts &&
    !driver && !executable && syntaxOK && decide (kind = .prose)

theorem exact : eligible opt raw driver executable syntaxOK kind = true ↔
    opt = true ∧ ∃ xs, RepoPath.normalized raw = some xs ∧
      Prose (site xs driver executable syntaxOK kind) := by
  cases h : RepoPath.normalized raw with
  | none => simp [eligible,h]
  | some xs =>
    simp [eligible,h,Prose,site]
    intro _
    exact ⟨fun ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ => ⟨e,a,b,c,d⟩,
      fun ⟨e,a,b,c,d⟩ => ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩⟩

theorem excluded (ok : eligible opt raw driver exec syntaxOK kind = true)
    (parsed : RepoPath.normalized raw = some parts) (hit : name ∈ parts) :
    restricted name = false := by
  obtain ⟨_,xs,h,siteOK⟩ := exact.mp ok
  cases Option.some.inj (h.symm.trans parsed)
  have no := (Bool.and_eq_true _ _ |>.mp siteOK.2.1).2
  simp only [Bool.not_eq_true',List.any_eq_false] at no
  exact Bool.eq_false_iff.mpr (no _ hit)

theorem nonprose (kind : Region) (forbidden : kind ≠ .prose) :
    eligible opt raw driver exec syntaxOK kind = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  obtain ⟨_,_,_,good⟩ := exact.mp valid
  exact forbidden good.1

theorem driverPath : eligible opt raw true exec syntaxOK kind = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  obtain ⟨_,_,_,good⟩ := exact.mp valid
  exact Bool.noConfusion good.2.2.1

#print axioms basename
#print axioms nonemptyStem
#print axioms protectedSegment
#print axioms exact
#print axioms excluded
#print axioms nonprose
#print axioms driverPath

end Wvn.ProseGuard
