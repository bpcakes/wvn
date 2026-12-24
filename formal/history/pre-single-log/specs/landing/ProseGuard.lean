import ApprovalDecision
import RepoPath
/- §7.1. Conservative filename filter on normalized RepoPath segments.
   Exclusions are checked at every depth, including folded aliases. A
   valid .md extension alone gives no authority. The syntax classifier
   and complete driver path set remain inputs to the decision. -/
namespace Wvn.ProseGuard
open Approval

def restricted (s : String) : Bool :=
  ["agents.md","claude.md","gemini.md","skill.md",".claude",".codex",".agents",
   ".github",".wvn"].contains (UnicodePath.fold s)

def permitted (xs : List String) :=
  xs.getLast?.any (fun name => name.endsWith ".md" && name != ".md") &&
    !(xs.any restricted)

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

#print axioms exact
#print axioms excluded
#print axioms nonprose
#print axioms driverPath
end Wvn.ProseGuard
