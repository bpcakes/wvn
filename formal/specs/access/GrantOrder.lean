import CallerEvidence

/- PS-WIRE-TOK-01. Compare the published componentwise non-widening
   test with a proper restriction. The latter requires a lost validity
   instant, verb, Repository commitment or writable path. The path test
   below is complete over the entire prefix language. It does not merely
   compare rule strings or the paths present in today's Tree. -/
namespace Wvn.GrantOrder
open RepositoryAccess (Lanes Path write writeIff)
open DelegatedGrant (Grant)
open DelegationCut (attenuates)
open CallerEvidence (grant token)

def lost (p g : Lanes) (x : Path) := write x p && !write x g

def pathLoss (p g : Lanes) := (p.allow ++ g.deny).any (lost p g)

theorem spot (can : write x p = true) (cannot : write x g = false) :
    ∃ a ∈ p.allow ++ g.deny, write a p = true ∧ write a g = false := by
  obtain ⟨⟨a,ma,pre⟩,noneDenied⟩ := writeIff.mp can
  have allowed : ∀ b, a <+: b → b <+: x → write b p = true := by
    intro b ab bx
    exact writeIff.mpr ⟨⟨a,ma,ab⟩,fun d m h => noneDenied d m (h.trans bx)⟩
  have atA := allowed a (by simp) pre
  by_cases hit : write a g = true
  · obtain ⟨⟨w,member,le⟩,notDenied⟩ := writeIff.mp hit
    have denied : ∃ d ∈ g.deny, d <+: x := by
      apply Classical.byContradiction
      intro absent
      have all : ∀ d ∈ g.deny, ¬ d <+: x := fun d m p => absent ⟨d,m,p⟩
      have yes : write x g = true := writeIff.mpr ⟨⟨w,member,le.trans pre⟩,all⟩
      simp [yes] at cannot
    obtain ⟨d,mem,h⟩ := denied
    have ad := (List.prefix_or_prefix_of_prefix pre h).resolve_right (notDenied d mem)
    refine ⟨d,List.mem_append_right _ mem,allowed d ad h,Bool.eq_false_iff.mpr ?_⟩
    exact fun ok => (writeIff.mp ok).2 d mem (by simp)
  · exact ⟨a,List.mem_append_left _ ma,atA,Bool.eq_false_iff.mpr hit⟩

theorem pathIff :
    pathLoss p g = true ↔ ∃ x, write x p = true ∧ write x g = false := by
  simp only [pathLoss,List.any_eq_true,lost,Bool.and_eq_true,Bool.not_eq_true']
  exact ⟨fun ⟨a,_,yes,no⟩ => ⟨a,yes,no⟩,fun ⟨_,yes,no⟩ => spot yes no⟩

theorem allPaths : pathLoss p g = false ↔ ∀ x, write x p = true → write x g = true := by
  rw [Bool.eq_false_iff,Ne,pathIff]
  simp

def lostVerb (p g : Grant) := (List.range 11).any fun i =>
  p.verbs.testBit i && !g.verbs.testBit i

def loses (p g : Grant) := pathLoss p.lanes g.lanes || lostVerb p g ||
  decide (p.start < g.start ∨ g.expiry < p.expiry)

def proper (p g : Grant) := attenuates p g && loses p g

def Strict (p g : Grant) :=
  attenuates p g = true ∧
  ((∃ x, write x p.lanes = true ∧ write x g.lanes = false) ∨
   (∃ i < 11, p.verbs.testBit i = true ∧ g.verbs.testBit i = false) ∨
   p.start < g.start ∨ g.expiry < p.expiry)

theorem properIff : proper p g = true ↔ Strict p g := by
  simp only [proper,Strict,loses,lostVerb,Bool.and_eq_true,Bool.or_eq_true,pathIff,
    List.any_eq_true,List.mem_range,Bool.not_eq_true',decide_eq_true_eq,or_assoc]

theorem retains (yes : proper p g = true) (k : i < 11) :
    (∀ x, write x g.lanes = true → write x p.lanes = true) ∧
    (g.verbs.testBit i = true → p.verbs.testBit i = true) ∧
    p.start ≤ g.start ∧ g.expiry ≤ p.expiry := by
  have ok := (properIff.mp yes).1
  exact ⟨fun _ => DelegationCut.pathSubset ok,DelegationCut.rightsSubset ok k⟩

def sameRights := {grant 2 with ancestors := [token 1]}

theorem distinctTokens :
    DelegationCut.approve CallerEvidence.before CallerEvidence.call [grant 1,sameRights] = true ∧
    proper (grant 1) sameRights = false := by decide

theorem redundant :
    pathLoss ⟨[["src"]],[]⟩ ⟨[["src"]],[["other"]]⟩ = false ∧
    pathLoss ⟨[["src"]],[]⟩ ⟨[["src"]],[["src","future"]]⟩ = true := by decide

#print axioms spot
#print axioms pathIff
#print axioms allPaths
#print axioms properIff
#print axioms retains
#print axioms distinctTokens
#print axioms redundant

end Wvn.GrantOrder
