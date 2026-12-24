import ProjectionWire
import TokenWire
import BonsaiTree
/- §4.1 and sharded MUT-READ-01. The explicit [null] prefix covers every
   possible path, including future insertions outside a Snapshot. -/
namespace Wvn.ScopeRoots
open BonsaiWire

structure Grant where
  allow : List Path
  deny : List Path

def matchesPath (ps : List Path) (p : Path) := ps.any (fun q => q.isPrefixOf p)

def read (g : Grant) (p : Path) := matchesPath g.allow p && !matchesPath g.deny p

def entire (g : Grant) (p : Path) :=
  matchesPath g.allow p && !(g.deny.any (RepoPath.overlaps p))

theorem point : read g p = true ↔
    (∃ q ∈ g.allow, q <+: p) ∧ ∀ q ∈ g.deny, ¬q <+: p := by
  simp [read,matchesPath,List.isPrefixOf_iff_prefix]

theorem coverage : entire g p = true ↔ ∀ q : Path, p <+: q → read g q = true := by
  simp only [entire,matchesPath,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true,
    List.any_eq_false,RepoPath.overlaps,Bool.or_eq_true,List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨⟨r,grant,allows⟩,no⟩ q prefixOf
    refine point.mpr ⟨⟨r,grant,allows.trans prefixOf⟩,?_⟩
    exact fun d denied matchD => no d denied (List.prefix_or_prefix_of_prefix prefixOf matchD)
  · intro ok
    have h := point.mp (ok p List.prefix_rfl)
    refine ⟨h.1,?_⟩
    intro d denied clash
    rcases clash with nested | enclosing
    · exact (point.mp (ok d nested)).2 d denied List.prefix_rfl
    · exact h.2 d denied enclosing

def release (g : Grant) (live : Bool) (scopes : List Path) :=
  live && scopes.all (entire g)

theorem covered (ok : release g live scopes = true) (check : s ∈ scopes) (inside : s <+: p) :
    live = true ∧ read g p = true := by
  simp only [release,Bool.and_eq_true,List.all_eq_true] at ok
  exact ⟨ok.1,coverage.mp (ok.2 s check) p inside⟩

theorem redacted (check : s ∈ scopes) (inside : s <+: p) (denied : read g p = false)
    (id : Option ByteArray) (text : String) :
    ProjectionWire.logs (release g live scopes) id text = (none,"") := by
  have hide : release g live scopes = false := by
    cases h : release g live scopes with
    | false => rfl
    | true => rw [(covered h check inside).2] at denied; contradiction
  rw [hide]
  rfl

theorem allFiles (h : entire g [] = true) (p : Path) : read g p = true :=
  coverage.mp h p ⟨p,rfl⟩

theorem needRoot (xs : List ByteArray)
    (parsed : xs.mapM RepoPath.normalized = some ps) (denies : List Path) :
    entire ⟨ps,denies⟩ [] = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨p,hit,pre⟩ := (point.mp (allFiles yes [])).1
  obtain ⟨raw,_,valid⟩ := (BonsaiTree.mapExact parsed).mp hit
  apply (RepoPath.decoded valid).2.1
  obtain ⟨tail,e⟩ := pre
  exact (List.append_eq_nil_iff.mp e).1

def paths : TokenWire.Rules → Option (List Path)
  | none => some [[]]
  | some xs => xs.mapM RepoPath.normalized

def grant (a d : TokenWire.Rules) : Option Grant := do
  return ⟨← paths a,← paths d⟩

def policy (c : TokenWire.Claims) := grant c.readAllow c.readDeny

theorem decodedRules (ok : grant a d = some g) : paths a = some g.allow ∧ paths d = some g.deny := by
  simp [grant,Option.bind_eq_some_iff] at ok
  obtain ⟨_,l,_,r,rfl⟩ := ok
  exact ⟨l,r⟩

theorem noDenial (yes : entire g [] = true) : g.deny = [] := by
  cases h : g.deny with
  | nil => rfl
  | cons p ps =>
    have denied := (point.mp (allFiles yes p)).2
    exact (denied p (by simp [h]) List.prefix_rfl).elim

theorem rootMeaning {c : TokenWire.Claims} (parsed : policy c = some g) :
    entire g [] = true ↔ c.full = true := by
  obtain ⟨allow,deny⟩ := decodedRules parsed
  rw [TokenWire.fullExactly]
  constructor
  · intro yes
    rw [noDenial yes] at deny
    constructor
    · cases h : c.readAllow with
      | none => rfl
      | some xs =>
        rw [h] at allow
        have no : entire g [] = false := needRoot xs allow g.deny
        rw [yes] at no
        contradiction
    · cases h : c.readDeny with
      | none => simp [h,paths] at deny
      | some xs =>
        rw [h] at deny
        cases xs with
        | nil => rfl
        | cons p ps =>
          simp [paths,Option.bind_eq_some_iff] at deny
  · rintro ⟨a,b⟩
    simp [a,paths] at allow
    simp [b,paths] at deny
    simp [entire,matchesPath,←allow,deny]

theorem total {c : TokenWire.Claims} (ok : c.valid = true) : ∃ g, policy c = some g := by
  have maps : ∀ r ∈ c.lists, ∃ ps, paths r = some ps := by
    intro r hit
    cases r with
    | none => exact ⟨[[]],rfl⟩
    | some xs =>
      obtain ⟨ys,h,_⟩ := (TokenWire.lists ok hit).2.2.2
      exact ⟨ys,h⟩
  obtain ⟨a,left⟩ := maps c.readAllow (by simp [TokenWire.Claims.lists])
  obtain ⟨b,right⟩ := maps c.readDeny (by simp [TokenWire.Claims.lists])
  exact ⟨⟨a,b⟩,by simp [policy,grant,left,right]⟩

def effective (c : TokenWire.Claims) (p : Path) :=
  TokenWire.grantsVerb c.verbs .read && (policy c).any (read · p)

theorem effectivePoint (auth : TokenWire.accept verify live now raw = some c)
    (allowed : effective c p = true) :
    live.active c.token = true ∧ now < c.expires ∧ TokenWire.grantsVerb c.verbs .read = true ∧
    ∃ g, policy c = some g ∧ (∃ q ∈ g.allow, q <+: p) ∧ ∀ q ∈ g.deny, ¬q <+: p := by
  have v := TokenWire.grants auth
  simp only [effective,Bool.and_eq_true] at allowed
  refine ⟨v.2.2.2.2.1,v.2.2.2.2.2.2,allowed.1,?_⟩
  cases h : policy c with
  | none => simp [h] at allowed
  | some g => exact ⟨g,rfl,point.mp (by simpa [h] using allowed.2)⟩

#print axioms point
#print axioms coverage
#print axioms covered
#print axioms redacted
#print axioms allFiles
#print axioms needRoot
#print axioms decodedRules
#print axioms noDenial
#print axioms rootMeaning
#print axioms total
#print axioms effectivePoint
end Wvn.ScopeRoots
