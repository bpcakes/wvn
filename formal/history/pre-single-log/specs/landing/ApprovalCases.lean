import PolicyCut
/- §§7.1 and 7.3. Regressions for the old Approval path and sign-off
   rules, paired with concrete accepted executions of each exception. -/
namespace Wvn.ApprovalCases
open Approval Graph PolicyCut

-- Revisions 0, 1, 2 are in one Evolog. Revision 0 alone was reviewed.
-- Two successive clean automatic steps are the only permitted links.
def history : Evolog.Log Nat where
  known r := r ≤ 2
  head r := r = 2
  parent r p := r ≤ 2 ∧ r = p + 1
  rank r := r
  next := 3

theorem historySafe : Evolog.Safe history := by
  constructor
  · intro r hr
    change r ≤ 2 at hr
    change r < 3
    omega
  · intro a b hab
    change a ≤ 2 ∧ a = b + 1 at hab
    change a ≤ 2 ∧ b ≤ 2 ∧ b < a
    omega
  · intro a
    change a = 2 ↔ a ≤ 2 ∧ ¬∃ b, b ≤ 2 ∧ b = a + 1
    constructor
    · rintro rfl
      exact ⟨Nat.le_refl _,fun ⟨b,h,e⟩ => by omega⟩
    · rintro ⟨h,no⟩
      have tight : ¬ a + 1 ≤ 2 := fun e => no ⟨a + 1,e,rfl⟩
      omega
  · intro r hr
    change r ≤ 2 at hr
    refine ⟨2,rfl,?_⟩
    have e21 : history.parent 2 1 := ⟨by decide,rfl⟩
    have e10 : history.parent 1 0 := ⟨by decide,rfl⟩
    have cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases cases with h|h|h <;> subst r
    · exact .edge (.edge .root e21) e10
    · exact .edge .root e21
    · exact .root

def off : Nat → Prop := fun _ => False
def unused : Locks := ⟨off,off,off,off,off,off,off,off,off,off,off⟩
def facts : Facts where
  repo := 1
  change := 1
  log := history
  tree r := r
  base r := r + 10
  review _ _ r _ _ := r = 0
  cleanRebase b old target :=
    if b = old+10 ∧ target = b+1 then some (old+1) else none
  sameMetadata _ _ := True
  content tree _ := some tree
  site _ _ _ := ⟨.unknown,false,false,false,false⟩
  allowProse := False
  output _ _ _ _ := ⟨False,False,False,False,False,False,unused⟩
  protectedChecks _ := True
  windowTip := 2

theorem chainedRejected :
    projected facts 0 11 = some 1 ∧ projected facts 1 12 = some 2 ∧ ¬Authorized facts 2 := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨a,⟨_,review⟩,path⟩
  change a = 0 at review
  subst a
  obtain ⟨t,hit,_⟩ := directOnly path (by decide)
  change none = some t at hit
  contradiction

def repaired : Facts :=
  {facts with
    base := fun r => if r = 0 then 10 else 11
    site := fun _ _ _ => ⟨.metadata,false,false,false,true⟩
    output := fun _ _ _ _ => ⟨True,True,True,True,True,True,unused⟩}

theorem oneThenRegenerate : Authorized repaired 2 := by
  refine ⟨0,⟨by change (0:Nat) ≤ 2; decide,rfl⟩,.inr ⟨trivial,trivial,1,rfl,?_⟩⟩
  exact fun _ _ => .inr ⟨trivial,trivial,trivial,trivial,trivial,.inl ⟨rfl,trivial⟩⟩

theorem wrongTip : ¬ Authorized {repaired with base := fun r => r + 10} 2 := by
  rintro ⟨a,⟨_,h⟩,path⟩
  change a = 0 at h
  subst a
  obtain ⟨t,hit,_⟩ := directOnly path (by decide)
  change none = some t at hit
  contradiction

def document (region : Region) : Facts :=
  {repaired with
    allowProse := True
    site := fun _ _ _ => ⟨region,true,false,false,true⟩}

theorem proseAllowed : Authorized (document .prose) 2 := by
  refine ⟨0,⟨by change (0:Nat) ≤ 2; decide,rfl⟩,.inr ⟨trivial,trivial,1,rfl,?_⟩⟩
  exact fun _ _ => .inl ⟨trivial,rfl,rfl,rfl,rfl,rfl⟩

theorem proseRejected {r : Region} (deny : r ∉ [.prose,.metadata,.lockfile]) :
    ¬Authorized (document r) 2 := by
  rintro ⟨a,⟨_,h⟩,path⟩
  change a = 0 at h
  subst a
  obtain ⟨t,hit,rest⟩ := directOnly path (by change (10:Nat) ≠ 11; decide)
  change some 1 = some t at hit
  have eq := forbidden (p := 0) rest deny
  cases Option.some.inj hit
  change some 1 = some 2 at eq
  contradiction

theorem exclusions :
    ¬Authorized (document .assertion) 2 ∧ ¬Authorized (document .doctest) 2 ∧
    ¬Authorized (document .directive) 2 ∧ ¬Authorized (document .checkedFence) 2 ∧
    ¬Authorized (document .test) 2 ∧ ¬Authorized (document .irreversible) 2 :=
  ⟨proseRejected (by decide),proseRejected (by decide),proseRejected (by decide),
   proseRejected (by decide),proseRejected (by decide),proseRejected (by decide)⟩

def wide : Evidence.Check := {Witness.check 1 with approvedEnvs := fun i => i = 0 ∨ i = 1}
def policy (c : Evidence.Check) : Policy := ⟨200,[1],0,0,[],[c],[],[c],0⟩

theorem rotationRejected :
    ¬noWeaker (policy wide) {(policy (Witness.check 1)) with digest := 201} := by
  apply rotation (old := wide) (fp := 0) (.head _) (.inl rfl)
  intro c mem _
  have eq : c = Witness.check 1 := List.mem_singleton.mp mem
  subst c
  exact (by decide : (0:Nat) ≠ 1)

theorem shorterAge : noWeaker (policy wide)
    {(policy {wide with maxAge := some 1}) with digest := 202} := by
  exact ⟨rfl,rfl,rfl,rfl,.inr ⟨wide,.head _,2,1,rfl,by decide,rfl,rfl,rfl,rfl⟩⟩

theorem addCheck : noWeaker {(policy wide) with landing := [],digest := 203} (policy wide) := by
  exact ⟨rfl,rfl,rfl,rfl,.inl ⟨rfl,.inr (.inl
    ⟨rfl,⟨wide,[],[],.head _,by simp,rfl,rfl⟩,rfl⟩)⟩⟩

#print axioms historySafe
#print axioms chainedRejected
#print axioms oneThenRegenerate
#print axioms wrongTip
#print axioms proseAllowed
#print axioms proseRejected
#print axioms exclusions
#print axioms rotationRejected
#print axioms shorterAge
#print axioms addCheck
end Wvn.ApprovalCases
