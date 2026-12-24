import Service
import DecisionExample
/- Exercise the derived views from empty physical and logical stores.
   There is one Pack, two Changes in the same Repository, stateless
   reuse, a Branch and two different policy requirements. -/
namespace Wvn.ServiceExample
open Service Witness Index Store Graph
abbrev S := Service.State Unit
abbrev H := Service.History children inside id

def openRow (s : S) (i : Nat) (base : Nat → Prop) : S :=
  sessions s (Session.start s.ledger i 2 1 200 base)

def first := openRow boot 0 no
def held : S := {first with world := {first.world with pending := fun _ i => i = 0}}
def put : S := {held with world :=
  {held.world with bytes := fun _ => True,confirmed := held.world.pending}}
def r0 : Session.Row Nat := ⟨2,1,no,0,200⟩
noncomputable def published := commit put children inside id q0 r0 (fun _ => True)
noncomputable def seeded := tip published 1 7 0
noncomputable def second := openRow seeded 1 base
def r1 : Session.Row Nat := ⟨2,1,base,0,200⟩
noncomputable def next := commit second children inside id q1 r1 (fun _ => False)
noncomputable def ready := sessions next {next.ledger with now := 100}

theorem firstStage : H put := by
  have b : H first := .step .start (.session (.openRow 0 2 1 200 no (fun h => h)
    (by decide) (by decide)))
  have c : H held := by
    refine .step b (.storage held.world rfl ?_ (fun _ h => .inl h))
    intro p
    have move := Physical.Move.reserve (c := key first.world p) 0 (fun h => h)
    simpa [key,held,first,openRow,sessions,boot,empty] using move
  refine .step c (.storage put.world rfl ?_ (fun _ h => .inl h))
  intro p
  have move := Physical.Move.put (c := key held.world p) 0 rfl
  simpa [key,put,held,first,openRow,sessions,boot,empty] using move

theorem initialBranch : H seeded := by
  have firstCommit : H published := by
    refine .step firstStage (.publish q0 r0 (fun _ => True)
      ⟨⟨rfl,by decide⟩,rfl,rfl⟩ rfl rfl ?_ (fun _ h => False.elim h) ?_
      (fun _ _ => rfl))
    · exact fun ⟨_,hit,_⟩ => List.not_mem_nil hit
    · intro b visit
      have path := (pruned.mp visit).1
      cases path with
      | root => exact .inl ⟨(),True.intro,.inl rfl⟩
      | edge _ e => exact .inl ⟨(),True.intro,.inl e.2⟩
  exact .step firstCommit (.bootstrap 1 7 0 rfl ⟨q0.key,.head _,rfl⟩)

theorem reuse : H second := by
  refine .step initialBranch (.session (.openRow 1 2 1 200 base ?_ (by decide) (by decide)))
  exact fun h => h.elim id (by decide)

theorem submitted : H ready := by
  have again : H next := by
    refine .step reuse (.publish q1 r1 (fun _ => False)
      ⟨⟨rfl,by decide⟩,rfl,rfl⟩ rfl rfl ?_ (fun _ h => .inr h) ?_
      (fun _ h => False.elim h))
    · rintro ⟨k,hit,_⟩
      change (k,1) ∈ [(q0.key,0)] at hit
      simp at hit
    · intro b visit
      refine .inr ⟨(),.inr True.intro,?_⟩
      cases (pruned.mp visit).1 with
      | root => exact .inr rfl
      | edge _ e => exact .inl e.2
  exact .step again (.session (.time _ 100 (by decide)))

theorem advanced :
    H (tip ready 1 7 1) ∧ (tip ready 1 7 1).tips 1 7 = some 1 ∧
    Decision.Bytes children inside ready.world 0 ∧ Decision.Bytes children inside ready.world 1 := by
  have current : Current id ready land 7 0 := ⟨rfl,rfl,rfl,rfl⟩
  have result := landSafe submitted current allowed
  exact ⟨result.1,rfl,result.2.2.2.1,result.2.2.1⟩

#print axioms firstStage
#print axioms initialBranch
#print axioms reuse
#print axioms submitted
#print axioms advanced
end Wvn.ServiceExample
