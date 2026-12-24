import FrameIndependence
/- PS-CORE-04. Roles supplied to permitted are EffectiveRoles of the
   requested Repository at this cut. Read uses code 0 in this matrix.
   It is a read operation, distinct from the GenesisBootstrap slot. -/
namespace Wvn.RoleMatrix
open FrameIndependence (Key admit)

def required : Nat → List Nat
  | 0 => [0,1,2,3,4,5]
  | 10 | 11 | 16 | 17 => [0,1,2]
  | 12 => [0,1,2,3,4]
  | 15 => [0,1,2,4]
  | 18 | 19 | 21 => [0,1,2,5]
  | _ => []

def permitted (grants : List (String × Nat)) (p : String) (op : Nat) :=
  (required op).any (fun n => decide ((p,n) ∈ grants))

def effective (global localMask : Nat) (i : Nat) :=
  decide (i < 6) && (localMask.testBit i || (i == 0 && global.testBit 0))

def roles (global localMask : Nat) :=
  (List.range 6).filter (effective global localMask)

def overlap (global localMask op : Nat) :=
  (required op).any (effective global localMask)

def reads (repo p : String) (op : Nat) :=
  Key.role none p 0 :: (required op).map (Key.role (some repo) p)

theorem someRole (yes : permitted grants p op = true) :
    ∃ i ∈ required op, (p,i) ∈ grants := by simpa [permitted] using yes

theorem action (g l op : Nat) (p : String) :
    permitted ((roles g l).map (Prod.mk p)) p op = overlap g l op := by
  apply Bool.eq_iff_iff.mpr
  simp only [permitted,overlap,List.any_eq_true]
  apply exists_congr
  intro i
  simp [roles,effective, and_left_comm, and_assoc, and_comm]

theorem localRole (m : k ∈ required op) : Key.role (some r) p k ∈ reads r p op := by
  simp [reads,m]

theorem blocksRevoke (key : k = Key.role none p 0 ∨
    ∃ i ∈ required op, k = Key.role (some r) p i) :
    admit [⟨[],[k]⟩,⟨reads r p op ++ extra,w⟩] = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have here : k ∈ reads r p op := by
    rcases key with rfl | ⟨i,m,rfl⟩
    · exact List.mem_cons_self
    · exact localRole m
  exact FrameIndependence.pairConflict (k := k) ok List.mem_cons_self
    (.inl (List.mem_append_left _ here))

theorem crossed :
    overlap 0 16 15 = true ∧ overlap 0 16 17 = false ∧
    overlap 0 32 19 = true ∧ overlap 32 0 19 = false ∧
    overlap 0 8 12 = true ∧ overlap 0 8 10 = false := by decide

#print axioms someRole
#print axioms action
#print axioms localRole
#print axioms blocksRevoke
#print axioms crossed

end Wvn.RoleMatrix
