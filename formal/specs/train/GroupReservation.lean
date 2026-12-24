import QueueCut

/- PS-MUT-00. A group can be occupied by only one admission per
   Repository, across *all* branches. The serial test is a negative control. The
   QueueAdmissionFence preflight covers all branches.
   No digest equality or foreign admission is needed for this test. -/
namespace Wvn.GroupReservation
open QueueProjection QueueAuthority FrameIndependence
open WireCbor (Data)

def touched (q : List Row) (e : Exit) (r g : String) : Bool :=
  e.advanced.isNone && q.any fun y => targets y e && y.repo == r && binding y == some g

def conflict (q : List Row) (e : Exit) (x : Row) :=
  (binding x).any (touched q e x.repo)

def afterExit (q : List Row) (e : Exit) :=
  q.filterMap (transform [e])

def orders (q : List Row) (e : Exit) (x : Row) :=
  [permits q e && available [] (afterExit q e) x,
   available [] q x && permits (q ++ [x]) e,
   !conflict q e x]

theorem sameMembership (notTouched : touched q e r g = false) :
    occupied (afterExit q e) r g = occupied q r g := by
  induction q with
  | nil => rfl
  | cons y q ih =>
    have rest : touched q e r g = false := by
      unfold touched at notTouched ⊢
      simp only [List.any_cons] at notTouched
      cases h : e.advanced <;> simp [h] at notTouched ⊢
      exact notTouched.2
    specialize ih rest
    cases t : targets y e with
    | false =>
      simp only [afterExit,List.filterMap_cons,transform,List.find?_cons,t] at ih ⊢
      simp [occupied] at ih ⊢
      rw [ih]
    | true =>
      cases a : e.advanced with
      | none =>
        have drop : (y.repo == r && binding y == some g) = false := by
          simp [touched,a,t] at notTouched
          simpa using notTouched.1
        simp [afterExit,transform,t,a,occupied,drop] at ih ⊢
        exact ih
      | some rev =>
        simp [afterExit,transform,t,a,occupied,binding] at ih ⊢
        rw [ih]

theorem stable (safe : conflict q e x = false) :
    available spent (afterExit q e) x = available spent q x := by
  cases h : binding x with
  | none => simp [available,h]
  | some g =>
    have nt : touched q e x.repo g = false := by simpa [conflict,h] using safe
    simp [available,h,sameMembership nt]

theorem symmetric (safe : conflict q e x = false) (other : targets x e = false) :
    (permits q e && available spent (afterExit q e) x) =
    (available spent q x && permits (q ++ [x]) e) := by
  have sameHit : (q ++ [x]).find? (fun y => targets y e) =
      q.find? (fun y => targets y e) := by simp [List.find?_append,other]
  rw [stable safe,Bool.and_comm]
  unfold permits
  rw [sameHit]

-- The values below stand for already decoded rows. The interoperability
-- controls supply full signed requests and actual group commitments.
def d : SequenceWire.Digest := ⟨1,ByteArray.empty⟩
def g : Group := ⟨"g",ByteArray.empty,2,d⟩
def old : Row := ⟨"payroll","main","chg_one",1,d,none,some g⟩
def incoming : Row := ⟨"payroll","next","chg_two",2,d,none,some g⟩
def leave : Exit := ⟨"payroll",some "main","chg_one",.withdraw,false,none,none⟩
def takeSlot := (WorkAccess.enqueue "payroll" "next" "chg_two" none).uses
def revoke : Access := ⟨[.repoQueue "payroll" "main",.repoQueueSeq "payroll"],[.repoChange "payroll" "chg_one"]⟩

theorem selectors :
    (WorkAccess.queue {} "payroll" (.array [.nat 1,.array [.text "main",.text "chg_one"]])).map
      SlotAuthority.Step.uses = some revoke ∧
    admit [takeSlot,revoke] = false ∧ admit [revoke,takeSlot] = false :=
  ⟨rfl,by decide,by decide⟩

theorem mismatch : orders [old] leave incoming = [true,false,false] := by decide

theorem nextFrame : available [] (afterExit [old] leave) incoming = true := by decide

#print axioms sameMembership
#print axioms stable
#print axioms symmetric
#print axioms selectors
#print axioms mismatch
#print axioms nextFrame
end Wvn.GroupReservation
