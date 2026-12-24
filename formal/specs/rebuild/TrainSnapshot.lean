import QueueJournal
import BranchProtection
import ProjectionGuard

/- PS-PROJ-06. Coordinate 33 groups five Repository observations.
   Group consumption is the local trace of co-landings. Hidden group IDs
   never appear in the bundle. Foreign non-reuse and roster checks
   require the full prefix, independently of this projection. -/
namespace Wvn.TrainSnapshot
open BranchProtection (Roster Tip primary active move)
open QueueCut (view history spent replay)
open QueueProjection (Row localRows)
open LandingGroup (Branch)

structure Cell where
  entries : List Row
  landed : List String
  nextId : Nat
  policies : List Tip
  primaryBranch : Option Branch
  deriving DecidableEq

def read (r : String) (s : QueueCut.State) (b : Roster) : Cell :=
  ⟨localRows r s.live,spent (view r s),history r s + 1,active b.tips r,primary b r⟩

theorem localRead : read r (view r s) b = read r s b := by
  simp [read,view,history,spent,localRows,QueueLanding.prior,List.filter_filter]

theorem accepted (ok : replay h s xs = some t) :
    read r ((xs.map (QueueCut.scope r)).foldl QueueCut.filtered (view r s)) b =
      read r t b := by
  rw [QueueCut.observation ok,localRead]

theorem signedCut (ok : QueueJournal.step anchor s f = some t) :
    ∃ p, LogSchemas.parts f.raw = some p ∧
      p.entries.foldlM BranchProtection.observe s.branches = some t.branches ∧
      (QueueJournal.localStep r (view r s.queue) f).map (fun q => read r q t.branches) =
        some (read r t.queue t.branches) := by
  obtain ⟨_,p,_,_,wire,_⟩ := QueueJournal.components ok
  refine ⟨_,wire,QueueJournal.branchCut ok wire,?_⟩
  rw [QueueJournal.localObservation ok,Option.map_some,localRead]

theorem selectHere (ok : move b key = some out) :
    read key.1 s out = {read key.1 s b with primaryBranch := some key} ∧
    ∃ d, (key,d) ∈ (read key.1 s b).policies := by
  obtain ⟨⟨d,h⟩,same,chosen,_⟩ := BranchProtection.selected ok
  exact ⟨by simp [read,same,chosen],d,BranchProtection.newest.mpr ⟨rfl,h⟩⟩

theorem selectElsewhere (ok : move b key = some out) (other : r ≠ key.1) :
    read r s out = read r s b := by
  obtain ⟨_,same,_,fixed⟩ := BranchProtection.selected ok
  simp [read,same,fixed r other]

theorem policy (yes : (k,d) ∈ (read r s b).policies) :
    k.1 = r ∧ b.tips.reverse.lookup k = some d := BranchProtection.newest.mp yes

theorem projected : 33 ∈ ProjectionProduct.indices 5 ∧
    33 ∈ ProjectionGuard.targets 2 ∧ 33 ∈ ProjectionGuard.targets 7 ∧
    33 ∈ ProjectionGuard.targets 16 ∧ 33 ∈ ProjectionGuard.targets 17 := by decide

#print axioms localRead
#print axioms accepted
#print axioms signedCut
#print axioms selectHere
#print axioms selectElsewhere
#print axioms policy
#print axioms projected
end Wvn.TrainSnapshot
