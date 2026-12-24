import DecisionExample
import Restore
/- The Pack already contains two Trees. A new root appears after booking
   without adding a Pack. Seal that cut, then install it after expiry. -/
namespace Wvn.BackupExample
open Witness Graph Index Store Retention Snapshot

def cut : S :=
  {book cached with idx := publish cached.idx children inside base 1 (fun _ => False) no}
def entry : Entry Nat Unit := ⟨7,snapshot cut,10⟩
def registered := enroll cut [] entry 4
def objects : Uploads Nat Unit :=
  ⟨fun id => if id = 7 then some (42,snapshot cut) else none,
   fun id => if id = 7 then some (42,entry) else none⟩

theorem delayedCut : BeforeCut children inside cached cut := by
  refine .step .start (.normal (.commit base 1 (fun _ => False) no ?_ ?_ ?_) ?_
    (fun _ kept => .inl kept)) (fun _ h => .inr h)
  · exact fun _ h => .inr h
  · exact fun _ h => False.elim h
  · intro b visit
    refine ⟨(),.inl (.inr True.intro),?_⟩
    cases (pruned.mp visit).1 with
    | root => exact .inr rfl
    | edge _ e => exact .inl e.2
  · intro p
    simpa [cut,key,book,publish,extend,cached,empty,clean] using
      Physical.Move.hold (key (book cached) p)

theorem changeOnlyRoots : Matching cached cut entry ∧ ¬ cached.idx.roots 1 ∧ cut.idx.roots 1 := by
  refine ⟨⟨?_,rfl⟩,?_,.inr rfl⟩
  · funext p
    simp [cut,publish,extend]
  · simp [cached,publish,empty,clean]

theorem sealedBackup : Sealed objects [entry] 4 entry 42 ∧ History children inside registered := by
  have first := (Joint.joint firstRead).history
  have registry : cut.retained = protects [] 4 := by
    funext x
    simp [cut,book,cached,empty,protects]
  have result := acknowledge (objects := objects) (body := 42) first delayedCut
    changeOnlyRoots.1 registry (by decide) (by simp) .initial (by decide) rfl rfl
  exact ⟨result.1,result.2.1⟩

def late := {registered with retained := Restore.protect [entry] entry 25}
def installed := Restore.installed late [entry] entry 25

theorem lateInstall : History children inside installed ∧ installed.idx.roots 1 ∧
    ReadableAt inside installed 1 ∧ ReadableAt inside installed 0 ∧
    (∀ i, ¬ installed.retained i) ∧ ¬Sealed objects [entry] 25 entry 42 := by
  have start : Restore.During children inside [entry] entry registered 4 :=
    .start sealedBackup.2 sealedBackup.1 rfl
  have finish := Restore.close (Restore.During.tick start 25 (by decide))
  refine ⟨finish.1,changeOnlyRoots.2.2,finish.2.2.1 1 ⟨1,changeOnlyRoots.2.2,.root⟩,
    finish.2.2.1 0 ⟨1,changeOnlyRoots.2.2,.edge .root ⟨rfl,rfl⟩⟩,?_,
    Restore.noLateAdmission (by decide)⟩
  simp [installed,Restore.installed,protects,entry]

#print axioms delayedCut
#print axioms changeOnlyRoots
#print axioms sealedBackup
#print axioms lateInstall
end Wvn.BackupExample
