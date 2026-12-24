import DeleteCut
import ReadCut

/- PS-MUT-GC-01. The pack object write and the conditional journal
   append are distinct operations. A provider drain is an external
   contract covering submissions up to a fence. A probe observes the
   prefix at the check instant. It cannot resolve a later append. -/
namespace Wvn.OrphanAdmission
open DeleteCut PackLifecycle LogBounds

structure Sample where
  modified : Nat
  fenced : Nat
  now : Nat
  owner : Nat
  tipEpoch : Nat
  applied : Nat
  tipLen : Nat
  pending : Bool
  deriving DecidableEq

def elapsed (start now duration : Nat) :=
  decide (now < M ∧ start ≤ now ∧ duration ≤ now - start)

def ready (x : Sample) :=
  old x.modified x.now && elapsed x.fenced x.now 600000 && !x.pending &&
    decide (0 < x.applied ∧ x.applied = x.tipLen ∧ x.tipLen < M-1 ∧
      0 < x.owner ∧ x.owner = x.tipEpoch ∧ x.tipEpoch < M)

def mark (x : Sample) (s : DeleteCut.State) :=
  if ready x then DeleteCut.step both s .mark else none

theorem boundary (h : mark x s = some t) :
    x.modified + 86400000 < x.now ∧ x.fenced + 600000 ≤ x.now ∧
    x.owner = x.tipEpoch ∧ x.applied = x.tipLen ∧ x.pending = false ∧
    s.puts = 0 ∧ s.offers = 0 ∧ s.active = false := by
  unfold mark at h
  split at h
  · rename_i ok
    obtain ⟨off,put,inactive⟩ := noPending h
    simp only [ready,Bool.and_eq_true,Bool.not_eq_true',strictAge,elapsed,decide_eq_true_eq] at ok
    exact ⟨ok.1.1.1.1,by omega,by omega,by omega,ok.1.2,put,off,inactive⟩
  · contradiction

theorem session (h : mark x s = some t) (order : born ≤ x.modified) :
    live born expires x.now = false := by
  have limit := (boundary h).1
  simp only [live,← Bool.not_eq_true,decide_eq_true_eq,lifeLimit]
  omega

theorem provider (h : mark x s = some t) (closed : sent ≤ x.fenced)
    (deadline : completed ≤ sent + 600000) : completed ≤ x.now := by
  have := (boundary h).2.1
  omega

theorem noCommit (h : mark x s = some t) (was : safe s)
    (later : LogReplay.replay (DeleteCut.step both) t ops = some u) :
    u.offers = 0 ∧ u.active = false := by
  unfold mark at h
  split at h
  · have g := invariant was h
    have marked : t.intent = true := by simp [DeleteCut.step] at h; obtain ⟨_,rfl⟩ := h; rfl
    have stays : ∀ t, t.intent = true → LogReplay.replay (DeleteCut.step both) t ops = some u →
        u.intent = true := by
      clear h g marked later
      induction ops with
      | nil => intro t yes eq; cases eq; exact yes
      | cons a xs ih =>
        intro t yes eq
        obtain ⟨m,first,last⟩ := LogReplay.committedPrefixes _ t u (before := [a]) (after := xs) eq
        have next : DeleteCut.step both t a = some m := first
        apply ih m _ last
        cases a <;> simp [DeleteCut.step] at next
        all_goals first | (obtain ⟨_,rfl⟩ := next) | subst m
        all_goals first | exact yes | rfl
    exact ((arbitrary later g).2.2.1 (stays _ marked later)).2
  · contradiction

theorem boundedAppend (valid : live born expiry atOffer = true)
    (before : born ≤ modified) (observed : old modified now = true)
    (extra : completed ≤ atOffer+600000) : completed < now := by
  simp only [live,lifeLimit,decide_eq_true_eq] at valid
  rw [strictAge] at observed
  omega

theorem elapsedCases : elapsed 0 299999 300000 = false ∧ elapsed 0 300000 300000 = true ∧
    elapsed 1 600000 600000 = false ∧ elapsed 1 600001 600000 = true := by decide

-- A minimal model with no bound or arbitration on the *journal*
-- operation. There is only one Pack PUT, and it has already finished.
def observation : Sample := ⟨1,1800000,86400002,1,1,2,2,false⟩
def pendingFrame : DeleteCut.State := ⟨0,1,true,false,false,false⟩

theorem unresolved :
    live 0 1800000 100 = true ∧
    LogReplay.replay (DeleteCut.step both) (initial 1) [.delivered,.offer] = some pendingFrame ∧
    ready observation = true ∧ mark observation pendingFrame = none ∧
    LogReplay.replay (DeleteCut.step ⟨true,false⟩) pendingFrame
      [.mark,.remove,.answer 0,.win] = some ⟨0,0,false,true,true,true⟩ := by decide

#print axioms boundary
#print axioms session
#print axioms provider
#print axioms noCommit
#print axioms boundedAppend
#print axioms elapsedCases
#print axioms unresolved

end Wvn.OrphanAdmission
