import Snapshot
/- §3.1. Hold an admitted Backup snapshot through a potentially long
   restore. Read the authoritative ledger independently. Stop ordinary
   mutation and new backup admission until installation. The same cut
   may be retained by other backups with different expiration times. -/
namespace Wvn.Restore
open Store Retention Graph Snapshot

variable {M P : Type} {edge : M → M → Prop} {inside : P → M → Prop}
variable {s u : World M P} {l : List (Entry M P)} {e : Entry M P}
variable {now later body : Nat} {objects : Uploads M P}

def protect (l : List (Entry M P)) (e : Entry M P) (t : Nat) (i : Image M P) :=
  i = e.image ∨ protects l t i

theorem shrink (s : World M P) (r : Image M P → Prop)
    (subset : ∀ i, r i → s.retained i) :
    Step edge inside s {s with retained := r} := by
  refine .normal (.hold _) ?_ (fun i h => .inl (subset i h))
  intro p
  let next := {s with retained := r}
  by_cases still : (key next p).held
  · have old : (key s p).held := by
      rcases still with active | ⟨i,kept,listed⟩
      · exact .inl active
      · exact .inr ⟨i,subset i kept,listed⟩
    change Physical.Move _ (key next p)
    have same : (key next p).held = (key s p).held :=
      propext ⟨fun _ => old,fun _ => still⟩
    have eq : key next p = key s p := by
      simp only [key,next] at same ⊢
      rw [same]
    rw [eq]
    exact .hold _
  · have eq : key next p = {key s p with held := False} := by
      simp only [key,next] at still ⊢
      simp [still]
    change Physical.Move _ (key next p)
    rw [eq]
    exact .unpin

-- An uninterrupted hold is recorded at selection. A clock advance
-- retires only expired registry entries outside the hold. Intervening
-- off-lock work, restart and remote I/O cannot replace the registry.
inductive During (edge : M → M → Prop) (inside : P → M → Prop)
    (l : List (Entry M P)) (e : Entry M P) : World M P → Nat → Prop where
  | start {s : World M P} {t : Nat} (history : History edge inside s)
      {obj : Uploads M P} {id : Nat} (sealedCut : Sealed obj l t e id) (registry : s.retained = protects l t) :
      During edge inside l e s t
  | work {s u : World M P} {t : Nat} (prior : During edge inside l e s t)
      (move : Step edge inside s u) (same : u.retained = s.retained) :
      During edge inside l e u t
  | tick {s : World M P} {t : Nat} (prior : During edge inside l e s t)
      (v : Nat) (forward : t ≤ v) :
      During edge inside l e {s with retained := protect l e v} v

theorem safe (h : During edge inside l e s now) :
    History edge inside s ∧ s.retained = protect l e now := by
  induction h with
  | start history receipt registry =>
    refine ⟨history,?_⟩
    rw [registry]
    funext i
    apply propext
    refine ⟨Or.inr,?_⟩
    rintro (eq | live)
    · exact ⟨e,receipt.live.recorded,eq.symm,receipt.live.timely⟩
    · exact live
  | work _ step same ih => exact ⟨.next ih.1 step,same.trans ih.2⟩
  | tick _ v forward ih =>
    refine ⟨.next ih.1 (shrink _ _ ?_),rfl⟩
    rw [ih.2]
    rintro i (eq | ⟨other,recorded,cut,valid⟩)
    · exact .inl eq
    · exact .inr ⟨other,recorded,cut,Nat.lt_of_le_of_lt forward valid⟩

theorem stillProtected (h : During edge inside l e s now) {p : P} (member : e.image.packs p) :
    s.bytes p ∧ ¬ s.deleting p := by
  obtain ⟨history,registry⟩ := safe h
  exact manifestDurable history (by rw [registry]; exact .inl rfl) member

def installed (s : World M P) (l : List (Entry M P)) (e : Entry M P) (t : Nat) :=
  {restore s e.image with retained := protects l t}

theorem close (h : During edge inside l e s now) :
    History edge inside (installed s l e now) ∧
    snapshot (installed s l e now) = e.image ∧
    (∀ b, From edge e.image.roots b → ReadableAt inside (installed s l e now) b) ∧
    (∀ other, other ∈ l → now < other.deadline → ∀ p, other.image.packs p →
      (installed s l e now).bytes p ∧ ¬ (installed s l e now).deleting p) := by
  obtain ⟨history,registry⟩ := safe h
  have kept : s.retained e.image := by rw [registry]; exact .inl rfl
  have loaded := History.next history (.load kept)
  have finished : History edge inside (installed s l e now) := by
    refine .next loaded (shrink _ _ ?_)
    change ∀ i, protects l now i → s.retained i
    rw [registry]
    exact fun _ => Or.inr
  refine ⟨finished,rfl,fun _ member => readable finished (.inl member),?_⟩
  intro other recorded valid p listed
  exact manifestDurable finished ⟨other,recorded,rfl,valid⟩ listed

-- No upper bound on the delay. The original source may have expired by
-- the time of this installation. The source must have been live at start.
theorem stalls (history : History edge inside s) (receipt : Sealed objects l now e body)
    (ledger : s.retained = protects l now) (elapsed : now ≤ later) :
    ∀ b, From edge e.image.roots b →
      ReadableAt inside (installed {s with retained := protect l e later} l e later) b :=
  (close (During.tick (.start history receipt ledger) later elapsed)).2.2.1

theorem noLateAdmission (tooLate : e.deadline ≤ now) : ¬ Sealed objects l now e body :=
  fun sealedCut => Nat.not_lt_of_ge tooLate sealedCut.live.timely

#print axioms shrink
#print axioms safe
#print axioms stillProtected
#print axioms close
#print axioms stalls
#print axioms noLateAdmission
end Wvn.Restore
