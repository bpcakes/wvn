import EffectJournal
/- §9.4. One dispatch in the worked Release rollout. The applied,
   halted and retry paths share an origin and an actual Repository
   history. Driver observations and signed stop evidence are inputs. -/
namespace Wvn.EffectExample
open JournalProjection EffectRecord JobBinding DeliveryExample

def appliedEvidence : EffectDecision.Evidence :=
  {TargetLedger.absent with observation := some ⟨some 70,false⟩}

def sourceAt (n : Nat) (k : Key) (src : Source) : Option EffectDecision.Evidence :=
  if k ≠ effectKey then none else
  match n,src.evidence,src.operator with
  | 8,70,none => some appliedEvidence
  | 7,71,none => some TargetLedger.absent
  | 7,72,none => some TargetLedger.late
  | _,_,_ => none

def first := start effectKey 5 []
def done (reply : TargetRecovery.Reply) := {first with latest := some (targetRecord reply)}
def empty : Table := fun _ => none
def table (row : Row) := put empty effectKey.op row
def now (s : State) := s.targets.bind (fun t => t effectKey.op)

theorem initialTable : initial.targets = some empty := by rfl

theorem pending :
    lost.targets = some (table first) ∧ (project initial submitted).targets = some (table first) ∧
    now (project initial submitted) = some first ∧ first.unresolved ∧
    ¬Recovery.Uncertain (project initial submitted) deploy := by
  refine ⟨rfl,rfl,rfl,.inl rfl,?_⟩
  change ¬ Recovery.Uncertain (step (step lost (.settleJob (origin deploy) 7 noArtifacts))
    (.transitionDeployment _)) deploy
  exact Recovery.settlement lost deploy 7 noArtifacts (by
    change Recovery.Uncertain (step (step _ (.dispatchJob deploy 5)) (.transitionDeployment _)) deploy
    simp [Recovery.Uncertain,step]) (by
      change (step (step _ (.dispatchJob deploy 5)) (.transitionDeployment _)).issuedAt (key deploy) < 7
      simp [step])

theorem checked (which : reply = .applied 70 ∨ reply = .notApplied ∨ reply = .unknown) :
    EffectJournal.Checked sourceAt first (targetRecord reply) := by
  rcases which with rfl | rfl | rfl
  · exact ⟨rfl,by decide,by decide,appliedEvidence,rfl,rfl,rfl⟩
  · exact ⟨rfl,by decide,by decide,TargetLedger.absent,rfl,rfl,rfl⟩
  · exact ⟨rfl,by decide,by decide,TargetLedger.late,rfl,rfl,rfl⟩

theorem review (db : State) (has : db.targets = some (table first))
    (which : reply = .applied 70 ∨ reply = .notApplied ∨ reply = .unknown) :
    EffectJournal.admissible sourceAt db (observed reply) :=
  ⟨table first,first,has,by cases which with
    | inl applied => rw [applied]; rfl
    | inr other => rcases other with rfl | rfl <;> rfl,checked which⟩

theorem rolloutLog : EffectJournal.Verified sourceAt initial stages := by
  exact .next trivial (.next rfl (.next trivial (.next trivial (.next trivial
    (.next (review _ (by rfl) (.inl rfl))
     (.next trivial (.next trivial (.next trivial .empty))))))))

noncomputable def held := lostLog ++ [observed .unknown,send .applying .haltedUnknown]
noncomputable def renewed := lostLog ++ [observed .notApplied,.dispatchJob retry 8]

theorem heldLog : EffectJournal.Verified sourceAt initial held := by
  exact .next trivial (.next rfl (.next trivial
    (.next (review _ (by rfl) (.inr (.inr rfl))) (.next trivial .empty))))

theorem retryLog : EffectJournal.Verified sourceAt initial renewed := by
  exact .next trivial (.next rfl (.next trivial
    (.next (review _ (by rfl) (.inr (.inl rfl))) (.next rfl .empty))))

theorem rolloutCut (cursor : Nat) :
    let db := project (project initial (stages.take cursor)) (stages.drop cursor)
    DeploymentTrace.Corresponds plan db .active ∧
      now db = some (done (.applied 70)) ∧ (done (.applied 70)).phase = .applied 70 ∧
      EffectJournal.Usable db := by
  refine ⟨(resume cursor).1,?_,rfl,EffectJournal.resume ?_ rolloutLog cursor⟩
  · rw [JournalProjection.cut]
    rfl
  · exact ⟨empty,initialTable,by simp [empty,EffectJournal.Good]⟩

theorem heldCut (cursor : Nat) :
    let db := project (project initial (held.take cursor)) (held.drop cursor)
    DeploymentTrace.Corresponds plan db .haltedUnknown ∧ now db = some (done .unknown) ∧
    (done .unknown).unresolved ∧ ¬EffectJournal.Usable (step db (.dispatchJob retry 8)) := by
  dsimp only
  refine ⟨(haltedCut cursor).1,?_,.inr rfl,?_⟩
  · rw [JournalProjection.cut]
    rfl
  · rw [JournalProjection.cut]
    have bad : (step (project initial held) (.dispatchJob retry 8)).targets = none := by rfl
    simp [EffectJournal.Usable,bad]

theorem renewedCut (cursor : Nat) :
    let db := project (project initial (renewed.take cursor)) (renewed.drop cursor)
    ∃ r, now db = some r ∧ r.key.op = effectKey.op ∧ r.phase = .pending ∧
      r.used = [2,1] ∧ ¬EffectJournal.Usable (step db (.dispatchJob deploy 9)) := by
  dsimp only
  rw [JournalProjection.cut]
  have bad : (step (project initial renewed) (.dispatchJob deploy 9)).targets = none := by rfl
  exact ⟨start ⟨origin retry,effectKey.op,5⟩ 8 [1],rfl,rfl,rfl,rfl,
    by simp [EffectJournal.Usable,bad]⟩

#print axioms initialTable
#print axioms pending
#print axioms checked
#print axioms review
#print axioms rolloutLog
#print axioms heldLog
#print axioms retryLog
#print axioms rolloutCut
#print axioms heldCut
#print axioms renewedCut
end Wvn.EffectExample
