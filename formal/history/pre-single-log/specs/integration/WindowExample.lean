import LandingFrame
/- Nonempty admission and projection. IDs are opaque. Two Changes form
   the chain 0 → 2 → 1. The second depends on the first. A qualified
   cross-Tree Receipt covers the window. Another Landing aborts in the
   same frame and an independent Sequence allocator issues a value. -/
namespace Wvn.WindowExample
open QualifiedLanding Window JournalProjection LandingFrame

noncomputable def item (rev base : Nat) (last : Bool) (parent : Option Nat) : Candidate where
  facts := {Witness.facts with
    change := rev
    log := Evolog.add Evolog.start rev (fun _ => False)
    base := fun _ => base
    review := fun repo change revision tree old =>
      repo = 1 ∧ change = rev ∧ revision = rev ∧ tree = rev ∧ old = base}
  revision := rev
  isBatchTip := last
  policyEdit := false
  revert := false
  parentChange := parent
  conflict := False
  approval := rev
  reviewer := Sponsor.human
  attested := fun r p => r = rev ∧ p = Sponsor.human
  author := fun _ => Sponsor.worker
  rules := ⟨false,true⟩

def row : State where
  roster := [1]
  tips := fun b => if b = (1,4) then some 0 else none
  ceiling := 120
  native := fun repo => repo = 1
  roots := Sponsor.enrolled
  qualified := [pair]
  signers := Witness.ctx.enrolled

def view : JournalFrame.View := ⟨fun r => r = 1,fun _ => 0,0,120⟩

noncomputable def req : Request where
  repo := 1
  branch := 4
  first := 0
  last := 1
  maxBatch := 8
  items := [item 2 0 false none, item 1 2 true (some 2)]
  tree := id
  policy := fun _ => rules
  context := observed 1
  receipts := [nResult]
  irreversible := ⟨fun _ _ _ => False,fun _ _ => True,fun _ _ _ => none,
    fun _ _ _ _ _ _ _ _ => False⟩
  scopes := registry [pair]
  generation := 0
  landingId := 5
  maxReservationMs := 60
  checked := 0
  pinned := [(1,12),(1,13)]
  retract := fun _ _ => False
  ownerSignoff := fun b c => b = 0 ∧ c = 1
  requiredConsumers := fun r => r = (3,4)
  observed := fun _ => ⟨3,4,some 7,5⟩
  checkedTip := fun now _ => if now ≤ 100 then ⟨3,4,some 7,5⟩ else ⟨3,4,some 8,6⟩
  grantExpiry := 101
  authorized := True
  changesFree := True
  branchFree := True

theorem eligible (r b : Nat) (last : Bool) (parent : Option Nat) :
    Eligible row req (item r b last parent) := by
  refine ⟨rfl,rfl,rfl,?_,?_,⟨rfl,rfl⟩,id,StateLedger.unmodified _ _ _ _ _ _ rfl,?_,.inl rfl,
    Sponsor.autonomous,Sponsor.autonomous,?_,fun _ => rfl⟩
  · intro h
    simp [item,Evolog.add,Evolog.start]
  · exact Evolog.preserve Evolog.init id (fun _ h => h)
  · exact ⟨.inr rfl,rfl,rfl,rfl,rfl,rfl⟩
  · simp [item]

theorem admitted : Admitted row view req := by
  refine ⟨rfl,rfl,trivial,⟨trivial,trivial⟩,⟨rfl,rfl⟩,?_,rfl,?_,?_,?_,?_,?_,
    ⟨rfl,rfl,rfl,rfl,rfl⟩,?_,?_,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl,fun _ _ => rfl,?_,?_,?_,
    .inr ⟨rfl,rfl⟩,granted.baseChecks,granted.candidateChecks,fun _ _ h => False.elim h⟩
  · simp [req]
  · change 100 ≤ 120
    decide
  · change 1 ≤ 2
    decide
  · change 2 ≤ 8
    decide
  · change 0 ∉ [2,1]
    decide
  · change ([2,1] : List Nat).Nodup ∧ ([2,1] : List Nat).Nodup
    decide
  · simp [req,ordered,item,change]
  · intro c h
    simp [req] at h
    rcases h with rfl | rfl <;> exact eligible ..
  · change 100 < 101
    decide
  · change RecoveryBudget.repo 0 = true
    decide
  · change JournalFrame.CanAdd 100 60
    unfold JournalFrame.CanAdd
    decide

def commit : Commit := ⟨5,0,100,(1,4),1,[⟨2,2,0,2,false⟩,⟨1,1,2,1,true⟩],[(1,12),(1,13)],fun _ => False,none⟩
def cells : Cells :=
  ⟨fun _ => 10,fun i => 20+i,fun _ d => 100+d,fun _ c => 30+c,fun n => 40+n,fun r n => 80+r+n⟩
def issue : Item := ⟨.issue 8,.repo 1,0,fun _ => False,fun k => k = 1⟩
def land : Item := ⟨.commitLanding commit,.repo 1,0,fun k => k = 2 ∨ 40 ≤ k,fun k => k = 10 ∨ k = 25 ∨ k = 31 ∨ k = 32⟩
def abort : Item := ⟨.abortLanding 6,.repo 1,0,fun _ => False,fun k => k = 26⟩
def frame : Batch := ⟨.repo 1,0,0,100,[issue,land,abort]⟩

theorem valid : JournalFrame.Valid view frame
    (fun e => e = issue.payload ∨ e = land.payload ∨ e = abort.payload) := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · change 100 ≤ 120
    decide
  · change 1 ≤ 3
    decide
  · change 3 ≤ 32
    decide
  · simp [frame,issue,land,abort]
  · simp [frame,JournalFrame.Independent,issue,land,abort]
    grind
  · change 0 < JournalFrame.maxSQL - 1 ∧ 0 < JournalFrame.maxSQL ∧ 120 < JournalFrame.maxSQL
    decide

theorem declared : ∀ y ∈ frame.entries, Declared cells y := by
  intro y h
  simp [frame] at h
  rcases h with rfl | rfl | rfl <;> simp [Declared,issue,land,abort,cells,commit]

theorem reads : Reads cells req land := by
  constructor <;> intro i h <;> apply Or.inr
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · change 40 ≤ 80 + req.repo + i.signer
    omega

theorem projected :
    let logs := JournalFrame.appendAt (fun _ => []) frame
    let after := ShardedReplay.fold (fun _ => row) logs (.repo 1)
    (logs (.repo 1)).length = 1 ∧ after.tips (1,4) = some 1 ∧
    commit ∈ after.commits ∧ after.packs (1,13) ∧ 6 ∈ after.aborted ∧
    Landed after 1 5 ⟨2,2,0,2,false⟩ ∧ Landed after 1 5 ⟨1,1,2,1,true⟩ := by
  have binds : Window.Record req commit := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    simp [req,commit]
  have fresh : ¬ LandingCommit.Decided row commit.id := by simp [LandingCommit.Decided,row]
  have result := winning (xs := [issue]) (ys := [abort]) (x := land)
    (fun _ => row) (fun _ => []) rfl rfl valid rfl admitted binds fresh declared reads rfl rfl
  obtain ⟨len,_,tip,_,effect,_,_,_⟩ := result
  have rows := (projectedWindow admitted binds effect).1
  exact ⟨len,tip,effect.committed,effect.pinned _ (.tail _ (.head _)),.head _,
    (rows _).mpr (.head _),(rows _).mpr (.tail _ (.head _))⟩

-- Delay without a collision retains the L1 verdict. A fresh
-- evaluation at 101 would reject for age, grant and a changed tip.
theorem delayedFreshness :
    Admitted row view req ∧ 101 ≤ view.ceiling ∧
    ¬ Evidence.Required {req.context with now := 101} rules.landing req.receipts := by
  refine ⟨admitted,by change 101 ≤ 120; decide,?_⟩
  intro covers
  obtain ⟨r,mem,b,matchR⟩ := covers small (.head _)
  have same : r = nResult := List.mem_singleton.mp mem
  subst r
  have limit := (Evidence.freshness (max := 2) matchR rfl).2
  change 101 - 98 ≤ 2 at limit
  omega

theorem capturedConsumer :
    Admitted row view req ∧ req.observed (3,4) = req.checkedTip commit.decidedAt (3,4) ∧
    req.observed (3,4) ≠ req.checkedTip 101 (3,4) ∧
    ¬ Admitted row view {req with context := {req.context with now := 101}} := by
  refine ⟨admitted,rfl,?_,retryExpired (Nat.le_refl _)⟩
  change ConsumerView.mk 3 4 (some 7) 5 ≠ ConsumerView.mk 3 4 (some 8) 6
  decide

def denySigner : Item :=
  ⟨.revokeSigner 1 12,.repo 1,0,fun _ => False,fun k => k = cells.signer 1 12⟩
def fence : Batch := ⟨.repo 1,0,0,100,[denySigner]⟩

theorem revocationWins (later : List Batch) :
    let logs := JournalFrame.appendAt (fun _ => []) fence
    let db := ShardedReplay.replay row (logs (.repo 1) ++ later)
    JournalFrame.appendAt logs frame = logs ∧ db.revoked 1 12 ∧
    ∀ (v : JournalFrame.View) (n : Nat) (ctx : Evidence.Context),
      ¬Admitted db v {req with checked := n, context := ctx} := by
  obtain ⟨collision,denied⟩ := collisionRevoke (fun _ => row) (fun _ => []) fence
    admitted valid rfl rfl rfl rfl (signer := 12) (.head _) later
  refine ⟨collision,denied,?_⟩
  intro v n ctx ok
  obtain ⟨r,h,_,distinct⟩ := revalidatedSigner ok denied (check := small) (.inr (.head _))
  have same : r = nResult := List.mem_singleton.mp h
  subst r
  exact distinct rfl

#print axioms eligible
#print axioms admitted
#print axioms valid
#print axioms declared
#print axioms reads
#print axioms projected
#print axioms delayedFreshness
#print axioms capturedConsumer
#print axioms revocationWins
end Wvn.WindowExample
