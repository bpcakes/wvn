import Evolog
import Publication
/- §3.3. Per-Change projection. An offline Revision names its observed
   parents. An automatic rebase, if permitted, preserves both lineages.
   The final Reconcile consumes exactly the frontier checked under lock. -/
namespace Wvn.OfflineHeads
open Evolog Graph
variable {R : Type} {s : Log R} {client result old server : R}

noncomputable def incoming (s : Log R) (old client : R) := add s client (fun x => x = old)
noncomputable def reconcileNow (s : Log R) (result : R) := add s result s.head

open Classical in
noncomputable def reconcileChecked (s : Log R) (expected : R → Prop) (result : R) :=
  if expected = s.head ∧ ¬s.known result then some (reconcileNow s result) else none

theorem genesis (r : R) : History (reconcileNow start r) ∧
    ∀ x, (reconcileNow start r).head x ↔ x = r :=
  ⟨.append .empty id (fun _ h => False.elim h),reconcile _ _ _ rfl⟩

theorem offline (history : History s) (base : s.known old) (fresh : ¬s.known client) :
    History (incoming s old client) ∧
    ∀ x, (incoming s old client).head x ↔ (s.head x ∧ x ≠ old) ∨ x = client := by
  refine ⟨.append history fresh ?_,fun _ => Iff.rfl⟩
  rintro _ rfl
  exact base

theorem divergent (history : History s) (base : s.known old) (fresh : ¬s.known client)
    (current : s.head server) (different : server ≠ old) :
    let t := incoming s old client
    t.head server ∧ t.head client ∧ server ≠ client ∧
    ∀ r, ¬ (∀ x, t.head x ↔ x = r) := by
  have serverKnown := ((allHistories history).frontier _).mp current
  have distinct : server ≠ client := fun same => fresh (same ▸ serverKnown.1)
  have both := (offline history base fresh).2
  have keep := (both server).mpr (.inl ⟨current,different⟩)
  have new := (both client).mpr (.inr rfl)
  exact ⟨keep,new,distinct,fun _ single => distinct (((single _).mp keep).trans
    ((single _).mp new).symm)⟩

theorem accepted {expected : R → Prop} (history : History s)
    (same : expected = s.head) (new : ¬s.known result) :
    reconcileChecked s expected result = some (reconcileNow s result) ∧
    History (reconcileNow s result) ∧
    (∀ x, (reconcileNow s result).head x ↔ x = result) ∧
    ∀ x, s.known x → Reach (reconcileNow s result).parent result x := by
  have inv := allHistories history
  refine ⟨if_pos ⟨same,new⟩,.append history new (fun x h => ((inv.frontier _).mp h).1),
    reconcile _ _ _ rfl,?_⟩
  intro x known
  obtain ⟨head,tip,path⟩ := inv.visible x known
  exact Graph.trans (.edge .root (.inr ⟨rfl,tip⟩)) (liftPath path)

theorem cleanRestack (history : History s) (base : s.known old)
    (fresh : ¬s.known client) (unique : ∀ x, s.head x ↔ x = server)
    (restacked : server ≠ old) (unused : ¬(incoming s old client).known result) :
    let t := incoming s old client
    let final := reconcileNow t result
    History final ∧ final.parent result server ∧ final.parent result client ∧
      Reach final.parent result old ∧ ∀ x, final.head x ↔ x = result := by
  have current := (unique server).mpr rfl
  obtain ⟨keep,both,_⟩ := divergent history base fresh current restacked
  have ok := accepted (offline history base fresh).1 rfl unused
  exact ⟨ok.2.1,.inr ⟨rfl,keep⟩,.inr ⟨rfl,both⟩,ok.2.2.2 _ (.inl base),ok.2.2.1⟩

theorem thirdHead {expected : R → Prop} {third : R}
    (present : s.head third) (unseen : ¬ expected third) :
    reconcileChecked s expected result = none := by
  have other : expected ≠ s.head := fun same => unseen (same.symm ▸ present)
  simp [reconcileChecked,other]

-- The strict Write-Actor decision alone cannot implement the exceptional
-- offline path. It returns stale before publishing any unseen Revision.
theorem strictRefuses {db : Publication.DB} {x : Publication.Input}
    (auth : x.authorized) (unused : db.records x.req.key = none)
    (live : db.sessions x.req.session ∧ x.inTime)
    (diff : db.heads x.req.key.repo x.req.change ≠ x.req.expected) :
    Publication.decide db x = (db,.stale) := by simp [Publication.decide,auth,unused,live,diff]

-- Projection of a queued Change on an otherwise authorized external edit.
-- The old Queue entry survives a refusal and is removed on publication.
inductive Status where
  | queued | ready | divergent
  deriving DecidableEq

structure QueueView (R : Type) where
  log : Log R
  entry : Option Nat
  status : Status

open Classical in
noncomputable def edit (q : QueueView R) (reserved : Bool) (x y : R) : QueueView R :=
  if reserved then q else
    let t := incoming q.log x y
    ⟨t,none,if ∃ a b, t.head a ∧ t.head b ∧ a ≠ b then .divergent else .ready⟩

theorem frozen (q : QueueView R) (x y : R) : edit q true x y = q := by
  simp [edit]

theorem evicts {id : Nat} (history : History s) (base : s.known old)
    (fresh : ¬s.known client) (current : s.head server) (different : server ≠ old) :
    let t := edit ⟨s,some id,.queued⟩ false old client
    t.entry = none ∧ t.status = .divergent ∧ History t.log ∧
    t.log.head server ∧ t.log.head client := by
  obtain ⟨keep,new,distinct,_⟩ := divergent history base fresh current different
  have two : ∃ a b, (incoming s old client).head a ∧ (incoming s old client).head b ∧ a ≠ b :=
    ⟨server,client,keep,new,distinct⟩
  refine ⟨rfl,?_,(offline history base fresh).1,keep,new⟩
  simp only [edit,Bool.false_eq_true,if_false,if_pos two]

theorem linearEdit {id : Nat} (history : History s) (base : s.known old)
    (fresh : ¬s.known client) (sole : ∀ a, s.head a ↔ a = old) :
    let t := edit ⟨s,some id,.queued⟩ false old client
    t.entry = none ∧ t.status = .ready ∧ History t.log ∧ ∀ a, t.log.head a ↔ a = client := by
  have one : ∀ a, (incoming s old client).head a ↔ a = client := by
    intro a
    rw [(offline history base fresh).2,sole]
    simp
  have fewer : ¬ ∃ a b, (incoming s old client).head a ∧ (incoming s old client).head b ∧ a ≠ b := by
    rintro ⟨a,b,x,y,ne⟩
    exact ne (((one a).mp x).trans ((one b).mp y).symm)
  refine ⟨rfl,?_,(offline history base fresh).1,one⟩
  simp only [edit,Bool.false_eq_true,if_false,if_neg fewer]

#print axioms genesis
#print axioms offline
#print axioms divergent
#print axioms accepted
#print axioms cleanRestack
#print axioms thirdHead
#print axioms strictRefuses
#print axioms frozen
#print axioms evicts
#print axioms linearEdit
end Wvn.OfflineHeads
