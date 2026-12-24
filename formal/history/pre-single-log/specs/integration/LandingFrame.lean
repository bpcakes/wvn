import Window
/- §§3.3, 7.2, 8. Compose an ordinary L1 window with the actual winning
   frame and a complete L3 projection. All entries use the checked
   prefix. Footprints below cover Branch tips, Landing IDs and Retract
   increments, plus Sponsor and signer dependencies from the window.
   Completeness of other read sets, authority validation, authenticated routing,
   physical custody and correct dictionary expansion remain premises. -/
namespace Wvn.LandingFrame
open JournalProjection ShardedReplay

abbrev Item := JournalFrame.Entry Entry
abbrev Batch := JournalFrame.Frame Entry
structure Cells where
  tip : Branch → Nat
  decision : Nat → Nat
  counter : Nat → Nat → Nat
  change : Nat → Nat → Nat
  sponsor : Nat → Nat
  signer : Nat → Nat → Nat

-- Offline maintenance cannot be batched with an online window.
def Declared (keys : Cells) (x : Item) :=
  match x.payload with
  | .commitLanding c =>
      x.writes (keys.tip c.branch) ∧ x.writes (keys.decision c.id) ∧
      (∀ a, c.affected a → x.writes (keys.counter c.branch.1 a)) ∧
      ∀ row ∈ c.revisions, x.writes (keys.change c.branch.1 row.change)
  | .abortLanding i => x.writes (keys.decision i)
  | .revokeSponsor id => x.writes (keys.sponsor id)
  | .revokeSigner repo id => x.writes (keys.signer repo id)
  | .replacePacks .. => False
  | _ => True

def Other (c : Commit) : Entry → Prop
  | .commitLanding d =>
      c.branch ≠ d.branch ∧ c.id ≠ d.id ∧
      (∀ a, c.affected a → ¬(c.branch.1 = d.branch.1 ∧ d.affected a)) ∧
      ∀ i ∈ c.revisions, ∀ j ∈ d.revisions, c.branch.1 = d.branch.1 → i.change ≠ j.change
  | .abortLanding i => c.id ≠ i
  | .replacePacks .. => False
  | _ => True

variable {keys : Cells} {x y : Item} {c : Commit} {s : State} {xs ys : List Item}

theorem distinct (independent : JournalFrame.Independent x y ∨ JournalFrame.Independent y x)
    (dx : Declared keys x) (dy : Declared keys y) (payload : x.payload = .commitLanding c) :
    Other c y.payload := by
  have apart : ∀ k, x.writes k → ¬ y.writes k := by
    intro k hit hit'
    rcases independent with l | r
    · exact ((l k).1 hit).1 hit'
    · exact ((r k).1 hit').1 hit
  rw [Declared,payload] at dx
  obtain ⟨tip,id,counters,items⟩ := dx
  unfold Declared at dy
  cases h : y.payload <;> rw [h] at dy <;> try trivial
  · obtain ⟨other,new,changed,rows⟩ := dy
    refine ⟨fun eq => apart _ tip (eq.symm ▸ other),
      fun eq => apart _ id (eq.symm ▸ new),?_,?_⟩
    · rintro a hit ⟨same,also⟩
      exact apart _ (counters a hit) (by rw [same]; exact changed a also)
    · intro i hit j also same equal
      exact apart _ (items i hit) (by rw [same,equal]; exact rows j also)
  · exact fun eq => apart _ id (eq.symm ▸ dy)

structure Stable (c : Commit) (s t : State) : Prop where
  tip : t.tips c.branch = s.tips c.branch
  abort : c.id ∈ t.aborted ↔ c.id ∈ s.aborted
  commits : ∀ d : Commit, d.id = c.id → (d ∈ t.commits ↔ d ∈ s.commits)
  packs : ∀ k, s.packs k → t.packs k
  scopes : ∀ a, c.affected a → t.scopes c.branch.1 a = s.scopes c.branch.1 a

theorem unchanged (s : State) : Stable c s s :=
  ⟨rfl,Iff.rfl,fun _ _ => Iff.rfl,fun _ h => h,fun _ _ => rfl⟩

theorem trans (a : Stable c s t) (b : Stable c t u) : Stable c s u :=
  ⟨b.tip.trans a.tip,b.abort.trans a.abort,
    fun d h => (b.commits d h).trans (a.commits d h),
    fun k h => b.packs _ (a.packs k h),fun k h => (b.scopes k h).trans (a.scopes k h)⟩

theorem sibling (s : State) (ok : Other c e) : Stable c s (step s e) := by
  cases e <;> try exact ⟨rfl,Iff.rfl,fun _ _ => Iff.rfl,fun _ h => h,fun _ _ => rfl⟩
  · obtain ⟨tip,id,counters,_⟩ := ok
    refine ⟨by simp [step,tip],Iff.rfl,?_,fun _ h => .inl h,?_⟩
    · intro d same
      simp only [step,List.mem_cons]
      exact or_iff_right (fun eq => id (same.symm.trans (congrArg Commit.id eq)))
    · intro a h
      simp [step,Taint.revert,counters a h]
  · exact ⟨rfl,by simp [step,show c.id ≠ _ from ok],fun _ _ => Iff.rfl,fun _ h => h,fun _ _ => rfl⟩
  · contradiction
  · simp only [step]
    split <;> exact ⟨rfl,Iff.rfl,fun _ _ => Iff.rfl,fun _ h => h,fun _ _ => rfl⟩
  all_goals exact ⟨rfl,Iff.rfl,fun _ _ => Iff.rfl,fun _ h => .inl h,fun _ _ => rfl⟩

theorem siblings (s : State) (ok : ∀ x ∈ xs, Other c x.payload) :
    Stable c s (project s (xs.map (·.payload))) := by
  induction xs generalizing s with
  | nil => exact unchanged s
  | cons h t ih =>
    exact trans (sibling s (ok h (.head _))) (ih _ (fun y hit => ok y (.tail _ hit)))

theorem split (iso : (xs ++ x :: ys).Pairwise JournalFrame.Independent)
    (written : ∀ y ∈ xs ++ x :: ys, Declared keys y) (payload : x.payload = .commitLanding c) :
    (∀ y ∈ xs, Other c y.payload) ∧ (∀ y ∈ ys, Other c y.payload) := by
  obtain ⟨_,tail,both⟩ := List.pairwise_append.mp iso
  have dx := written x (by simp)
  exact ⟨fun y h => distinct (.inr (both _ h x (.head _))) dx
    (written _ (List.mem_append_left _ h)) payload,
    fun y h => distinct (.inl ((List.pairwise_cons.mp tail).1 y h)) dx
      (written _ (List.mem_append_right _ (.tail _ h))) payload⟩

structure Applied (s t : State) (c : Commit) : Prop where
  tip : t.tips c.branch = some c.final
  committed : c ∈ t.commits
  notAborted : c.id ∉ t.aborted
  only : ∀ d ∈ t.commits, d.id = c.id → d = c
  pinned : ∀ k ∈ c.delta, t.packs k
  increments : ∀ a, c.affected a → t.scopes c.branch.1 a = s.scopes c.branch.1 a + 1

theorem atomic (s : State) (fresh : ¬ LandingCommit.Decided s c.id)
    (iso : (xs ++ x :: ys).Pairwise JournalFrame.Independent)
    (written : ∀ y ∈ xs ++ x :: ys, Declared keys y) (payload : x.payload = .commitLanding c) :
    Applied s (project s ((xs ++ x :: ys).map (·.payload))) c := by
  obtain ⟨left,right⟩ := split iso written payload
  let before := project s (xs.map (·.payload))
  let landed := step before (.commitLanding c)
  have a : Stable c s before := siblings _ left
  have b := siblings landed right
  rw [List.map_append, ← suffix,List.map_cons,payload]
  refine ⟨b.tip.trans (by simp [landed,step]),(b.commits c rfl).mpr (.head _),?_,?_,
    fun k h => b.packs k (.inr h),?_⟩
  · intro aborted
    exact fresh (.inl (a.abort.mp (b.abort.mp aborted)))
  · intro d seen same
    rcases List.mem_cons.mp ((b.commits d same).mp seen) with equal | old
    · exact equal
    · exact False.elim (fresh (.inr ⟨d,(a.commits d same).mp old,same⟩))
  · intro scope hit
    exact (b.scopes scope hit).trans (by simp [landed,step,Taint.revert,hit,a.scopes scope hit])

variable {w : Window.Request} {v : JournalFrame.View} {f : Batch}

-- Conservatively include even redundant Receipts in the read set.
structure Reads (keys : Cells) (w : Window.Request) (x : Item) : Prop where
  reviewer : ∀ i ∈ w.items, x.reads (keys.sponsor i.reviewer.sponsor)
  approved : ∀ i ∈ w.items, x.reads (keys.sponsor (i.author i.approval).sponsor)
  final : ∀ i ∈ w.items, x.reads (keys.sponsor (i.author i.revision).sponsor)
  signer : ∀ r ∈ w.receipts, x.reads (keys.signer w.repo r.signer)

def Fenced (w : Window.Request) (f : Batch) :=
  (∀ i ∈ w.items, Entry.revokeSponsor i.reviewer.sponsor ∉ f.entries.map (·.payload) ∧
    Entry.revokeSponsor (i.author i.approval).sponsor ∉ f.entries.map (·.payload) ∧
    Entry.revokeSponsor (i.author i.revision).sponsor ∉ f.entries.map (·.payload)) ∧
  ∀ r ∈ w.receipts, Entry.revokeSigner w.repo r.signer ∉ f.entries.map (·.payload)

theorem noSiblingWrite (valid : JournalFrame.Valid v f admits)
    (entries : f.entries = xs ++ x :: ys) (read : x.reads k)
    (different : x.payload ≠ value) (mustWrite : ∀ z ∈ f.entries, z.payload = value → z.writes k) :
    value ∉ f.entries.map (·.payload) := by
  intro hit
  obtain ⟨z,member,eq⟩ := List.mem_map.mp hit
  have conflict := JournalFrame.syncConflict (mustWrite z member eq) read
  have iso := valid.isolated
  rw [entries] at member iso
  obtain ⟨_,tail,both⟩ := List.pairwise_append.mp iso
  rcases List.mem_append.mp member with left | right
  · exact conflict.1 (both z left x (.head _))
  · rcases List.mem_cons.mp right with rfl | later
    · exact different eq
    · exact conflict.2 ((List.pairwise_cons.mp tail).1 z later)

theorem protects (valid : JournalFrame.Valid v f admits)
    (written : ∀ y ∈ f.entries, Declared keys y) (reads : Reads keys w x)
    (entries : f.entries = xs ++ x :: ys) (payload : x.payload = .commitLanding c) :
    Fenced w f := by
  have sponsor : ∀ n, x.reads (keys.sponsor n) →
      Entry.revokeSponsor n ∉ f.entries.map (·.payload) := by
    intro n read
    apply noSiblingWrite valid entries read (by rw [payload]; simp)
    intro z h eq
    have d := written z h
    rwa [Declared,eq] at d
  refine ⟨fun i h => ⟨sponsor _ (reads.reviewer i h),sponsor _ (reads.approved i h),
    sponsor _ (reads.final i h)⟩,?_⟩
  intro r h
  apply noSiblingWrite valid entries (reads.signer r h) (by rw [payload]; simp)
  intro z mem eq
  have d := written z mem
  rwa [Declared,eq] at d

-- Reconstruct L3 directly from immutable frames. The pre-frame state
-- includes any projected control facts (e.g. principals and the ceiling).
-- The same theorem therefore applies on catch-up from a backup vector.
theorem winning (start : Image) (logs : Logs)
    (view : s = fold start logs f.shard)
    (ready : v.cursor f.shard = (logs f.shard).length)
    (valid : JournalFrame.Valid v f admits) (repo : f.shard = .repo w.repo)
    (ok : Window.Admitted s v w) (record : Window.Record w c)
    (fresh : ¬ LandingCommit.Decided s c.id)
    (written : ∀ y ∈ f.entries, Declared keys y) (reads : Reads keys w x)
    (entries : f.entries = xs ++ x :: ys) (payload : x.payload = .commitLanding c) :
    let next := JournalFrame.appendAt logs f
    let after := fold start next f.shard
    (next f.shard).length = w.checked + 1 ∧
    f.generation = c.authorityGeneration ∧
    after.tips (w.repo,w.branch) = some w.last ∧
    c.lineage = w.items.map Window.Candidate.revision ∧
    Applied s after c ∧ Fenced w f ∧
    (∀ i ∈ w.items, Approval.Authorized i.facts i.revision) ∧
    (∀ sh, sh ≠ f.shard → fold start next sh = fold start logs sh) := by
  obtain ⟨slot,_,_⟩ := Window.checkedOrdinal ok valid repo x (by simp [entries]) payload
  obtain ⟨len,rows⟩ := projected start logs f (valid.contiguous.trans ready)
  rw [← view] at rows
  have iso := valid.isolated
  rw [entries] at written iso rows
  have effect := atomic s fresh iso written payload
  rw [← rows] at effect
  refine ⟨by rw [len,slot],valid.generation.trans
    ((ok.generation.1.trans ok.generation.2).symm.trans record.gen.symm),?_,
    Window.revisionOrder record,effect,protects valid (by rw [entries]; exact written) reads entries payload,
    fun i h => (Window.reviewed ok h).1,fun _ h => unrelated _ _ _ h⟩
  rw [← record.target, ← record.tip]
  exact effect.tip

-- Ordered rows in the durable decision are the abstract Landed relation.
-- There is no independent list of landed Changes to reconstruct by guess.
def Landed (after : State) (repo id : Nat) (i : LandedRevision) :=
  ∃ d ∈ after.commits, d.branch.1 = repo ∧ d.id = id ∧ i ∈ d.revisions

theorem projectedWindow (ok : Window.Admitted s v w) (record : Window.Record w c)
    (effect : Applied s t c) :
    (∀ row, Landed t w.repo w.landingId row ↔ row ∈ w.items.map Window.landed) ∧
    (∀ i ∈ w.items, (Window.landed i).tree = w.tree i.revision ∧
      ((Window.landed i).isBatchTip = true ↔ i.revision = w.last)) ∧
    (∀ k ∈ w.pinned, k.1 = w.repo ∧ t.packs k) ∧
    (∀ i ∈ w.items, i.revert = true → ∀ scope, w.retract i scope →
      w.items.length = 1 ∧ t.scopes w.repo scope = s.scopes w.repo scope + 1) ∧
    c.policyOverride = none := by
  refine ⟨?_,?_,?_,?_,record.ordinary⟩
  · intro row
    rw [← record.rows]
    constructor
    · rintro ⟨d,h,_,id,mem⟩
      rwa [effect.only d h (id.trans record.id.symm)] at mem
    · exact fun h => ⟨c,effect.committed,by rw [record.target],record.id,h⟩
  · intro i h
    exact ⟨congrFun (ok.each i h).trees i.revision,Window.tipOnly ok.exactChain h ok.unique.2⟩
  · intro k mem
    exact ⟨ok.owned k mem,effect.pinned k (record.pins.symm ▸ mem)⟩
  · intro i mem rev a retract
    have affected := (record.coupled a).mpr ⟨i,mem,rev,retract⟩
    have inc := effect.increments a affected
    rw [record.target] at inc
    exact ⟨Window.coupledSolo ok record affected,inc⟩

theorem lost (logs : Logs) (ok : Window.Admitted s v w)
    (valid : JournalFrame.Valid v f admits) (repo : f.shard = .repo w.repo)
    (overtaken : w.checked < (logs f.shard).length) :
    JournalFrame.appendAt logs f = logs := by
  apply JournalFrame.delayed
  rw [valid.contiguous,repo,← ok.prefixLen]
  rwa [repo] at overtaken

-- If the broadcast wins the same physical ordinal first, a delayed
-- original PUT has no effect. Any later revalidation, even of a new
-- window at another ordinal, needs acceptable evidence from other signers.
theorem collisionRevoke (start : Image) (logs : Logs) (winner : Batch)
    (ok : Window.Admitted s v w) (valid : JournalFrame.Valid v f admits)
    (repo : f.shard = .repo w.repo) (same : winner.shard = f.shard)
    (slot : winner.ordinal = w.checked) (caught : v.cursor f.shard = (logs f.shard).length)
    (hit : Entry.revokeSigner w.repo signer ∈ winner.entries.map (·.payload))
    (later : List Batch) :
    let next := JournalFrame.appendAt logs winner
    let db := replay (start f.shard) (next f.shard ++ later)
    JournalFrame.appendAt next f = next ∧ db.revoked w.repo signer := by
  have pos : f.ordinal = w.checked :=
    valid.contiguous.trans ((congrArg v.cursor repo).trans ok.prefixLen.symm)
  have length : winner.ordinal = (logs winner.shard).length := by
    rw [same,slot,← pos,valid.contiguous,caught]
  refine ⟨JournalFrame.collision logs same.symm (pos.trans slot.symm) length,?_⟩
  have member : Entry.revokeSigner w.repo signer ∈
      decode (JournalFrame.appendAt logs winner f.shard ++ later) := by
    apply List.mem_flatMap.mpr
    exact ⟨winner,by simp [JournalFrame.appendAt,← same,length],hit⟩
  obtain ⟨prior,more,splitAt⟩ := List.append_of_mem member
  dsimp only [replay]
  rw [splitAt,← suffix]
  exact LandingCommit.revokedForever _ _ _ _

theorem revalidatedSigner (ok : Window.Admitted s v w)
    (revoked : s.revoked w.repo signer)
    (need : check ∈ (w.policy w.first).landing ∨ check ∈ (w.policy w.last).landing) :
    ∃ r ∈ w.receipts, Evidence.Accepts w.context check r ∧ r.signer ≠ signer := by
  have passed := (Window.bothPolicies ok)
  obtain ⟨r,mem,accepted⟩ := need.elim (passed.1 _) (passed.2 _)
  refine ⟨r,mem,accepted,?_⟩
  intro same
  apply Evidence.taintBlocks (r := r) _ accepted
  rw [ok.roles.2,ok.both.1,same]
  exact revoked

#print axioms distinct
#print axioms unchanged
#print axioms trans
#print axioms sibling
#print axioms siblings
#print axioms split
#print axioms atomic
#print axioms noSiblingWrite
#print axioms protects
#print axioms winning
#print axioms projectedWindow
#print axioms lost
#print axioms collisionRevoke
#print axioms revalidatedSigner
end Wvn.LandingFrame
