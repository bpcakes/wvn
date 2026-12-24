import ReserveSchedule
import ControlHistory
import RecoverySet
/- §3.1 Step 3b and §8. One common history for the published rule
   and a negative control that charges a second time for inheritance. -/
namespace Wvn.InheritedSync
open JournalFrame RecoveryBudget ReserveSchedule Revocation ControlPrefix

-- The .other at zero abstracts GenesisBootstrap, which supplies the
-- initial issuer. Every later triple starts with EnrollTokenIssuer.
-- Unlike Runner signers, issuers need no existing Repository. This
-- proves the ordinal schedule, not signatures or key derivation.
def op (i : Nat) : Op := ⟨i+1,.issuer (i+1),3*i+1⟩

theorem positive (i : Nat) (room : i < 262176) :
    0 < (op i).id ∧ (op i).id < maxSQL := by
  simp [op,maxSQL]
  omega
def triple (i : Nat) : ControlLog :=
  [(3*i,.other i),(3*i+1,.beginRevoke (op i)),(3*i+2,.finalizeRevoke (op i))]
def earlier (count : Nat) : ControlLog := (List.range count).flatMap triple
def enrolled (count : Nat) := earlier count ++ [(3*count,Control.other count)]
def half (count : Nat) := enrolled count ++ [(3*count+1,Control.beginRevoke (op count))]
def roster (count : Nat) := earlier count ++ [(3*count,Control.create 1)]

theorem prior (log : ControlLog) (eq : log = earlier count) :
    (n,c) ∈ log ↔ ∃ i < count, (n = 3*i ∧ c = .other i) ∨
      (n = 3*i+1 ∧ c = .beginRevoke (op i)) ∨
      (n = 3*i+2 ∧ c = .finalizeRevoke (op i)) := by
  simp [eq,earlier,List.mem_flatMap,triple]

theorem inherited (lt : i < count) :
    (3*i+1,Control.beginRevoke (op i)) ∈ roster count ∧
    (3*i+2,Control.finalizeRevoke (op i)) ∈ roster count ∧
    3*i+2 < 3*count ∧ (3*count,Control.create 1) ∈ roster count := by
  simp only [roster,List.mem_append]
  exact ⟨.inl ((prior _ rfl).mpr ⟨i,lt,.inr (.inl ⟨rfl,rfl⟩)⟩),
    .inl ((prior _ rfl).mpr ⟨i,lt,.inr (.inr ⟨rfl,rfl⟩)⟩),by omega,.inr (by simp)⟩

theorem noActive : ¬Active (earlier count) r := by
  rintro ⟨i,hit⟩
  obtain ⟨j,_,(_ | _ | _)⟩ := (prior _ rfl).mp hit <;> simp_all

theorem legalFinal (i : Nat) :
    Ready (half i) (fun _ => []) (op i) (3*i+2) := by
  refine ⟨by simp [half,op],by simp [op],?_,?_⟩
  · intro j hit
    simp [half,enrolled] at hit
    obtain ⟨k,lt,other | beg | fin⟩ := (prior _ rfl).mp hit
    · cases other.2
    · cases beg.2
    · have := congrArg Op.id (Control.finalizeRevoke.inj fin.2)
      simp only [op] at this
      omega
  · rintro r ⟨j,hit⟩
    simp [half,enrolled] at hit
    exact (noActive ⟨j,hit⟩).elim

theorem noneOpen (count : Nat) :
    unfinalized (earlier count) (3*count) = [] ∧
    unfinalized (roster count) (3*count+1) = [] := by
  constructor <;> apply List.eq_nil_iff_forall_not_mem.mpr <;> intro x member <;>
    obtain ⟨i,hit,_,missing⟩ := (ControlPrefix.openIff _ _ _).mp member
  · obtain ⟨k,lt,other | beg | fin⟩ := (prior _ rfl).mp hit
    · cases other.2
    · have eq := Control.beginRevoke.inj beg.2
      subst x
      have := missing (3*k+2) ((prior _ rfl).mpr ⟨k,lt,.inr (.inr ⟨rfl,rfl⟩)⟩) (by omega)
      omega
    · cases fin.2
  · simp [roster] at hit
    obtain ⟨k,lt,other | beg | fin⟩ := (prior _ rfl).mp hit
    · cases other.2
    · have eq := Control.beginRevoke.inj beg.2
      subst x
      have := missing (3*k+2) (inherited lt).2.1 (by omega)
      omega
    · cases fin.2

theorem priorEntries : ControlHistory.Prior (earlier count) (3*count) := by
  intro i c hit
  obtain ⟨j,lt,a | b | d⟩ := (prior _ rfl).mp hit <;> omega

theorem beforeBegin : ControlHistory.Prior (enrolled count) (3*count+1) := by
  intro i c hit
  simp [enrolled] at hit
  rcases hit with old | new
  · exact Nat.lt_succ_of_lt (priorEntries _ _ old)
  · omega

theorem clean : unfinalized (enrolled count) (3*count+1) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x mem
  rw [enrolled,OpenOperations.update priorEntries (by simp),(noneOpen count).1] at mem
  simp at mem

theorem oneOpen (count : Nat) : unfinalized (half count) (3*count+2) = [op count] := by
  have trunc : before (half count) (3*count+2) = half count := by
    refine ControlHistory.allPrior ?_
    intro i c hit
    simp [half] at hit
    rcases hit with old | last
    · exact Nat.lt_succ_of_lt (beforeBegin i c old)
    · omega
  unfold unfinalized
  rw [trunc]
  change ((enrolled count ++ _).filterMap _) = _
  rw [List.filterMap_append]
  rw [← List.nil_append [op count]]
  congr 1
  · apply List.filterMap_eq_nil_iff.mpr
    rintro ⟨i,c⟩ member
    simp [enrolled] at member
    rcases member with old | last
    · obtain ⟨j,lt,e | a | b⟩ := (prior _ rfl).mp old
      · obtain ⟨rfl,rfl⟩ := e
        rfl
      · obtain ⟨rfl,rfl⟩ := a
        have later : (half count).any
            (fun f => decide (3*j+1 < f.1 ∧ f.2 = .finalizeRevoke (op j))) = true := by
          exact List.any_eq_true.mpr ⟨(3*j+2,.finalizeRevoke (op j)),
            List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
              ((prior _ rfl).mpr ⟨j,lt,.inr (.inr ⟨rfl,rfl⟩)⟩)))),by simp⟩
        exact if_pos later
      · obtain ⟨rfl,rfl⟩ := b
        rfl
    · obtain ⟨rfl,rfl⟩ := last
      rfl
  · have never : ¬(half count).any
        (fun f => decide (3*count+1 < f.1 ∧ f.2 = .finalizeRevoke (op count))) = true := by
      intro found
      obtain ⟨⟨j,c⟩,member,hit⟩ := List.any_eq_true.mp found
      simp only [decide_eq_true_eq] at hit
      exact (legalFinal count).fresh j (hit.2 ▸ member)
    simp only [List.filterMap_cons,List.filterMap_nil,if_neg never]

-- Pairs complete before the next begin. Each control PUT and each
-- Repository PUT satisfies the current evaluator with a fresh cursor.
def pairs : Nat := 262176

def singleton (n : Nat) (c : Control) : Batch :=
  ⟨.control,n,0,0,[⟨c,.control,n,fun _ => False,fun k => k = n⟩]⟩

theorem singleFrame (ok : OnlineControl n) (c : Control) :
    FrameShape (snapshot n) (singleton n c) (fun _ => True) := by
  refine ⟨⟨trivial,rfl,rfl,Nat.le_refl _,by simp [singleton],by simp [singleton],?_,?_,?_⟩,
    rfl,?_,?_⟩
  · simp [singleton]
  · simp [singleton]
  · unfold OnlineControl normalMaxControlOrdinal at ok
    simp [InRange,singleton,snapshot,CanAppend,maxSQL] at *
    omega
  · simp [singleton]
  · cases c <;> simp [facts,singleton]

def Realized (log : ControlLog) (n : Nat) :=
  ∃ fs, ControlHistory.Run fs n ∧ events fs = log

theorem add (h : Realized log n)
    (accepted : OpenOperations.check n log [(n,c)] = some k) :
    Realized (log ++ [(n,c)]) (n+1) := by
  obtain ⟨fs,past,rfl⟩ := h
  have online : OnlineControl n := by
    simp [OpenOperations.check,guard,Option.bind_eq_some_iff] at accepted
    obtain ⟨_,_,_,_,ok,_⟩ := accepted
    exact (controlExact.mp ok).1
  exact ⟨fs ++ [singleton n c],.win past (singleFrame online c) rfl accepted,
    by simp [events,singleton,facts]⟩

theorem acceptUnrelated {id : Nat} (early : n ≤ 3*pairs+2)
    (idle : unfinalized log n = []) (other : c = .create id ∨ c = .other id) :
    OpenOperations.check n log [(n,c)] = some 0 := by
  rcases other with rfl | rfl <;>
    simp [OpenOperations.check,idle,OpenOperations.beginnings,OpenOperations.endings,
      OpenOperations.opening,OpenOperations.closing,OpenOperations.consume,guard,Option.bind_eq_some_iff,controlExact,
      OnlineControl,normalMaxControlOrdinal,maxSQL,maxOpen,retryMargin,recoveryOrdinalReserve] <;>
    unfold pairs at early <;> omega

theorem freshOp :
    (op i).id ∉ (OpenOperations.beginnings (before (enrolled i) (3*i+1))).map Op.id := by
  rw [ControlHistory.allPrior beforeBegin]
  intro hit
  obtain ⟨x,seen,eq⟩ := List.mem_map.mp hit
  obtain ⟨n,start⟩ := ControlHistory.started.mp seen
  simp [enrolled] at start
  obtain ⟨j,lt,a | b | c⟩ := (prior _ rfl).mp start
  · cases a.2
  · have := Control.beginRevoke.inj b.2
    rw [this] at eq
    simp [op] at eq
    omega
  · cases c.2

theorem opening (lt : i < pairs) :
    OpenOperations.check (3*i+1) (enrolled i) [(3*i+1,.beginRevoke (op i))] = some 1 := by
  have young := freshOp (i := i)
  simp [OpenOperations.check,clean,OpenOperations.beginnings,OpenOperations.endings,
    OpenOperations.opening,OpenOperations.closing,OpenOperations.consume,guard,Option.bind_eq_some_iff,controlExact,
    OnlineControl,normalMaxControlOrdinal,maxSQL,maxOpen,retryMargin,recoveryOrdinalReserve]
  unfold pairs at lt
  simp [OpenOperations.beginnings,OpenOperations.opening] at young
  exact ⟨⟨rfl,young⟩,by omega,by omega⟩

theorem closing (lt : i < pairs) :
    OpenOperations.check (3*i+2) (half i) [(3*i+2,.finalizeRevoke (op i))] = some 0 := by
  simp [OpenOperations.check,oneOpen,OpenOperations.beginnings,OpenOperations.endings,
    OpenOperations.opening,OpenOperations.closing,OpenOperations.consume,guard,Option.bind_eq_some_iff,controlExact,
    OnlineControl,normalMaxControlOrdinal,maxSQL,maxOpen,retryMargin,recoveryOrdinalReserve]
  unfold pairs at lt
  omega

theorem paidPairs (bound : count ≤ pairs) : Realized (earlier count) (3*count) := by
  induction count with
  | zero => exact ⟨[],.start,rfl⟩
  | succ i ih =>
    have lt : i < pairs := bound
    have e : Realized (enrolled i) (3*i+1) :=
      add (ih (Nat.le_of_lt lt)) (acceptUnrelated (by omega) (noneOpen _).1 (.inr rfl))
    have began : Realized (half i) (3*i+2) := add e (opening lt)
    have closed := add began (closing lt)
    simpa [half,enrolled,earlier,List.range_succ,triple,Nat.mul_succ] using closed

theorem created : Realized (roster pairs) (3*pairs+1) :=
  add (paidPairs (Nat.le_refl _)) (acceptUnrelated (by omega) (noneOpen _).1 (.inl rfl))

-- A seal after creation can record the final normal Repository
-- length. Its qualified payload has no revocation projection.
def withSeal := roster pairs ++ [(3*pairs+1,Control.other pairs)]

theorem sealedPrefix : Realized withSeal (3*pairs+2) :=
  add created (acceptUnrelated (by omega) (noneOpen _).2 (.inr rfl))

theorem sealedOpen : unfinalized withSeal (3*pairs+2) = [] := by
  obtain ⟨fs,past,eq⟩ := created
  have early := ControlHistory.scanned past
  rw [eq] at early
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x mem
  rw [withSeal,OpenOperations.update early (by simp),(noneOpen _).2] at mem
  simp at mem

theorem accounts : ∃ fs, ControlHistory.Run fs (3*pairs+2) ∧
    events fs = withSeal ∧ BeginDecision fs (3*pairs+2) ∧
    (FrameDecision.budget (3*pairs+2) (events fs)).1 = 0 := by
  obtain ⟨fs,h,eq⟩ := sealedPrefix
  exact ⟨fs,h,eq,ControlHistory.canBegin h,by rw [eq]; simp [FrameDecision.budget,sealedOpen]⟩

theorem pairAccepted (small : i < pairs) :
    FrameDecision.admit (header (3*i+1) (unfinalized (enrolled i) (3*i+1)).length false)
      [item (3*i+1) .beginRevoke] = true ∧
    FrameDecision.admit (header (3*i+2) (unfinalized (half i) (3*i+2)).length false)
      [item (3*i+2) .finalizeRevoke] = true := by
  rw [clean,oneOpen]
  simp [FrameDecision.admit,FrameDecision.cost,FrameDecision.validate,FrameDecision.created,
    FrameDecision.isolated,FrameDecision.phases,FrameDecision.phase,FrameDecision.starts,
    FrameDecision.finishes,header,item,controlExact,OnlineControl,normalMaxControlOrdinal,
    maxSQL,recoveryOrdinalReserve,maxOpen,retryMargin]
  unfold pairs at small
  omega

theorem createAccepted :
    FrameDecision.admit (header (3*pairs) 0 false) [item (3*pairs) .create] = true ∧
    FrameDecision.admit (header (3*pairs+1) 0 false) [item (3*pairs+1) .control] = true ∧
    FrameDecision.admit (header (3*pairs+2) 0 true) [item (3*pairs+2) .beginRestore] = true := by
  decide

def repoHeader (n : Nat) : FrameDecision.Header := ⟨.repo 1,n,0,0,[1],n,0,0,false,0⟩
def repoItem (n : Nat) : FrameDecision.Item := ⟨.repo,.repo 1,n,true,[],[n]⟩

theorem fill (ok : n < normalMaxRepoOrdinal) :
    FrameDecision.admit (repoHeader n) [repoItem n] = true := by
  simp [FrameDecision.admit,FrameDecision.cost,FrameDecision.validate,FrameDecision.created,
    FrameDecision.isolated,FrameDecision.phases,FrameDecision.phase,repoHeader,repoItem,ordinal,ok]
  unfold normalMaxRepoOrdinal at ok
  omega

-- Even if a frame mentions 32 distinct operations, covering the whole
-- roster requires at least one entry per distinct missing operation.
theorem capacity {batches : List (List Nat)} (width : ∀ b ∈ batches, b.length ≤ 32) :
    batches.flatten.length ≤ 32*batches.length := by
  induction batches with
  | nil => simp
  | cons b rest ih =>
    have here := width b (by simp)
    have later := ih (fun q hit => width q (List.mem_cons_of_mem _ hit))
    simp only [List.flatten_cons,List.length_append,List.length_cons]
    omega

def Covers (batches : List (List Nat)) :=
  (∀ b ∈ batches, b.length ≤ 32) ∧ ∀ i < pairs, i+1 ∈ batches.flatten

theorem minimumFrames (ok : Covers batches) : 8193 ≤ batches.length := by
  have required := OpenOperations.distinctCost (flat := batches.flatten) (List.nodup_range' (s := 1) (n := pairs) 1)
    (fun _ h => by
      obtain ⟨i,lt,rfl⟩ := List.mem_range'.mp h
      simpa [Nat.add_comm] using ok.2 i lt)
  rw [List.length_range'] at required
  have := capacity ok.1
  unfold pairs at required
  omega

theorem refused (ok : Covers batches) :
    ¬repoRoom normalMaxRepoOrdinal batches.length 0 ∧
    fits normalMaxRepoOrdinal 1 batches.length = false := by
  have := minimumFrames ok
  unfold repoRoom normalMaxRepoOrdinal maxSQL maxOpen retryMargin
  constructor
  · omega
  · apply Bool.eq_false_iff.mpr
    intro yes
    have room := fitsExact.mp yes
    unfold maxSQL at room
    omega

theorem backfillExhaustion :
    (∀ i < pairs, (3*i+2,Control.finalizeRevoke (op i)) ∈ roster pairs ∧ 3*i+2 < 3*pairs) ∧
    unfinalized (roster pairs) (3*pairs+1) = [] ∧
    (∀ n < normalMaxRepoOrdinal, FrameDecision.admit (repoHeader n) [repoItem n] = true) ∧
    ¬∃ batches, Covers batches ∧ repoRoom normalMaxRepoOrdinal batches.length 0 := by
  refine ⟨fun _ lt => ⟨(inherited lt).2.1,(inherited lt).2.2.1⟩,
    (noneOpen _).2,fun _ => fill,?_⟩
  rintro ⟨batches,covered,room⟩
  exact (refused covered).1 room

-- A history of unrelated Repository wins with no local SyncControl.
-- The same roster, seal and winning cut constrain the refusal.
inductive Ordinary : Nat → Prop where
  | start : Ordinary 0
  | append (past : Ordinary n)
      (yes : FrameDecision.admit (repoHeader n) [repoItem n] = true) : Ordinary (n+1)

theorem eligible (legal : n ≤ normalMaxRepoOrdinal) : Ordinary n := by
  induction n with
  | zero => exact .start
  | succ i ih => exact .append (ih (Nat.le_of_succ_le legal)) (fill legal)

def Backfill (log : ControlLog) (seen : List Op) (batches : List (List Nat)) :=
  (∀ b ∈ batches, b.length ≤ 32) ∧ ∀ i x, (i,Control.beginRevoke x) ∈ log →
    x ∉ seen → x.id ∈ batches.flatten

theorem backfillRefuses :
    ∃ fs, ControlHistory.Run fs (3*pairs+2) ∧ BeginDecision fs (3*pairs+2) ∧
      (FrameDecision.budget (3*pairs+2) (events fs)).1 = 0 ∧
      (3*pairs,Control.create 1) ∈ events fs ∧ Ordinary normalMaxRepoOrdinal ∧
      ∀ batches, Backfill (events fs) [] batches →
        8193 ≤ batches.length ∧ fits normalMaxRepoOrdinal 1 batches.length = false := by
  obtain ⟨fs,run,eq,ready,count⟩ := accounts
  refine ⟨fs,run,ready,count,?_,eligible (Nat.le_refl _),?_⟩
  · rw [eq]
    exact List.mem_append.mpr (.inl (by simp [roster]))
  · intro batches full
    have needed : Covers batches := by
      refine ⟨full.1,fun i lt => ?_⟩
      have present : (3*i+1,Control.beginRevoke (op i)) ∈ events fs := by
        rw [eq]
        exact List.mem_append.mpr (.inl (inherited lt).1)
      exact full.2 _ _ present (by simp)
    exact ⟨minimumFrames needed,(refused needed).2⟩

-- The identical prefix also meets the authenticated credit rule. Each
-- finalization precedes creation, so no local sync could be owed.
theorem createdAt (hit : (i,Control.create r) ∈ withSeal) :
    i = 3*pairs ∧ r = 1 := by
  simp [withSeal,roster] at hit
  exact hit.resolve_left (fun h => noActive ⟨i,h⟩)

theorem finalAt (hit : (i,Control.finalizeRevoke x) ∈ withSeal) :
    ∃ k < pairs, i = 3*k+2 ∧ x = op k := by
  simp [withSeal,roster] at hit
  obtain ⟨k,small,other | beg | fin⟩ := (prior _ rfl).mp hit
  · cases other.2
  · cases beg.2
  · exact ⟨k,small,fin.1,Control.finalizeRevoke.inj fin.2⟩

theorem authenticated (hit : (i,Control.finalizeRevoke x) ∈ withSeal) :
    Finalized withSeal (fun _ _ => []) x i := by
  obtain ⟨k,small,rfl,rfl⟩ := finalAt hit
  refine ⟨hit,⟨?_,by simp [op],?_,?_⟩,?_⟩
  · exact List.mem_filter.mpr ⟨List.mem_append_left _ (inherited small).1,by simp [op]⟩
  · intro j found
    obtain ⟨won,lt⟩ := List.mem_filter.mp found
    obtain ⟨t,_,rfl,same⟩ := finalAt won
    have eq := congrArg Op.id same
    simp [op] at eq
    simp [eq] at lt
  · rintro r ⟨n,h⟩
    obtain ⟨mem,lt⟩ := List.mem_filter.mp h
    obtain ⟨rfl,_⟩ := createdAt mem
    simp at lt
    omega
  · intro r found
    have := (createdAt found).1
    omega

theorem creditedCut :
    ∃ c : CreditedRestore.Cut, CreditedRestore.Valid c ∧ c.log = withSeal ∧
      c.localOps = [] ∧ CreditedRestore.missing c = [] ∧
      Ordinary normalMaxRepoOrdinal ∧
      (∀ i < pairs, CreditedRestore.inherited c (op i)) ∧
      (∀ lost ≤ retryMargin, RecoverySet.offer (normalMaxRepoOrdinal+lost)
        (unfinalized c.log c.tip) c.localOps [] = true) := by
  obtain ⟨fs,run,eq,_,_⟩ := accounts
  let c : CreditedRestore.Cut := ⟨fs,3*pairs+2,1,3*pairs,[],fun _ _ => []⟩
  have source : c.log = withSeal := eq
  have empty : unfinalized c.log c.tip = [] := by rw [source]; exact sealedOpen
  have ok : CreditedRestore.Valid c := by
    refine ⟨run,?_,?_,?_⟩
    · rw [source]
      exact List.mem_append_left _ (by simp [c,roster])
    · intro i o h
      rw [source] at *
      exact authenticated h
    · simp [c]
  refine ⟨c,ok,source,rfl,?_,eligible (Nat.le_refl _),?_,?_⟩
  · simp [CreditedRestore.missing,empty]
  · intro i lt
    refine ⟨3*i+2,?_,(inherited lt).2.2.1⟩
    rw [source]
    exact List.mem_append_left _ (inherited lt).2.1
  · intro lost bound
    rw [empty,RecoverySet.barrier,RecoverySet.exact]
    simp [RecoverySet.due]
    unfold normalMaxRepoOrdinal maxOpen retryMargin maxSQL
    unfold retryMargin at bound
    omega

-- Under the credited rule an inherited denial is complete and
-- every missing operation was still open at the barrier cut.
theorem missingIsOpen {log : ControlLog} (begun : (i,Control.beginRevoke x) ∈ log)
    (early : i < cut)
    (finalized : ∀ j, (j,Control.finalizeRevoke x) ∈ log → i < j → j < cut →
      (j < create ∧ inheritedDeny) ∨ (create < j ∧ localSync))
    (missing : ¬inheritedDeny ∧ ¬localSync) :
    x ∈ unfinalized log cut := by
  apply (ControlPrefix.openIff _ _ _).mpr
  refine ⟨i,begun,early,fun j won prior => Nat.le_of_not_gt (fun lt => ?_)⟩
  rcases finalized j won prior lt with yes | yes
  · exact missing.1 yes.2
  · exact missing.2 yes.2

-- If each missing operation is charged at most one sync frame,
-- crediting both earlier local sync and inherited denial gives the
-- exact premise needed by the per-Repository interruption theorem.
theorem creditedRoom {missing : List Op} {log : ControlLog}
    {inheritedAt syncedAt : Op → Prop} (roster : ∀ x ∈ missing, ∃ i, (i,Control.beginRevoke x) ∈ log ∧ i < cut ∧
      ¬inheritedAt x ∧ ¬syncedAt x)
    (finalized : ∀ i j x, (i,Control.beginRevoke x) ∈ log →
      (j,Control.finalizeRevoke x) ∈ log → i < j → j < cut →
      (j < create ∧ inheritedAt x) ∨ (create < j ∧ syncedAt x))
    (distinct : missing.Nodup) (bound : (unfinalized log cut).length ≤ maxOpen)
    (space : n ≤ normalMaxRepoOrdinal) (batching : frames ≤ missing.length)
    (paid : completed ≤ frames) (retries : lost ≤ retryMargin) :
    CanAppend (n + completed + lost) ∧
    repoRoom (n+completed+lost) (frames-completed) (retryMargin-lost) := by
  have subset : ∀ x ∈ missing, x ∈ unfinalized log cut := by
    intro x hit
    obtain ⟨i,beg,early,missingBoth⟩ := roster x hit
    exact missingIsOpen beg early (fun j => finalized i j x beg) missingBoth
  have needed := OpenOperations.distinctCost distinct subset
  apply repoProgress _ paid retries
  unfold normalMaxRepoOrdinal maxOpen retryMargin maxSQL at space
  unfold repoRoom maxSQL retryMargin
  unfold maxOpen at bound
  omega

#print axioms positive
#print axioms prior
#print axioms inherited
#print axioms noActive
#print axioms legalFinal
#print axioms noneOpen
#print axioms priorEntries
#print axioms beforeBegin
#print axioms clean
#print axioms oneOpen
#print axioms singleFrame
#print axioms add
#print axioms acceptUnrelated
#print axioms freshOp
#print axioms opening
#print axioms closing
#print axioms paidPairs
#print axioms created
#print axioms sealedPrefix
#print axioms sealedOpen
#print axioms accounts
#print axioms pairAccepted
#print axioms createAccepted
#print axioms fill
#print axioms capacity
#print axioms minimumFrames
#print axioms refused
#print axioms backfillExhaustion
#print axioms eligible
#print axioms backfillRefuses
#print axioms createdAt
#print axioms finalAt
#print axioms authenticated
#print axioms creditedCut
#print axioms missingIsOpen
#print axioms creditedRoom
end Wvn.InheritedSync
