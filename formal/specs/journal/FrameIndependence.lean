/- PS-MUT-00. A transaction can choose data and reject based only on
   declared reads. Its writes are an overlay. This is a specification of
   locality, to be established separately for each concrete footprint. -/
namespace Wvn.FrameIndependence

inductive Key where
  | epochFenceAll
  | globalId (id : String)
  | globalKey (key : List UInt8)
  | keyOwner (classId : Nat) (id : String)
  | globalAdminSet
  | principal (id : String)
  | tokenChain (id : List UInt8)
  | role (repo : Option String) (id : String) (role : Nat)
  | runner (id : String)
  | runnerRepo (repo runner : String)
  | idem (repo : Option String) (actor token : String)
  | repoRoster (r : String)
  | repoBranchTip (r branch : String)
  | allBranchTips (r : String)
  | repoChange (r change : String)
  | repoApproval (r change : String)
  | repoQueue (r branch : String)
  | repoQueueSeq (r : String)
  | repoTaint (r : String) (scope : Option (List UInt8))
  | repoSeq (r name : String)
  | repoExternalOp (r : String) (id : List UInt8)
  | tierThree (r : String)
  | repoJob (r : String) (kind : Nat) (key : String) (attempt : Nat)
  | repoSettlement (r : String) (id : List UInt8)
  | repoReceipt (r : String) (id : List UInt8)
  | allReceipts (r : String)
  | repoScopeQual (r id : String) (spec : List UInt8) (platform : String) (assurance : Nat)
  | repoRelease (r id : String)
  | repoTrackVerified (r track : String)
  | repoIrreversible (r : String) (target : Option String) (domain : Nat) (state : String)
  | repoPack (r k : String)
  | repoModule (r : Option String) (ns k : String)
  | checkpoint (covered : Nat)
  deriving DecidableEq, Repr

structure Access where
  reads : List Key
  writes : List Key

def scanOverlap : Key → Key → Bool
  | .tierThree r, .repoExternalOp s _ | .repoExternalOp s _, .tierThree r
  | .tierThree r, .repoIrreversible s _ _ _ | .repoIrreversible s _ _ _, .tierThree r => r == s
  | .allBranchTips r, .repoBranchTip s _ | .repoBranchTip s _, .allBranchTips r => r == s
  | .allReceipts r, .repoReceipt s _ | .repoReceipt s _, .allReceipts r => r == s
  | _, _ => false

def overlaps (x y : Key) : Bool :=
  decide (x = .epochFenceAll ∨ y = .epochFenceAll ∨ x = y ∨ scanOverlap x y = true)

def avoids (a b : Access) : Bool :=
  a.writes.all fun x => (b.reads ++ b.writes).all fun y => !overlaps x y

def independent (a b : Access) : Bool := avoids a b && avoids b a

theorem avoidsIff : avoids a b = true ↔
    ∀ x ∈ a.writes, ∀ y ∈ b.reads ++ b.writes,
      x ≠ .epochFenceAll ∧ y ≠ .epochFenceAll ∧ x ≠ y ∧ ¬scanOverlap x y = true := by
  simp only [avoids,List.all_eq_true,overlaps,Bool.not_eq_true',decide_eq_false_iff_not,
    not_or]

theorem exclude (h : avoids a b = true) (inA : k ∈ a.writes)
    (inB : k ∈ b.reads ∨ k ∈ b.writes) : False :=
  ((avoidsIff.mp h) k inA k (List.mem_append.mpr inB)).2.2.1 rfl

theorem wildcard (h : avoids a b = true) (write : Key.repoReceipt r d ∈ a.writes)
    (read : Key.allReceipts r ∈ b.reads) : False :=
  ((avoidsIff.mp h) _ write _ (List.mem_append_left _ read)).2.2.2 (by simp [scanOverlap])

theorem branchScan (h : avoids a b = true) (w : Key.repoBranchTip r br ∈ a.writes)
    (read : Key.allBranchTips r ∈ b.reads) : False :=
  ((avoidsIff.mp h) _ w _ (List.mem_append_left _ read)).2.2.2 (by simp [scanOverlap])

theorem pendingEffect (h : avoids a b = true) (w : Key.repoExternalOp r d ∈ a.writes)
    (read : Key.tierThree r ∈ b.reads) : False :=
  ((avoidsIff.mp h) _ w _ (List.mem_append_left _ read)).2.2.2 (by simp [scanOverlap])

theorem linkedEffect (h : avoids a b = true) (w : Key.repoIrreversible r t n k ∈ a.writes)
    (read : Key.tierThree r ∈ b.reads) : False :=
  ((avoidsIff.mp h) _ w _ (List.mem_append_left _ read)).2.2.2 (by simp [scanOverlap])

theorem separateRepos (h : r ≠ s) : independent
    ⟨[],[.repoExternalOp r d,.repoIrreversible r t n k]⟩ ⟨[.tierThree s],[]⟩ = true := by
  simp [independent,avoids,overlaps,scanOverlap,Ne.symm h]

theorem separatePasses (h : d ≠ e) : independent
    ⟨[],[.repoReceipt r d]⟩ ⟨[],[.repoReceipt r e]⟩ = true := by
  simp [independent,avoids,overlaps,scanOverlap,h,Ne.symm h]

theorem symm (h : independent a b = true) : independent b a = true := by
  simp only [independent,Bool.and_eq_true] at *
  exact h.symm

def admit (xs : List Access) :=
  decide (0 < xs.length ∧ xs.length ≤ 64) &&
    decide (xs.Pairwise fun a b => independent a b = true)

theorem admission : admit xs = true ↔
    (0 < xs.length ∧ xs.length ≤ 64) ∧ xs.Pairwise (fun a b => independent a b = true) := by
  simp only [admit,Bool.and_eq_true,decide_eq_true_eq]

theorem pairConflict (both : admit [a,b] = true)
    (left : k ∈ a.writes) (right : k ∈ b.reads ∨ k ∈ b.writes) : False := by
  have ok := (List.pairwise_cons.mp (admission.mp both).2).1 b (by simp)
  exact exclude (Bool.and_eq_true_iff.mp ok).1 left right

abbrev State (α : Type) := Key → α

structure Tx (α : Type) where
  footprint : Access
  accept : State α → Bool
  value : State α → State α
  localAccept : ∀ s t, (∀ k ∈ footprint.reads, s k = t k) → accept s = accept t
  localWrite : ∀ s t, (∀ k ∈ footprint.reads, s k = t k) →
    ∀ k ∈ footprint.writes, value s k = value t k

def put (a : Tx α) (s : State α) : State α := fun k =>
  if k ∈ a.footprint.writes then a.value s k else s k

theorem unchanged {a b : Tx α} (h : avoids a.footprint b.footprint = true) (s : State α) :
    ∀ k ∈ b.footprint.reads, put (a : Tx α) s k = s k := by
  intro k r
  simp [put,show k ∉ a.footprint.writes from fun w => exclude h w (.inl r)]

theorem distinctCommute (a b : Tx α) (h : independent a.footprint b.footprint = true)
    (s : State α) : put b (put a s) = put a (put b s) := by
  obtain ⟨ab,ba⟩ := Bool.and_eq_true_iff.mp h
  funext k
  by_cases wa : k ∈ a.footprint.writes
  · have wb : k ∉ b.footprint.writes := fun w => exclude ab wa (.inr w)
    have eq := a.localWrite _ _ (unchanged ba s) k wa
    simpa only [put,if_pos wa,if_neg wb] using eq.symm
  · by_cases wb : k ∈ b.footprint.writes
    · have eq := b.localWrite _ _ (unchanged ab s) k wb
      simpa only [put,if_pos wb,if_neg wa] using eq
    · simp [put,wa,wb]

def applyOne (s : Option (State α)) (a : Tx α) : Option (State α) := do
  let start ← s
  guard (a.accept start)
  return put a start

theorem serializable (a b : Tx α) (h : independent a.footprint b.footprint = true)
    (s : State α) :
    applyOne (applyOne (some s) a) b = applyOne (applyOne (some s) b) a := by
  obtain ⟨ab,ba⟩ := Bool.and_eq_true_iff.mp h
  have ea := a.localAccept _ _ (unchanged ba s)
  have eb := b.localAccept _ _ (unchanged ab s)
  cases ha : a.accept s <;> cases hb : b.accept s <;>
    simp [applyOne,guard,failure,ha,hb,ea,eb,distinctCommute a b h s]

theorem guardsStable (s : State α) (a : Tx α) (tail : List (Tx α))
    (ok : ∀ b ∈ tail, independent a.footprint b.footprint = true) :
    (tail.all fun b => b.accept (put a s)) = (tail.all fun b => b.accept s) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  have same (b : Tx α) (mem : b ∈ tail) :=
    b.localAccept _ _ (unchanged (Bool.and_eq_true_iff.mp (ok b mem)).1 s)
  exact ⟨fun y b m => (same b m).symm ▸ y b m, fun y b m => (same b m) ▸ y b m⟩

-- A failure anywhere yields no partial projection. A success is exactly
-- the conjunction of independent checks on the original, shared prestate.
theorem singleSnapshot (xs : List (Tx α)) (s : State α)
    (ok : xs.Pairwise fun a b => independent a.footprint b.footprint = true) :
    (xs.foldl applyOne (some s)).isSome = (xs.all fun a => a.accept s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ok
    cases ha : a.accept s
    · have fail (ys : List (Tx α)) : ys.foldl applyOne none = none := by
        induction ys <;> simp_all only [List.foldl]
        assumption
      rw [List.foldl_cons, show applyOne (some s) a = none by simp [applyOne,guard,ha],fail]
      simp [ha]
    · rw [List.foldl_cons, show applyOne (some s) a = some (put a s) by simp [applyOne,guard,ha],
        ih _ tail, guardsStable s a xs head]
      simp [ha]

theorem sameFramePackRead :
    admit [⟨[],[.repoPack "acme" "ev"]⟩,⟨[.repoPack "acme" "ev"],[]⟩] = false := by decide

theorem sameFrameRevocation :
    admit [⟨[],[.tokenChain [7]]⟩,⟨[.tokenChain [8],.tokenChain [7]],[]⟩] = false := by decide

#print axioms avoidsIff
#print axioms exclude
#print axioms wildcard
#print axioms branchScan
#print axioms pendingEffect
#print axioms linkedEffect
#print axioms separateRepos
#print axioms separatePasses
#print axioms symm
#print axioms admission
#print axioms pairConflict
#print axioms unchanged
#print axioms distinctCommute
#print axioms serializable
#print axioms guardsStable
#print axioms singleSnapshot
#print axioms sameFramePackRead
#print axioms sameFrameRevocation

end Wvn.FrameIndependence
