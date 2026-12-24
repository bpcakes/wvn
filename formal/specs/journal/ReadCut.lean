import ReadLease

/- A02. PS-CORE-03. The two read contracts. Recheck the next
   ordinal during the read, or exclude overlap of a stale certificate
   with the revocation acknowledgement. Time is elapsed milliseconds
   under an explicit measurement assumption, independent of log time. -/
namespace Wvn.ReadCut
open ReadLease
variable {Frame : Type}

structure Schedule (Frame : Type) where
  log : Nat → List Frame
  grows : ∀ a b, a ≤ b → log a <+: log b

-- The cached projection must be authenticated as a valid prefix.
-- A linearizable missing-object observation means the prefix did
-- not extend beyond the next expected ordinal at that instant.
structure Probe (h : Schedule Frame) (cached : List Frame) (s : Local)
    (start sample finish : Nat) : Prop where
  inside : start ≤ s.request ∧ s.request ≤ sample ∧ sample ≤ finish
  length : cached.length = s.cursor
  valid : cached <+: h.log sample
  absent : (h.log sample).length ≤ s.cursor

variable {h : Schedule Frame} {cached : List Frame}
    {s : Local} {start sample finish : Nat}

theorem exactTip (p : Probe h cached s start sample finish) :
    cached = h.log sample := by
  apply p.valid.eq_of_length_le
  rw [p.length]
  exact p.absent

theorem includesEarlier (p : Probe h cached s start sample finish)
    (earlier : ack ≤ start) : h.log ack <+: cached := by
  rw [exactTip p]
  have timing := p.inside
  exact h.grows _ _ (by omega)

theorem confirmed (p : Probe h cached s start sample finish)
    (epoch : List Frame → Nat) (grant : List Frame → Bool)
    (owner : epoch cached = s.held)
    (yes : eligible s finish floorLen = true) (permit : grant cached = true) :
    ∃ whenChecked, start ≤ whenChecked ∧ whenChecked ≤ finish ∧
      floorLen ≤ (h.log whenChecked).length ∧
      epoch (h.log whenChecked) = s.held ∧ grant (h.log whenChecked) = true := by
  have limits := p.inside
  refine ⟨sample,by omega,limits.2.2,?_⟩
  rw [← exactTip p,p.length]
  exact ⟨(admission.mp yes).2.2.2.2,owner,permit⟩

-- The assumption lasts through this read, so later re-grants are allowed.
theorem afterRevoke (p : Probe h cached s start sample finish)
    (grant : List Frame → Bool)
    (earlier : ack ≤ start)
    (denied : ∀ prefixLog, h.log ack <+: prefixLog → prefixLog <+: h.log finish →
      grant prefixLog = false) : grant cached = false := by
  apply denied cached (includesEarlier p earlier)
  rw [exactTip p]
  exact h.grows _ _ p.inside.2.2

-- An old epoch may lose eligibility by the passage of elapsed time.
-- tickLoss bounds how many milliseconds the old clock can undercount.
def excludes (cut tickLoss ack : Nat) := decide (cut + 10000 + tickLoss < ack)

theorem oldCannotAnswer
    (startBefore : initiated ≤ cut) (afterAck : ack ≤ response)
    (measured : s.request ≤ localNow)
    (bound : response - initiated ≤ localNow - s.request + tickLoss)
    (waited : excludes cut tickLoss ack = true) :
    eligible s localNow floorLen = false := by
  apply mandatoryRefresh
  simp only [excludes,decide_eq_true_eq] at waited
  omega

theorem equalTick :
    excludes 0 0 10000 = false ∧ eligible old 10000 0 = false ∧
    excludes 0 0 10001 = true := by decide

-- The first unobserved zero-based ordinal equals the cached length.
def needsInline (seen len : Nat) := decide (seen ≥ len)
def inclusiveFloor (seen len : Nat) := decide (len ≤ seen)

theorem equalLength (s : Local) :
    needsInline s.cursor s.cursor = true ∧ inclusiveFloor s.cursor s.cursor = true ∧
    eligible s now (s.cursor + 1) = false :=
  ⟨by simp [needsInline],by simp [inclusiveFloor],minSeenFences (Nat.le_refl _)⟩

theorem correctedFloor (seen len : Nat) :
    inclusiveFloor seen len = false ↔ seen + 1 ≤ len := by
  simp [inclusiveFloor]; omega

theorem inclusiveDrain :
    excludes 0 500 10500 = false ∧ eligible old 10000 0 = false ∧
    10500 - 0 ≤ 10000 - old.request + 500 ∧ excludes 0 500 10501 = true := by decide

theorem strictBeforeClaim (startBefore : initiated < cut) (afterAck : cut+10500 ≤ response)
    (bound : response - initiated ≤ now - s.request + 500) :
    eligible s now floorLen = false := by
  apply mandatoryRefresh
  omega

theorem afterDrain (prior : initiated ≤ claim)
    (waited : claim + 10500 < ack) (afterAck : ack ≤ response)
    (bounded : response - initiated ≤ now - s.request + 500) :
    eligible s now floorLen = false := by
  apply mandatoryRefresh
  omega

theorem refreshIncludesFloor (p : Probe h cached s start sample finish)
    (ok : eligible s finish (seen+1) = true) :
    seen < cached.length ∧ (h.log sample)[seen]? = cached[seen]? := by
  rw [← exactTip p]
  exact ⟨by rw [p.length]; exact (admission.mp ok).2.2.2.2,rfl⟩

theorem fastAck (early : ack < cut + 2000) :
    excludes cut tickLoss ack = false := by
  simp only [excludes,decide_eq_false_iff_not]
  omega

-- With no client floor or new observation, the reader has identical
-- inputs in two histories. One has an unseen, already committed denial.
-- This statement concerns the stale reader, not the new writer.
def idle : Schedule Bool :=
  ⟨fun _ => [true],fun _ _ _ => ⟨[],by simp⟩⟩

def revoked : Schedule Bool where
  log t := if t < 2 then [true] else [true,false]
  grows a b le := by
    split <;> split
    · exact ⟨[],rfl⟩
    · exact ⟨[false],rfl⟩
    · omega
    · exact ⟨[],rfl⟩

def allowed (history : List Bool) := history.getLast?.getD false

theorem sameObservation :
    idle.log 0 = revoked.log 0 ∧ eligible old 3 0 = true ∧
    allowed (idle.log 3) = true ∧ allowed (revoked.log 3) = false := by decide

theorem noCachedDecision
    (decideRead : List Bool → Bool)
    (serves : decideRead (idle.log 0) = allowed (idle.log 3)) :
    decideRead (revoked.log 0) ≠ allowed (revoked.log 3) := by
  rw [← sameObservation.1,serves]
  decide

#print axioms exactTip
#print axioms includesEarlier
#print axioms confirmed
#print axioms afterRevoke
#print axioms oldCannotAnswer
#print axioms equalTick
#print axioms equalLength
#print axioms correctedFloor
#print axioms inclusiveDrain
#print axioms strictBeforeClaim
#print axioms afterDrain
#print axioms refreshIncludesFloor
#print axioms fastAck
#print axioms sameObservation
#print axioms noCachedDecision

end Wvn.ReadCut
