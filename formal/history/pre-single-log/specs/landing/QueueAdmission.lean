import JournalFrame
/- §7.2. A SequenceAllocator starts at zero. Every issued QueueAdmissionId
   is positive. Retired entries never return identifiers to the allocator. -/
namespace Wvn.QueueAdmission
open JournalFrame

structure Key where
  repo : Nat
  branch : Nat
  change : Nat
  admission : Nat
  expectedRev : Nat
  deriving DecidableEq

abbrev Valid (i : Nat) := 1 ≤ i ∧ i < maxSQL

def matchesLive (active : Option Key) (report : Key) (attempts : List Key) :=
  decide (active = some report ∧ Valid report.admission ∧ attempts ≠ [] ∧
    ∀ x ∈ attempts, x = report)

theorem exact : matchesLive live report xs = true ↔
    live = some report ∧ Valid report.admission ∧ xs ≠ [] ∧ ∀ x ∈ xs, x = report := by
  simp [matchesLive]

theorem stale {report current : Key} (old : report.admission ≠ current.admission) :
    matchesLive (some current) report xs = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have eq := Option.some.inj (exact.mp ok).1
  exact old (congrArg Key.admission eq.symm)

theorem mixed (one : x ∈ xs) (other : x ≠ report) : matchesLive live report xs = false :=
  Bool.eq_false_iff.mpr fun ok => other ((exact.mp ok).2.2.2 _ one)

def allocate (high : BoundedSqlInt) := high.add 1

inductive History : BoundedSqlInt → List Nat → Prop where
  | start : History ⟨0,by decide⟩ []
  | issue (old : History h past) (ok : allocate h = some next) :
      History next (next.value :: past)
  | retire (old : History h past) : History h past
  | recover {next : BoundedSqlInt} (old : History h past) (durable : h.value ≤ next.value) : History next past

theorem monotone (h : History high issued) :
    (∀ i ∈ issued, i ≤ high.value) ∧ issued.Pairwise (· > ·) := by
  induction h with
  | start => simp
  | issue _ ok ih =>
    have step := (storedSum _ _ ok).1
    constructor
    · intro i hit
      rcases List.mem_cons.mp hit with current | past
      · exact Nat.le_of_eq current
      · have := ih.1 i past
        omega
    · rw [List.pairwise_cons]
      exact ⟨fun i hit => by have := ih.1 i hit; omega,ih.2⟩
  | retire _ ih => exact ih
  | recover _ durable ih => exact ⟨fun i hit => Nat.le_trans (ih.1 i hit) durable,ih.2⟩

theorem positive (ok : allocate high = some next) : Valid next.value := by
  have step := (storedSum _ _ ok).1
  exact ⟨by omega,next.bound⟩

theorem issuedValid (h : History high issued) (hit : i ∈ issued) : Valid i := by
  induction h with
  | start => simp at hit
  | issue _ ok ih =>
    rcases List.mem_cons.mp hit with rfl | past
    · exact positive ok
    · exact ih past
  | retire _ ih => exact ih hit
  | recover _ _ ih => exact ih hit

theorem neverReused (h : History high issued) (ok : allocate high = some next) :
    next.value ∉ issued := by
  intro hit
  have := (monotone h).1 _ hit
  have step := (storedSum _ _ ok).1
  omega

theorem exhaustion {high : BoundedSqlInt} : allocate high = none ↔ high.value = maxSQL-1 := by
  have := high.bound
  unfold allocate BoundedSqlInt.add
  split <;> simp <;> omega

#print axioms exact
#print axioms stale
#print axioms mixed
#print axioms monotone
#print axioms positive
#print axioms issuedValid
#print axioms neverReused
#print axioms exhaustion
end Wvn.QueueAdmission
