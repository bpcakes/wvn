/- PS-CORE-03, PS-WIRE-JF-01 and PS-MUT-LOG-01. Nat is the specification
   carrier. Each successful subtraction-first check proves that the following
   signed store or increment is representable without a saturating cast. -/
namespace Wvn.LogBounds

def M : Nat := 9223372036854775807

def canAdd (a b : Nat) : Bool := decide (b < M ∧ a ≤ (M - 1) - b)

theorem exactAdd : canAdd a b = true ↔ a+b < M := by
  simp only [canAdd,decide_eq_true_eq]
  omega

def increment (n : Nat) : Option Nat := if canAdd n 1 then some (n+1) else none

theorem incrementIff : increment n = some y ↔ n+1 < M ∧ y = n+1 := by
  simp only [increment,exactAdd]
  split <;> simp_all [eq_comm] <;> omega

theorem exhaustion : increment (M-1) = none := by decide

def clockOK (ms : Nat) := canAdd ms 100000000

theorem clockIff : clockOK ms = true ↔ ms < M - 100000000 := by
  rw [clockOK,exactAdd]
  omega

def maxJump := 86400000

def openForAppend (len prev : Nat) :=
  decide (len < M-2 ∧ prev < M-100010000)

theorem exhaust : openForAppend n t = false ↔ M-2 ≤ n ∨ M-100000000 ≤ t+10000 := by
  simp [openForAppend,M]; omega

def advances (before now : Nat) := decide (before ≤ now ∧ now - before ≤ maxJump)

theorem advanceIff : advances t u = true ↔ t ≤ u ∧ u ≤ t+86400000 := by
  simp [advances,maxJump]; omega

def claimOK (epoch before next now : Nat) : Bool :=
  increment epoch == some next && clockOK now &&
    advances before now && decide (10000 ≤ now-before ∧ now-before ≤ 3600000)

theorem claimIff : claimOK e t n u = true ↔
    n = e+1 ∧ n < M ∧ t+10000 ≤ u ∧ u ≤ t+3600000 ∧ u+100000000 < M := by
  simp only [claimOK, Bool.and_eq_true, beq_iff_eq,incrementIff,clockOK,exactAdd,
    decide_eq_true_eq,advanceIff]
  omega

theorem claimConsumesHeadroom (h : claimOK e t n u = true) :
    t+100010000 < M ∧ e < M-1 := by
  rw [claimIff] at h
  omega

theorem lastClockCanBeStranded :
    clockOK (M-100000001) = true ∧ ∀ e n u, claimOK e (M-100000001) n u ≠ true := by
  refine ⟨by decide,?_⟩
  intro e n u h
  rw [claimIff] at h
  omega

def counterSum (c d : Nat) : Option Nat :=
  if canAdd c d then some (c+d) else none

theorem taintExact : counterSum c d = some t ↔ c+d < M ∧ t = c+d := by
  simp only [counterSum,exactAdd]
  split <;> simp_all [eq_comm] <;> omega

theorem taintRevocation (h : counterSum c d = some t) (b : c < c' ∨ d < d')
    (m : c ≤ c') (n : d ≤ d') : counterSum c' d' ≠ some t := by
  intro bad
  rw [taintExact] at h bad
  omega

theorem individuallyBoundedIsInsufficient :
    M-1 < M ∧ 1 < M ∧ counterSum (M-1) 1 = none := by decide

theorem ordinalLimit : ∀ n : Nat, n < M - 2 ↔ n+1 < M - 1 := by
  intro n
  omega

theorem lastOrdinalCannotBeFollowed (n : Nat) (h : n = M - 3) :
    n < M-2 ∧ n+1 < M-1 ∧ ¬ n+1 < M-2 := by
  subst n
  decide

theorem combinedHeadroom (ok : clockOK ms = true) :
    ms + 10000 < M ∧ ms + 60000 < M ∧ ms + 10000 + 60000 + 86400000 < M := by
  rw [clockIff] at ok
  omega

theorem nextClaim (valid : e+1 < M) :
    (∃ u, claimOK e t (e+1) u = true) ↔ t+100010000 < M := by
  constructor
  · rintro ⟨u,h⟩
    exact (claimConsumesHeadroom h).1
  · intro h
    exact ⟨t+10000,claimIff.mpr (by omega)⟩

theorem stoppedBeforeIO (cap : openForAppend n t = false) :
    M-2 ≤ n ∨ ∀ e k u, claimOK e t k u ≠ true := by
  rcases exhaust.mp cap with len | clock
  · exact .inl len
  · right
    rintro e k u ok
    have := claimIff.mp ok
    omega

theorem jumpBoundary :
    claimOK 1 1 2 3600001 = true ∧ claimOK 1 1 2 3600002 = false ∧
    openForAppend (M-3) (M-100010001) = true ∧
    openForAppend (M-2) 0 = false ∧ openForAppend 0 (M-100010000) = false := by decide

theorem safeCursor (h : n < M-2) :
    canAdd n 1 = true ∧ canAdd (n+1) 1 = true := by
  rw [exactAdd,exactAdd]
  omega

#print axioms exactAdd
#print axioms incrementIff
#print axioms exhaustion
#print axioms clockIff
#print axioms exhaust
#print axioms advanceIff
#print axioms claimIff
#print axioms claimConsumesHeadroom
#print axioms lastClockCanBeStranded
#print axioms taintExact
#print axioms taintRevocation
#print axioms individuallyBoundedIsInsufficient
#print axioms ordinalLimit
#print axioms lastOrdinalCannotBeFollowed
#print axioms combinedHeadroom
#print axioms nextClaim
#print axioms stoppedBeforeIO
#print axioms jumpBoundary
#print axioms safeCursor

end Wvn.LogBounds
