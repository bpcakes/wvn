import LogBounds

/- PS-CORE-05, PS-PROJ-02. Log is the only durable order. The frame
   interpreter is deterministic and may reject. The checkpoint must certify
   a projection of this prefix in addition to passing byte-integrity checks. -/
namespace Wvn.LogReplay

variable {State Frame : Type}

def replay (step : State → Frame → Option State) (start : State) (fs : List Frame) :=
  fs.foldl (fun s f => s.bind fun t => step t f) (some start)

theorem failedSuffix (step : State → Frame → Option State) (fs : List Frame) :
    fs.foldl (fun s f => s.bind fun t => step t f) none = none := by
  induction fs <;> simp_all

theorem append (step : State → Frame → Option State) (s : State) (xs ys : List Frame) :
    replay step s (xs ++ ys) = (replay step s xs).bind fun mid => replay step mid ys := by
  unfold replay
  rw [List.foldl_append]
  generalize xs.foldl _ _ = mid
  cases mid
  · exact failedSuffix step ys
  · rfl

theorem committedPrefixes (step : State → Frame → Option State) (s t : State)
    (h : replay step s (before ++ after) = some t) :
    ∃ middle, replay step s before = some middle ∧ replay step middle after = some t := by
  rw [append,Option.bind_eq_some_iff] at h
  exact h

theorem isolatedFailure (step : State → Frame → Option State)
    (bad : replay step start before = none) (after : List Frame) :
    replay step start (before ++ after) = none := by
  rw [append,bad]; rfl

structure Snapshot (S : Type) where
  len : Nat
  value : S
  bytesOK : Bool

def Valid (step : State → Frame → Option State) (start : State)
    (log : List Frame) (cp : Snapshot State) : Prop :=
  cp.bytesOK = true ∧ cp.len ≤ log.length ∧ replay step start (log.take cp.len) = some cp.value

def restore (step : State → Frame → Option State) (cp : Snapshot State) (log : List Frame) :=
  replay step cp.value (log.drop cp.len)

theorem checkpoint (valid : Valid step s log cp) :
    restore step cp log = replay step s log := by
  have full := append step s (log.take cp.len) (log.drop cp.len)
  rw [List.take_append_drop,valid.2.2] at full
  exact full.symm

theorem fallback (ok₁ : Valid step s log cp₁) (ok₂ : Valid step s log cp₂) :
    restore step cp₁ log = restore step cp₂ log := by
  rw [checkpoint ok₁, checkpoint ok₂]

theorem exactCursor (ok : Valid step s log cp) (k : cp.len = log.length) :
    replay step s log = some cp.value := by
  simpa [k] using ok.2.2

theorem repeatedCrash {cp : Snapshot State} {xs ys : List Frame} (bound : cp.len ≤ xs.length)
    (h : restore step cp xs = some middle) :
    restore step cp (xs ++ ys) = replay step middle ys := by
  unfold restore at *
  rw [List.drop_append_of_le_length bound, append,h]
  rfl

theorem extended (valid : Valid step s log cp) (suffix : List Frame) :
    Valid step s (log ++ suffix) cp := by
  obtain ⟨bytes,limit,eq⟩ := valid
  refine ⟨bytes,by simp; omega,?_⟩
  rw [List.take_append_of_le_length limit]
  exact eq

def checkedRestore [DecidableEq State] (step : State → Frame → Option State)
    (s : State) (log : List Frame) (cp : Snapshot State) : Option State :=
  if cp.bytesOK = true ∧ cp.len ≤ log.length ∧ replay step s (log.take cp.len) = some cp.value then
    restore step cp log
  else replay step s log

theorem checkedRestoreExact [DecidableEq State] (step : State → Frame → Option State)
    (s : State) (log : List Frame) (cp : Snapshot State) :
    checkedRestore step s log cp = replay step s log := by
  unfold checkedRestore
  split
  · rename_i h; exact checkpoint h
  · rfl

def count (s f : Nat) := some (s+f)

-- Both snapshots may be checksummed faithfully. One contains the wrong
-- view. No assumption about an invalid hash is needed for this distinction.
theorem wrongView :
    let cp : Snapshot Nat := ⟨1,11,true⟩
    cp.bytesOK = true ∧ cp.len ≤ [2,3].length ∧
      restore count cp [2,3] ≠ replay count 0 [2,3] ∧
      checkedRestore count 0 [2,3] cp = some 5 := by decide

theorem noCapacity (n : Nat) (long : 65536 < n) :
    ¬ ∃ slots : List Frame, slots.length = n ∧ slots.length ≤ 65536 := by
  rintro ⟨_,eq,bound⟩
  omega

theorem unpagedTwentyYears :
    ¬ ∃ slots : List Nat, slots.length = 7300000 ∧ slots.length ≤ 65536 :=
  noCapacity 7300000 (by decide)

#print axioms failedSuffix
#print axioms append
#print axioms committedPrefixes
#print axioms isolatedFailure
#print axioms checkpoint
#print axioms fallback
#print axioms exactCursor
#print axioms repeatedCrash
#print axioms extended
#print axioms checkedRestoreExact
#print axioms wrongView
#print axioms noCapacity
#print axioms unpagedTwentyYears

end Wvn.LogReplay
