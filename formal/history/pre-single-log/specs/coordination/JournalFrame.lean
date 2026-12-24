/- The conditional object key is (shard, ordinal). A payload's declared
   footprint must include every mutable check as well as every update. -/
namespace Wvn.JournalFrame

inductive Shard where
  | control
  | repo (id : Nat)
  deriving DecidableEq

abbrev Vector := Shard → Nat
structure Entry (α : Type) where
  payload : α
  shard : Shard
  checked : Nat
  reads : Nat → Prop
  writes : Nat → Prop

structure Frame (α : Type) where
  shard : Shard
  ordinal : Nat
  generation : Nat
  clock : Nat
  entries : List (Entry α)

structure View where
  roster : Nat → Prop
  cursor : Vector
  generation : Nat
  ceiling : Nat

def Open (v : View) : Shard → Prop
  | .control => True
  | .repo id => v.roster id

variable {α : Type}
def Independent (x y : Entry α) :=
  ∀ k, (x.writes k → ¬y.writes k ∧ ¬y.reads k) ∧ (y.writes k → ¬x.reads k)

-- SQLite stores every counter and timestamp strictly below the
-- maximum signed integer. Check the result of an addition in advance.
def maxSQL : Nat := 9223372036854775807
def CanAdd (start delta : Nat) := delta < maxSQL ∧ start < maxSQL - delta
def CanAppend (n : Nat) := n < maxSQL - 1
-- Physical ordinals start at zero. The normal control limit applies
-- to the next conditional PUT, not the length after a successful PUT.
def recoveryOrdinalReserve : Nat := 65536
def normalMaxControlOrdinal := maxSQL - 2 - recoveryOrdinalReserve
def OnlineControl (ordinal : Nat) := ordinal < normalMaxControlOrdinal
def CanBeginRestore (ordinal pending : Nat) := CanAdd ordinal (2 + pending)

structure BoundedSqlInt where
  value : Nat
  bound : value < maxSQL

def checked (x : Int) : Option BoundedSqlInt :=
  if 0 ≤ x then
    if hi : x.toNat < maxSQL then some ⟨x.toNat,hi⟩ else none
  else none

def BoundedSqlInt.add (x : BoundedSqlInt) (delta : Nat) : Option BoundedSqlInt :=
  if h : delta < maxSQL ∧ x.value < maxSQL - delta then
    some ⟨x.value + delta,by omega⟩
  else none

theorem signedExact (x : Int) : (checked x).isSome = true ↔ 0 ≤ x ∧ x < (maxSQL : Int) := by
  unfold checked
  split
  · split <;> simp <;> omega
  · simp_all <;> omega

theorem plusExact (x : BoundedSqlInt) (delta : Nat) :
    (x.add delta).isSome = true ↔ x.value + delta < maxSQL := by
  unfold BoundedSqlInt.add
  split <;> simp <;> omega

theorem storedSum (x y : BoundedSqlInt) (ok : x.add d = some y) :
    y.value = x.value + d ∧ y.value < maxSQL := by
  unfold BoundedSqlInt.add at ok
  split at ok
  · cases ok
    exact ⟨rfl,by change x.value + d < maxSQL; omega⟩
  · contradiction

theorem onlineCursor (allowed : OnlineControl n) : n+1 ≤ normalMaxControlOrdinal :=
  allowed

theorem beginExact (n k : Nat) : CanBeginRestore n k ↔ n + 2 + k < maxSQL := by
  unfold CanBeginRestore CanAdd
  omega

theorem lastOnline (k : Nat) :
    CanBeginRestore normalMaxControlOrdinal k ↔ k < recoveryOrdinalReserve := by
  rw [beginExact]
  unfold normalMaxControlOrdinal recoveryOrdinalReserve maxSQL
  omega

theorem reserved (cursor : n ≤ normalMaxControlOrdinal) (openOps : k < recoveryOrdinalReserve) :
    CanBeginRestore n k := by
  have room := (beginExact _ _).mp ((lastOnline k).mpr openOps)
  rw [beginExact]
  omega

-- One Begin, at most one finalization frame per open operation and
-- one FinalizeRestoreBarrier. A shorter grouped schedule also fits.
theorem scheduleFits (ok : CanBeginRestore n k) (spent : i ≤ k + 1) :
    CanAppend (n + i) ∧ n + i + 1 < maxSQL := by
  have := (beginExact _ _).mp ok
  unfold CanAppend
  omega

theorem reserveEdge :
    OnlineControl (normalMaxControlOrdinal - 1) ∧
    ¬OnlineControl normalMaxControlOrdinal ∧
    CanBeginRestore normalMaxControlOrdinal 65535 ∧
    ¬CanBeginRestore normalMaxControlOrdinal 65536 ∧
    ¬CanBeginRestore (normalMaxControlOrdinal + 1) 65535 := by
  unfold OnlineControl CanBeginRestore CanAdd normalMaxControlOrdinal recoveryOrdinalReserve maxSQL
  decide

theorem afterCollision :
    CanBeginRestore (maxSQL - 4) 1 ∧ ¬CanBeginRestore (maxSQL - 3) 1 ∧
    CanBeginRestore (maxSQL - 3) 0 := by
  unfold CanBeginRestore CanAdd maxSQL
  decide

def InRange (v : View) (f : Frame α) :=
  CanAppend f.ordinal ∧ f.generation < maxSQL ∧ v.ceiling < maxSQL

structure Valid (v : View) (f : Frame α) (qualifies : α → Prop) : Prop where
  created : Open v f.shard
  contiguous : f.ordinal = v.cursor f.shard
  generation : f.generation = v.generation
  timed : f.clock ≤ v.ceiling
  nonempty : 1 ≤ f.entries.length
  bounded : f.entries.length ≤ 32
  checked : ∀ e ∈ f.entries, e.shard = f.shard ∧ e.checked = f.ordinal ∧ qualifies e.payload
  isolated : f.entries.Pairwise Independent
  width : InRange v f

variable {v : View} {f : Frame α} {q : α → Prop}

theorem gated (ok : Valid v f q) (atRepo : f.shard = .repo r) : v.roster r := by
  have opened := ok.created
  rwa [atRepo, Open] at opened

theorem limits (ok : Valid v f q) : 1 ≤ f.entries.length ∧ f.entries.length ≤ 32 :=
  ⟨ok.nonempty,ok.bounded⟩

theorem samePrefix (ok : Valid v f q) (member : e ∈ f.entries) :
    e.shard = f.shard ∧ e.checked = v.cursor f.shard ∧ q e.payload := by
  obtain ⟨same,atSlot,ready⟩ := ok.checked e member
  exact ⟨same,atSlot.trans ok.contiguous,ready⟩

theorem syncConflict {x y : Entry α} {k : Nat} (sync : x.writes k) (auth : y.reads k) :
    ¬Independent x y ∧ ¬Independent y x :=
  ⟨fun h => ((h k).1 sync).2 auth, fun h => (h k).2 sync auth⟩

abbrev Cells := Nat → Nat
noncomputable def patch (s : Cells) (e : Entry α) (values : Cells) : Cells := by
  classical
  exact fun k => if e.writes k then values k else s k

theorem preservesChecks (s a : Cells) {x y : Entry α} (h : Independent x y)
    (read : y.reads k) : patch s x a k = s k := by
  have denied : ¬x.writes k := fun hit => ((h k).1 hit).2 read
  simp [patch,denied]

theorem commute (s a b : Cells) {x y : Entry α} (h : Independent x y) :
    patch (patch s x a) y b = patch (patch s y b) x a := by
  funext k
  by_cases hit : x.writes k
  · simp [patch,hit,((h k).1 hit).1]
  · simp [patch,hit]

def advance (c : Vector) (sh : Shard) : Vector :=
  fun i => if i = sh then c i + 1 else c i

theorem singleOrdinal (ok : Valid v f q) : advance v.cursor f.shard f.shard = f.ordinal+1 := by
  simp [advance,ok.contiguous]

theorem separate (c : Vector) (distinct : a ≠ b) : advance c b a = c a := by
  simp [advance,distinct]

theorem concurrent (c : Vector) (a b : Shard) :
    advance (advance c a) b = advance (advance c b) a := by
  funext k
  by_cases u : k = a <;> by_cases w : k = b <;> simp [advance,u,w] <;> grind

abbrev Store (α : Type) := Shard → List (Frame α)
def appendAt (s : Store α) (f : Frame α) : Store α :=
  fun sh => if sh = f.shard ∧ f.ordinal = (s sh).length then s sh ++ [f] else s sh

theorem exact (s : Store α) (ok : Valid v f q) (caughtUp : v.cursor f.shard = (s f.shard).length) :
    appendAt s f f.shard = s f.shard ++ [f] := by
  simp [appendAt,ok.contiguous,caughtUp]

theorem delayed (s : Store α) (late : f.ordinal < (s f.shard).length) :
    appendAt s f = s := by
  funext sh
  by_cases same : sh = f.shard
  · subst sh
    simp [appendAt, Nat.ne_of_lt late]
  · simp [appendAt,same]

theorem collision (s : Store α) {win : Frame α} (sh : f.shard = win.shard)
    (n : f.ordinal = win.ordinal) (atEnd : win.ordinal = (s win.shard).length) :
    appendAt (appendAt s win) f = appendAt s win := by
  apply delayed
  simp [appendAt,sh,n,atEnd]

theorem separateWrites (s : Store α) (a b : Frame α) (apart : a.shard ≠ b.shard) :
    appendAt (appendAt s a) b = appendAt (appendAt s b) a := by
  funext sh
  by_cases left : sh = a.shard
  · subst sh
    simp [appendAt,apart]
  · simp [appendAt,left]

private def sample (n : Nat) : Frame Nat :=
  ⟨.repo 2, 7, 3, 10, (List.range n).map fun i => ⟨i,.repo 2,7,fun _ => False,fun k => k = i⟩⟩
private def exampleView : View := ⟨fun r => r = 2, fun _ => 7, 3, 10⟩

theorem fits (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 32) :
    Valid exampleView (sample n) (fun _ => True) := by
  refine ⟨rfl,rfl,rfl,Nat.le_refl _,?_,?_,?_,?_,?_⟩
  · simpa [sample]
  · simpa [sample]
  · simp [sample]
  · rw [sample,List.pairwise_map]
    exact (List.nodup_range).imp (by
      intro i j different k
      simp
      grind)
  · change 7 < maxSQL - 1 ∧ 3 < maxSQL ∧ 10 < maxSQL
    decide

theorem tooLarge : ¬Valid exampleView (sample 33) (fun _ => True) := by
  intro valid
  have := valid.bounded
  simp [sample] at this

-- Length is the next ordinal. Its successor must fit before the
-- immutable conditional write, not just before applying the frame.
def Fits (exclusive : Nat) (c : Vector) := ∀ sh, c sh < exclusive

theorem lengthBound (fits : Fits bound v.cursor) (ok : Valid v f q) :
    Fits bound (advance v.cursor f.shard) ↔ f.ordinal+1 < bound := by
  constructor
  · intro projected
    rw [← singleOrdinal ok]
    exact projected _
  · intro room sh
    by_cases same : sh = f.shard
    · rw [same,singleOrdinal ok]
      exact room
    · rw [separate _ same]
      exact fits sh

theorem checkedAdd (start delta : Nat) : CanAdd start delta ↔ start + delta < maxSQL := by
  unfold CanAdd
  omega

theorem beforePut (ok : Valid v f q) :
    f.ordinal < maxSQL - 1 ∧ f.ordinal+1 < maxSQL ∧
    f.generation < maxSQL ∧ f.clock < maxSQL := by
  obtain ⟨ordinal,gen,ceiling⟩ := ok.width
  exact ⟨ordinal,(checkedAdd _ 1).mp ⟨by decide,ordinal⟩,gen,Nat.lt_of_le_of_lt ok.timed ceiling⟩

theorem noOverflow (fits : Fits maxSQL v.cursor) (ok : Valid v f q) :
    Fits maxSQL (advance v.cursor f.shard) := (lengthBound fits ok).mpr (beforePut ok).2.1

theorem exhaustion (full : maxSQL - 1 ≤ v.cursor f.shard) : ¬ Valid v f q := by
  intro ok
  exact Nat.not_lt_of_ge (ok.contiguous ▸ full : maxSQL - 1 ≤ f.ordinal) (beforePut ok).1

theorem lastWritable :
    CanAppend (maxSQL - 2) ∧ ¬CanAppend (maxSQL - 1) ∧
    CanAdd (maxSQL - 60001) 60000 ∧ ¬ CanAdd (maxSQL - 60000) 60000 := by
  unfold CanAppend CanAdd
  decide

-- k intervening frames (including FinalizeRevoke frames) also consume
-- ordinals. The check on C_b alone only budgets for a direct final.
theorem restoreBudget (beginAt extra : Nat) :
    CanAppend (beginAt + 1 + extra) ↔ beginAt + 2 + extra < maxSQL := by
  unfold CanAppend
  omega

theorem restoreExhausted :
    CanBeginRestore (maxSQL - 3) 0 ∧ CanAppend (maxSQL - 3 + 1) ∧
    ¬ CanAppend (maxSQL - 3 + 2) := by
  unfold CanBeginRestore CanAdd CanAppend maxSQL
  decide

theorem readSharing {x y : Entry α} (emptyX : ∀ k, ¬x.writes k)
    (emptyY : ∀ k, ¬y.writes k) : Independent x y := by
  intro k
  simp [emptyX,emptyY]

theorem writeConflict {x y : Entry α} {k : Nat} (first : x.writes k) (second : y.writes k) :
    ¬Independent x y := fun h => ((h k).1 first).1 second

theorem signedBoundary : 2^63-1 < (2^64 : Nat) ∧
    ¬((2^63-1)+1 < (2^63 : Nat)) ∧ (2^63-1)+1 < (2^64 : Nat) := by decide

theorem unsignedBoundary : 2^64-1 < (2^64 : Nat) ∧
    ¬((2^64-1)+1 < (2^64 : Nat)) := by decide

#print axioms signedExact
#print axioms plusExact
#print axioms storedSum
#print axioms onlineCursor
#print axioms beginExact
#print axioms lastOnline
#print axioms reserved
#print axioms scheduleFits
#print axioms reserveEdge
#print axioms afterCollision
#print axioms gated
#print axioms limits
#print axioms samePrefix
#print axioms syncConflict
#print axioms preservesChecks
#print axioms commute
#print axioms singleOrdinal
#print axioms separate
#print axioms concurrent
#print axioms exact
#print axioms delayed
#print axioms collision
#print axioms separateWrites
#print axioms fits
#print axioms tooLarge
#print axioms lengthBound
#print axioms checkedAdd
#print axioms beforePut
#print axioms noOverflow
#print axioms exhaustion
#print axioms lastWritable
#print axioms restoreBudget
#print axioms restoreExhausted
#print axioms readSharing
#print axioms writeConflict
#print axioms signedBoundary
#print axioms unsignedBoundary
end Wvn.JournalFrame
