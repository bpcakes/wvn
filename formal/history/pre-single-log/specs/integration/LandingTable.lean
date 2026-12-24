import LandingRetry
/- §3.3. A serialized Write-Actor table. The index is scoped to the
   Repository. Branch and Change freezes are checked against all other
   Landing reservations, including Changes queued on another Branch. -/
namespace Wvn.LandingTable
open ReservationSweep LandingRetry

abbrev Id := Nat × Nat
structure Frozen where
  branch : Nat
  expected : Nat
  changes : List Nat
  revisions : List Nat
  pins : List JournalProjection.Pack
  deriving DecidableEq

def frozen (w : Window.Request) : Frozen :=
  ⟨w.branch,w.first,w.items.map Window.change,w.items.map Window.Candidate.revision,w.pinned⟩

structure Row where
  hold : Hold
  data : Frozen
  deriving DecidableEq

def row (w : Window.Request) : Row := ⟨reserve w,frozen w⟩
def index (r : Hold) : Id := (r.repo,r.id)
abbrev Table := Id → Option Row

def put (t : Table) (k : Id) (v : Option Row) : Table := fun j => if j = k then v else t j

def separate (a b : Frozen) :=
  a.branch ≠ b.branch ∧ ∀ c ∈ a.changes, c ∉ b.changes

def free (t : Table) (k : Id) (a : Frozen) :=
  ∀ j b, j ≠ k → j.1 = k.1 → t j = some b → separate a b.data

def Safe (t : Table) :=
  ∀ k a, t k = some a → index a.hold = k ∧ free t k a.data

def atHead (t : Table) (r : Hold) := (t (index r)).map Row.hold

def write (t : Table) (r : Hold) (log : Tape) (retry : Option Retry) :=
  let now := t (index r)
  let next := release r (atHead t r) log retry
  put t (index r) (now.bind fun a => next.map fun h => Row.mk h a.data)

variable {t u : Table} {r : Hold} {a b : Row} {k j : Id}

theorem symm (h : separate a.data b.data) : separate b.data a.data :=
  ⟨Ne.symm h.1,fun c hb ha => h.2 c ha hb⟩

theorem swap (valid : Safe t)
    (allowed : ∀ a, v = some a → index a.hold = k ∧ free t k a.data) :
    Safe (put t k v) := by
  intro i x hit
  by_cases same : i = k
  · subst i
    obtain ⟨id,clear⟩ := allowed x (by simpa [put] using hit)
    exact ⟨id,fun j y diff repo found => clear j y diff repo (by simpa [put,diff] using found)⟩
  · have old : t i = some x := by simpa [put,same] using hit
    obtain ⟨id,clear⟩ := valid i x old
    refine ⟨id,?_⟩
    intro j y diff repo found
    by_cases changed : j = k
    · subst j
      exact symm ((allowed y (by simpa [put] using found)).2 i x same repo.symm old)
    · exact clear j y diff repo (by simpa [put,changed] using found)

theorem admit (valid : Safe t) (vacant : t (index (reserve w)) = none)
    (fresh : free t (index (reserve w)) (frozen w)) :
    Safe (put t (index (reserve w)) (some (row w))) ∧ t (index (reserve w)) = none :=
  ⟨swap valid (by rintro _ h; cases h; exact ⟨rfl,fresh⟩),vacant⟩

theorem frozenElsewhere (valid : Safe t) (active : t k = some a) (other : t j = some b)
    (repo : k.1 = j.1) (overlap : a.data.branch = b.data.branch ∨
      ∃ c ∈ a.data.changes, c ∈ b.data.changes) : k = j := by
  apply Classical.byContradiction
  intro diff
  have clear := (valid k a active).2 j b (Ne.symm diff) repo.symm other
  rcases overlap with branch|⟨c,m,n⟩
  · exact clear.1 branch
  · exact clear.2 c m n

theorem sameOwner {live : Option Hold} (old : live = some h) (kept : release r live log retry = some next) :
    index next = index h := by
  subst live
  by_cases shared : key h = key r
  · have same : index r = index h := by
      simp [key] at shared
      simp [index,shared.1,shared.2.1]
    unfold release resolve at kept
    simp only [Option.map_some,shared,ne_eq,not_true_eq_false,if_false] at kept
    cases info : inspect r log <;> cases retry <;> simp [info] at kept <;>
      repeat' first | split at kept | contradiction
    all_goals cases kept <;> first | exact same | rfl | (rename_i bad; split at bad <;> cases bad <;> exact same)
  · simp [release,resolve,shared] at kept
    rw [← kept]

theorem safeWrite (valid : Safe t) : Safe (write t r log retry) := by
  apply swap valid
  intro x hit
  obtain ⟨y,prev,updated⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨h,won,eq⟩ := Option.map_eq_some_iff.mp updated
  obtain ⟨id,clear⟩ := valid _ _ prev
  subst x
  exact ⟨(sameOwner (h := y.hold) (by simp [atHead,prev]) won).trans id,clear⟩

theorem other (diff : j ≠ index r) : write t r log retry j = t j := by simp [write,put,diff]

theorem unchanged (diff : (atHead t r).map key ≠ some (key r)) : write t r log retry = t := by
  have stable := (staleOffer (live := atHead t r) (r := r) (t := log) (retry := retry) diff).2
  funext j
  by_cases eq : j = index r
  · subst j
    simp only [write,put,if_true,stable]
    unfold atHead
    cases t (index r) <;> rfl
  · exact other eq

theorem rebindOwner (live : t (index r) = some ⟨r,data⟩)
    (unrelated : inspect r log = .other) (same : SameWindow r log w) (lock : frozen w = data)
    (review : Window.Admitted s v w) :
    write t r log (some (offerFor w)) (index r) = some (row w) ∧
    ∀ stale fresh, write (write t r log (some (offerFor w))) r stale fresh =
      write t r log (some (offerFor w)) := by
  have bound : write t r log (some (offerFor w)) (index r) = some (row w) := by
    simp [write,put,atHead,live,(replacement unrelated same review).1,row,lock]
  refine ⟨bound,fun _ _ => unchanged ?_⟩
  have later := (replacement unrelated same review).2.2.2.2.1
  simp [atHead,bound,key,row,reserve]
  omega

theorem clear (live : t (index r) = some ⟨r,data⟩)
    (gone : write t r log retry (index r) = none) :
    r.checked < log.cursor ∧ (inspect r log = .committed r.id ∨ inspect r log = .aborted r.id ∨
      (inspect r log = .other ∧ ∃ x, retry = some x ∧ allowed r log x = false)) := by
  have released : release r (some r) log retry = none := by
    simp [write,put,atHead,live] at gone
    exact gone
  exact (requiresProjection (by simp) released).2

-- Project-and-rescan by itself does not move the cursor in the
-- reservation. A recovering owner must resume the collision path.
theorem rescanOnly (live : t (index r) = some ⟨r,data⟩)
    (unrelated : inspect r log = .other) : write t r log none = t := by
  funext j
  by_cases eq : j = index r
  · subst j
    simp [write,put,atHead,live,release,resolve,unrelated]
  · exact other eq

inductive History : Table → Prop where
  | start : History (fun _ => none)
  | reserveRow {t : Table} (old : History t) (vacant : t (index (reserve w)) = none)
      (fresh : free t (index (reserve w)) (frozen w)) :
      History (put t (index (reserve w)) (some (row w)))
  | decideRow {t : Table} (old : History t) (r : Hold) (log : Tape) (retry : Option Retry) :
      History (write t r log retry)
  | rollback {t : Table} (old : History t) : History t

theorem preserved (run : History t) : Safe t := by
  induction run with
  | start => simp [Safe]
  | reserveRow _ vacant fresh ih => exact (admit ih vacant fresh).1
  | decideRow _ _ _ _ ih => exact safeWrite ih
  | rollback _ ih => exact ih

#print axioms symm
#print axioms swap
#print axioms admit
#print axioms frozenElsewhere
#print axioms sameOwner
#print axioms safeWrite
#print axioms other
#print axioms unchanged
#print axioms rebindOwner
#print axioms clear
#print axioms rescanOnly
#print axioms preserved
end Wvn.LandingTable
