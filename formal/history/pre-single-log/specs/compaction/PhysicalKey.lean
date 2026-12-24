import Install
import Reaper
/- §3.1. A key is the full tuple represented by a Pack store path.
   Freshness is non-reuse, never an ordering assumption about ULIDs.
   Verified membership is Repository-scoped even for identical content. -/
namespace Wvn.PhysicalKey
open Store Graph Index

inductive Kind where
  | tree | data
  deriving DecidableEq

structure Key where
  repo : Nat
  kind : Kind
  digest : Nat
  incarnation : Nat
  deriving DecidableEq

structure Member where
  repo : Nat
  id : Nat
  deriving DecidableEq

def inside (index : Key → Nat → Prop) (p : Key) (m : Member) :=
  p.repo = m.repo ∧ index p m.id

def child (edges : Nat → Nat → Nat → Prop) (m n : Member) :=
  n.repo = m.repo ∧ edges m.repo m.id n.id

def reserve (used : Key → Prop) (fresh : Key) :=
  ∀ old, used old → old.repo = fresh.repo → old.kind = fresh.kind →
    old.digest = fresh.digest → old.incarnation ≠ fresh.incarnation

variable {a b : Key} {used : Key → Prop}
variable {index : Key → Nat → Prop} {edges : Nat → Nat → Nat → Prop}

theorem distinct (live : used a) (unused : reserve used b) : a ≠ b := by
  intro eq
  subst a
  exact unused b live rfl rfl rfl rfl

theorem differentRepo (foreign : a.repo ≠ b.repo) : a ≠ b :=
  fun eq => foreign (congrArg Key.repo eq)

-- Apply arbitrary delayed or repeated deletes to the exact keys issued.
def remove (bytes : Key → Prop) (pending : List Key) (p : Key) :=
  bytes p ∧ p ∉ pending

theorem lateSafe {delayed : List Key} (old : ∀ p, p ∈ delayed → used p)
    (fresh : reserve used b) (bytes : Key → Prop) (verified : bytes b) :
    remove bytes delayed b :=
  ⟨verified,fun hit => distinct (old b hit) fresh rfl⟩

theorem repoPreserved {m n : Member} (h : Reach (child edges) m n) : n.repo = m.repo := by
  induction h with
  | root => rfl
  | edge _ link ih => exact link.1.trans ih

theorem localRead {s : World Member Key} (h : History (child edges) (inside index) s)
    {r m : Member} (current : s.idx.roots r) (dep : Reach (child edges) r m) :
    ∃ p, p.repo = r.repo ∧ s.idx.active p ∧ index p m.id ∧ s.bytes p ∧ ¬ s.deleting p := by
  obtain ⟨p,active,⟨owner,member⟩,data,clear⟩ := readable h (.inl ⟨r,current,dep⟩)
  exact ⟨p,owner.trans (repoPreserved dep),active,member,data,clear⟩

theorem noForeignReuse {r : Member} {act : Key → Prop}
    (other : ∀ p, act p → p.repo ≠ r.repo) : ¬ Has (inside index) act r :=
  fun ⟨p,h,hit⟩ => other p h hit.1

-- Plan custody must exist at the final decision for each staged Pack.
-- Only Session reservations use expiring timestamps.
structure Checked (s : World Member Key) (plan : Nat) (added : Key → Prop)
    (now : Nat) (rows : Key → Reaper.Record) : Prop where
  observed : ∀ p, added p → Reaper.cell (rows p) = key s p
  clock : ∀ p, added p → (rows p).now = now
  valid : ∀ p, added p → (rows p).planRow plan
  verified : ∀ p, added p → (rows p).confirmed plan

variable {s : World Member Key} {plan now : Nat} {rows : Key → Reaper.Record}
variable {added : Key → Prop}

theorem admitted (checked : Checked s plan added now rows) : Install.ready s added plan := by
  intro p held
  change (key s p).confirmed plan
  rw [← checked.observed _ held]
  exact ⟨.inr (checked.valid _ held),checked.verified _ held⟩

theorem missingReservation (staged : added a) (missing : ¬(rows a).planRow plan) :
    ¬ Checked s plan added now rows :=
  fun ok => missing (ok.valid _ staged)

theorem timedOwnerRejected (staged : added a) {untilTime : Nat}
    (record : (rows a).pendingExpiry plan = some untilTime) :
    ¬ Checked s plan added now rows :=
  missingReservation staged ((rows a).disjoint _ _ record)

-- Offline maintenance only. Online SeedPacks are additive.
def clear (v : View Member Key) (index : Key → Nat → Prop) (ttl : Member → Prop)
    (staged : Key → Prop) :=
  ∀ b, v.rescued b ∨ v.pins b ∨ ttl b →
    Has (inside index) (outside v) b ∨ Has (inside index) staged b

theorem swapHistory (history : History (child edges) (inside index) s)
    (checked : Checked s plan added now rows)
    (owner : s.idx.job = some plan)
    (old : ∀ p, s.idx.target p → used p)
    (fresh : ∀ p, added p → reserve used p)
    (main : ∀ b, s.idx.marked b → Has (inside index) added b)
    {ttl : Member → Prop} (covered : clear s.idx index ttl added) :
    let t := Install.install s (swap s.idx added) added plan
    History (child edges) (inside index) t ∧
    ∀ b, ttl b → ReadableAt (inside index) t b := by
  have disjoint : ∀ p, added p → ¬ s.idx.target p :=
    fun p h target => distinct (old _ target) (fresh _ h) rfl
  have valid : ValidSwap (inside index) s.idx plan added := by
    refine ⟨owner,disjoint,main,?_⟩
    rintro b ⟨must,noside,nostage⟩
    exact (covered b (must.imp_right Or.inl)).elim noside nostage
  have after := History.next history (Install.swapStep (admitted checked) valid)
  refine ⟨after,?_⟩
  intro b temp
  let t := Install.install s (swap s.idx added) added plan
  have has : Has (inside index) t.idx.active b := by
    rcases covered b (.inr (.inr temp)) with ⟨p,⟨prior,keep⟩,mem⟩ | ⟨p,staged,mem⟩
    · exact ⟨p,⟨.inl prior,keep⟩,mem⟩
    · exact ⟨p,⟨.inr staged,disjoint p staged⟩,mem⟩
  obtain ⟨p,active,mem⟩ := has
  have ok := (allHistories after).physical p
  exact ⟨p,active,mem,ok.durable (.inl active),ok.excluded (.inl active)⟩

theorem otherRepoUnchanged {repo : Nat}
    (target : ∀ p, s.idx.target p → p.repo = repo)
    (staging : ∀ p, added p → p.repo = repo) (foreign : a.repo ≠ repo) :
    (swap s.idx added).active a ↔ s.idx.active a := by
  have outside : ¬ s.idx.target a := fun h => foreign (target _ h)
  have no : ¬ added a := fun h => foreign (staging _ h)
  simp [swap,extend,outside,no]

#print axioms distinct
#print axioms differentRepo
#print axioms lateSafe
#print axioms repoPreserved
#print axioms localRead
#print axioms noForeignReuse
#print axioms admitted
#print axioms missingReservation
#print axioms timedOwnerRejected
#print axioms swapHistory
#print axioms otherRepoUnchanged
end Wvn.PhysicalKey
