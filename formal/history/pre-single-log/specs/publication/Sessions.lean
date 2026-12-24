import PublicationSafety
import JournalFrame
/- §3.1. Upload session identities denote fresh owner incarnations.
   have_check does not touch this ledger. UploadCommit couples the expiry
   to every staged physical key during a refresh. All times are milliseconds. -/
namespace Wvn.Session
open Graph Index Store
variable {M P : Type}

def maxLifetime : Nat := 1_800_000

def inRange (created expiry : Nat) :=
  created < JournalFrame.maxSQL - maxLifetime ∧ expiry ≤ created + maxLifetime

instance (c e : Nat) : Decidable (inRange c e) := by unfold inRange; infer_instance

theorem fits (h : inRange c e) :
    c + maxLifetime < JournalFrame.maxSQL ∧ e < JournalFrame.maxSQL := by
  unfold inRange JournalFrame.maxSQL maxLifetime at *
  omega

structure Row (M : Type) where
  actor : Nat
  repo : Nat
  base : M → Prop
  created : Nat
  expiry : Nat

structure Ledger (M : Type) where
  now : Nat
  used : Nat → Prop
  rows : Nat → Option (Row M)

def live (l : Ledger M) (id : Nat) (r : Row M) :=
  l.rows id = some r ∧ l.now < r.expiry

def start (l : Ledger M) (id actor repo expiry : Nat) (base : M → Prop) : Ledger M :=
  {l with used := fun j => l.used j ∨ j = id
          rows := fun j => if j = id then some ⟨actor,repo,base,l.now,expiry⟩ else l.rows j}

def renew (l : Ledger M) (id : Nat) (r : Row M) (expiry : Nat) :=
  {l with rows := fun j => if j = id then some {r with expiry} else l.rows j}

def consume (l : Ledger M) (id : Nat) :=
  {l with rows := fun j => if j = id then none else l.rows j}

variable {l : Ledger M} {r : Row M} {id : Nat}

theorem consumed (l : Ledger M) (id : Nat) (r : Row M) : ¬live (consume l id) id r := by
  simp [live,consume]

def Authorized (l : Ledger M) (q : Publication.Request) (r : Row M) :=
  live l q.session r ∧ q.key.repo = r.repo ∧ q.key.actor = r.actor

theorem wrongOwner {q : Publication.Request}
    (wrong : q.key.repo ≠ r.repo ∨ q.key.actor ≠ r.actor) : ¬Authorized l q r := by
  rintro ⟨_,repo,actor⟩
  exact wrong.elim (fun h => h repo) (fun h => h actor)

theorem expired {q : Publication.Request} (late : r.expiry ≤ l.now) :
    ¬Authorized l q r := fun h => Nat.not_lt_of_ge late h.1.2

def admission {s : World M P} {root : M} {q : Publication.Request}
    {child : M → M → Prop} {inside : P → M → Prop}
    (_enabled : Authorized l q r) (base : ∀ b, r.base b → s.idx.roots b) (added : P → Prop)
    (supplied : ∀ b, Visit child r.base root b → Has inside added b ∨ Has inside s.idx.active b) :
    Joint.Admission child inside s root q.session where
  base := r.base
  added := added
  remaining := s.idx.pins
  baseRetained := base
  accounted := supplied
  consume := fun _ h => h

inductive Action : Ledger M → Ledger M → Prop where
  | openRow {l : Ledger M} (i actor repo expiry : Nat) (base : M → Prop)
      (fresh : ¬l.used i) (future : l.now < expiry) (cap : inRange l.now expiry) :
      Action l (start l i actor repo expiry base)
  | refresh {l : Ledger M} {i : Nat} {r : Row M}
      (ok : live l i r) (expiry : Nat) (later : r.expiry ≤ expiry)
      (cap : inRange r.created expiry) : Action l (renew l i r expiry)
  | consumeRow (l : Ledger M) (i : Nat) : Action l (consume l i)
  | time (l : Ledger M) (t : Nat) (forward : l.now ≤ t) : Action l {l with now := t}

inductive Later (first : Ledger M) : Ledger M → Prop where
  | start : Later first first
  | next {x y} (prior : Later first x) (step : Action x y) : Later first y

theorem consumptionFinal {s t : Ledger M} (run : Later s t)
    (used : s.used id) (gone : s.rows id = none) : t.used id ∧ t.rows id = none := by
  induction run with
  | start => exact ⟨used,gone⟩
  | next _ step ih =>
    obtain ⟨allocated,empty⟩ := ih
    cases step with
    | openRow i _ _ _ _ fresh _ _ =>
      have diff : id ≠ i := fun same => fresh (same ▸ allocated)
      exact ⟨.inl allocated,by simp [start,diff,empty]⟩
    | @refresh j row current _ _ _ =>
      have diff : id ≠ j := by
        intro same
        subst j
        have h := current.1
        rw [empty] at h
        contradiction
      exact ⟨allocated,by simp [renew,diff,empty]⟩
    | consumeRow => exact ⟨allocated,by simp [consume,empty]⟩
    | time => exact ⟨allocated,empty⟩

theorem bounded {s t : Ledger M} (run : Later s t)
    (initial : ∀ i r, s.rows i = some r → inRange r.created r.expiry) :
    ∀ i r, t.rows i = some r → inRange r.created r.expiry := by
  induction run with
  | start => exact initial
  | next _ move ih =>
    intro i r hit
    cases move with
    | openRow k _ _ _ _ _ _ cap =>
      by_cases same : i = k
      · simp [start,same] at hit
        subst r
        exact cap
      · exact ih i r (by simpa [start,same] using hit)
    | @refresh k _ _ _ _ cap =>
      by_cases same : i = k
      · simp [renew,same] at hit
        subst r
        exact cap
      · exact ih i r (by simpa [renew,same] using hit)
    | consumeRow k =>
      by_cases same : i = k
      · simp [consume,same] at hit
      · exact ih i r (by simpa [consume,same] using hit)
    | time => exact ih i r hit

#print axioms fits
#print axioms consumed
#print axioms wrongOwner
#print axioms expired
#print axioms consumptionFinal
#print axioms bounded
end Wvn.Session
