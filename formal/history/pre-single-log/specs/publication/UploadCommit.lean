import Service
import Reaper
/- §3.1 item 4. Owner = the fresh incarnation (including the session ID).
   All L0 keys are covered, including a TreePack produced by wvnd.
   have_check does not allocate or alter staging custody. -/
namespace Wvn.UploadCommit
open Service Store Graph Index Publication

variable {P : Type} {s : Service.State P} {edge : Nat → Nat → Prop}
variable {inside : P → Nat → Prop} {tree : Nat → Nat} {q : Publication.Request}
variable {r : Session.Row Nat} {added : P → Prop}

structure Staged (s : Service.State P) (owner : Nat) (added : P → Prop)
    (rows : P → Reaper.Record) : Prop where
  current : ∀ p, added p → (rows p).now = s.ledger.now
  matched : ∀ p, added p → Reaper.cell (rows p) = key s.world p
  reserved : ∀ p, added p → ∃ t, (rows p).pendingExpiry owner = some t ∧ s.ledger.now < t
  checked : ∀ p, added p → (rows p).confirmed owner

variable {rows : P → Reaper.Record}

theorem admitted {owner : Nat} (ok : Staged s owner added rows) :
    Install.ready s.world added owner := by
  intro p h
  change (key s.world p).confirmed owner
  rw [← ok.matched _ h]
  obtain ⟨t,record,live⟩ := ok.reserved _ h
  exact ⟨.inl ⟨t,record,by rw [ok.current _ h]; exact live⟩,ok.checked _ h⟩

theorem noStaleKey {p : P} {owner deadline : Nat}
    (member : added p) (row : (rows p).pendingExpiry owner = some deadline)
    (expired : deadline ≤ s.ledger.now) : ¬Staged s owner added rows := by
  intro ok
  obtain ⟨t,found,live⟩ := ok.reserved _ member
  have eq := Option.some.inj (found.symm.trans row)
  omega

theorem noOmission (history : Service.History edge inside tree s)
    (live : Session.live s.ledger q.session r) (repo : q.key.repo = r.repo)
    (actor : q.key.actor = r.actor)
    (unused : s.db.records q.key = none)
    (heads : s.db.heads q.key.repo q.change = q.expected)
    (rev : ¬ logged s.db q.key.repo q.revision)
    (base : ∀ b, r.base b → s.world.idx.roots b)
    (complete : ∀ b, Visit edge r.base (tree q.revision) b →
      Has inside added b ∨ Has inside s.world.idx.active b)
    (staged : Staged s q.session added rows) :
    let done := Service.commit s edge inside tree q r added
    Service.History edge inside tree done ∧ done.ledger.rows q.session = none ∧
    done.db.records q.key = some (q.hash,q.reply) ∧ done.db.epoch = s.db.epoch+1 := by
  have published := Service.History.step history
    (.publish q r added ⟨live,repo,actor⟩ unused heads rev base complete
      (admitted (s := s) staged))
  refine ⟨published,?_,?_,rfl⟩
  · simp [Service.commit,Session.consume]
  · simp [Service.commit,Publication.insert]

theorem missingTree {treePack : P} (member : added treePack)
    (missing : (rows treePack).pendingExpiry owner = none) :
    ¬Staged s owner added rows := by
  intro ok
  obtain ⟨_,hit,_⟩ := ok.reserved _ member
  rw [missing] at hit
  contradiction

-- One indivisible extension of the owner's live reservations. Dead rows
-- are never revived. Other owners are outside the update's footprint.
def refresh (rows : P → Nat → Option Nat) (owner now next : Nat) (p : P) (i : Nat) :=
  if i = owner then
    match rows p i with
    | some old => if now < old then some (max old next) else some old
    | none => none
  else rows p i

theorem refreshed (table : P → Nat → Option Nat) {i now expiry later : Nat}
    (pins : ∀ p, added p → Reaper.current (table p) now i)
    (atCommit : later < expiry) :
    (∀ p, added p → Reaper.current (refresh table i now expiry p) later i) ∧
    (∀ p j, j ≠ i → refresh table i now expiry p j = table p j) := by
  constructor
  · intro p hit
    obtain ⟨old,found,unexpired⟩ := pins p hit
    exact ⟨max old expiry,by simp [refresh,found,unexpired],
      Nat.lt_of_lt_of_le atCommit (Nat.le_max_right _ _)⟩
  · intro p j diff
    simp [refresh,diff]

theorem noRevival (table : P → Nat → Option Nat) (p : P) {i now old expiry : Nat}
    (was : table p i = some old) (dead : old ≤ now) :
    refresh table i now expiry p i = some old := by
  simp [refresh,was,Nat.not_lt_of_ge dead]

-- Milliseconds from the original opening of one Upload session. During a
-- refresh the set of reservations is fixed. Other owners may share keys.
structure Lifetime (P : Type) where
  owner : Nat
  session : Session.Row Nat
  attached : P → Bool
  table : P → Nat → Option Nat

def Coupled (x : Lifetime P) :=
  Session.inRange x.session.created x.session.expiry ∧
  ∀ p, x.table p x.owner = if x.attached p then some x.session.expiry else none

structure CanRenew (x : Lifetime P) (now next : Nat) : Prop where
  old : Coupled x
  started : x.session.created ≤ now
  live : now < x.session.expiry
  advances : x.session.expiry ≤ next
  cap : next ≤ x.session.created + Session.maxLifetime

def renew (x : Lifetime P) (now next : Nat) : Lifetime P :=
  {x with session := {x.session with expiry := next},
          table := refresh x.table x.owner now next}

variable {x y : Lifetime P} {now next : Nat}

theorem renewAll (h : CanRenew x now next) :
    Coupled (renew x now next) ∧
    ∀ p j, j ≠ x.owner → (renew x now next).table p j = x.table p j := by
  refine ⟨⟨⟨h.old.1.1,h.cap⟩,?_⟩,?_⟩
  · intro p
    have row := h.old.2 p
    cases attached : x.attached p <;>
      simp [attached] at row <;>
      simp [renew,refresh,attached,row,h.live,Nat.max_eq_right h.advances]
  · intro p j diff
    simp [renew,refresh,diff]

def refreshOK (created now old next : Nat) (rows : List Nat) (fenced : Bool) :=
  !fenced && decide (created ≤ now ∧ now < old ∧ old ≤ next ∧
    Session.inRange created next) && rows.all (fun e => decide (e = old))

theorem sameTime (h : Coupled x) (started : x.session.created ≤ now)
    (live : now < x.session.expiry) :
    CanRenew x now x.session.expiry :=
  ⟨h,started,live,Nat.le_refl _,h.1.2⟩

theorem unchanged (h : CanRenew x now x.session.expiry) :
    renew x now x.session.expiry = x := by
  have same : refresh x.table x.owner now x.session.expiry = x.table := by
    funext p i
    by_cases hit : i = x.owner
    · subst i
      have row := h.old.2 p
      cases linked : x.attached p <;> simp [linked] at row <;>
        simp [refresh,row,h.live]
    · simp [refresh,hit]
  simp [renew,same]

theorem shorter (short : next < x.session.expiry) : ¬CanRenew x now next :=
  fun ok => Nat.not_lt_of_le ok.advances short

theorem accepted {rows : List Nat} (yes : refreshOK created now old next rows fenced = true) :
    fenced = false ∧ created ≤ now ∧ now < old ∧ old ≤ next ∧
    next ≤ created + Session.maxLifetime ∧ created + Session.maxLifetime < JournalFrame.maxSQL ∧
    (∀ e ∈ rows, now < e ∧ e ≤ next) := by
  simp only [refreshOK,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,List.all_eq_true] at yes
  obtain ⟨⟨no,start,live,mono,cap⟩,equal⟩ := yes
  exact ⟨no,start,live,mono,cap.2,(Session.fits cap).1,fun e h => (equal e h).symm ▸ ⟨live,mono⟩⟩

theorem sameRows {rows : List Nat} (ok : CanRenew x now next) (fence : fenced = false)
    (observed : ∀ e ∈ rows, ∃ p, x.table p x.owner = some e) :
    refreshOK x.session.created now x.session.expiry next rows fenced = true := by
  have cap : Session.inRange x.session.created next := ⟨ok.old.1.1,ok.cap⟩
  simp only [refreshOK,fence,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨trivial,ok.started,ok.live,ok.advances,cap⟩,?_⟩
  intro e h
  obtain ⟨p,row⟩ := observed e h
  rw [ok.old.2 p] at row
  split at row
  · exact (Option.some.inj row).symm
  · contradiction

theorem refusesExpired (expired : x.session.expiry ≤ now) : ¬CanRenew x now next :=
  fun ok => Nat.not_lt_of_ge expired ok.live

theorem refusesGap {p : P} (used : x.attached p = true)
    (missing : x.table p x.owner = none) : ¬CanRenew x now next := by
  intro ok
  have row := ok.old.2 p
  simp [missing,used] at row

inductive Renewals : Lifetime P → Lifetime P → Prop where
  | start {x} : Coupled x → Renewals x x
  | step {x y t e} : Renewals x y → CanRenew y t e → Renewals x (renew y t e)

theorem absoluteLimit (h : Renewals x y) :
    y.session.created = x.session.created ∧ Coupled y ∧ y.session.expiry ≤ x.session.created + Session.maxLifetime := by
  induction h with
  | start ready => exact ⟨rfl,ready,ready.1.2⟩
  | step _ ok ih =>
    refine ⟨ih.1,(renewAll ok).1,?_⟩
    rw [← ih.1]
    exact ok.cap

#print axioms admitted
#print axioms noStaleKey
#print axioms noOmission
#print axioms missingTree
#print axioms refreshed
#print axioms noRevival
#print axioms renewAll
#print axioms sameTime
#print axioms unchanged
#print axioms shorter
#print axioms accepted
#print axioms sameRows
#print axioms refusesExpired
#print axioms refusesGap
#print axioms absoluteLimit
end Wvn.UploadCommit
