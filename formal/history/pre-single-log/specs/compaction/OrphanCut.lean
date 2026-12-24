import DeleteScan
/- sharded MUT-GC-01. A read of the six projections in the final Write-Actor
   cut for this physical key. Pin sets include all retained entries until
   release. Session rows have deadlines. Plan rows never time out. -/
namespace Wvn.OrphanCut
open DeleteInventory Reaper

structure Cut where
  catalog : List String
  pending : List (String × Option Nat)
  landing : List String
  backups : List String
  holds : List String
  journal : List String
  deleting : List String

def deadlines (s : Cut) (p : String) : List (Option Nat) :=
  s.pending.filterMap fun row => if p = row.1 then some row.2 else none

def busy (s : Cut) (p : String) (now : Nat) :=
  (deadlines s p).any fun d => d.all (now < ·)

theorem owner {s : Cut} :
    busy s p now = true ↔ (p,none) ∈ s.pending ∨ ∃ t, (p,some t) ∈ s.pending ∧ now < t := by
  simp only [busy,deadlines,List.any_eq_true,List.mem_filterMap]
  constructor
  · rintro ⟨d,⟨⟨k,v⟩,hit,h⟩,live⟩
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    cases v with
    | none => exact .inl hit
    | some t => exact .inr ⟨t,hit,by simpa using live⟩
  · rintro (hit|⟨t,mem,lt⟩)
    · exact ⟨none,⟨_,hit,by simp⟩,rfl⟩
    · exact ⟨some t,⟨_,mem,by simp⟩,by simp [lt]⟩

def observe (s : Cut) (p : String) (now : Nat) : Seen :=
  ⟨decide (p ∈ s.catalog),busy s p now,decide (p ∈ s.landing),decide (p ∈ s.backups),
    decide (p ∈ s.holds),decide (p ∈ s.journal),decide (p ∈ s.deleting)⟩

def live (s : Cut) (p : String) (now : Nat) :=
  p ∈ s.catalog ∨ (p,none) ∈ s.pending ∨ (∃ t, (p,some t) ∈ s.pending ∧ now < t) ∨
    p ∈ s.landing ∨ p ∈ s.backups ∨ p ∈ s.holds ∨ p ∈ s.journal

def allow (s : Cut) (p : String) (stamp now : Nat) :=
  eligible (observe s p now) stamp now

theorem decision : allow s p stamp now = true ↔
    stamp + 86400000 < now ∧ now < JournalFrame.maxSQL ∧ ¬live s p now ∧ p ∉ s.deleting := by
  simp only [allow,DeleteInventory.exact,observe,live]
  have no : busy s p now = false ↔ ¬((p,none) ∈ s.pending ∨
      ∃ t, (p,some t) ∈ s.pending ∧ now < t) := by
    rw [← owner,Bool.not_eq_true]
  simp [no,and_assoc]

def record (s : Cut) (p : String) (stamp now : Nat) : Record where
  row := if p ∈ s.catalog then .active else .absent
  now := now
  modified := stamp
  verifiedBytes := True
  -- Any protected reader handle must be backed by the active catalog,
  -- a reservation or a retained root. This projection overapproximates
  -- all these handles. Expired staging reads cannot publish.
  handles := live s p now
  pendingExpiry i := (deadlines s p)[i]?.join
  planRow i := (deadlines s p)[i]? = some none
  disjoint i _ h e := by simp [e] at h
  landingPinned := p ∈ s.landing
  journalActive := p ∈ s.journal
  confirmed _ := False
  backups _ := if p ∈ s.backups then some (now+1) else none
  restoreHolds _ := p ∈ s.holds
  readers _ := False
  deleting := p ∈ s.deleting

theorem available (ds : List (Option Nat)) :
    ds.any (fun d => d.all (now < ·)) = false ↔
    noLive (fun i => ds[i]?.join) now ∧ ∀ i : Nat, ds[i]? ≠ some none := by
  rw [List.any_eq_false]
  constructor
  · intro h
    constructor
    · intro i t has
      change ds[i]?.join = some t at has
      cases eq : ds[i]? with
      | none => simp [eq] at has
      | some d =>
        obtain rfl : d = some t := by simpa [eq] using has
        exact (by simpa using h _ (List.mem_of_getElem? eq))
    · intro i bad
      have := h _ (List.mem_of_getElem? bad)
      contradiction
  · rintro ⟨lapsed,noplan⟩ d hit
    obtain ⟨i,eq⟩ := List.mem_iff_getElem?.mp hit
    cases d with
    | none => exact False.elim (noplan _ eq)
    | some t =>
      have bound := lapsed i t (by simp [eq])
      simpa using bound

theorem projection (s : Cut) (p : String) (stamp now : Nat) :
    Projection (record s p stamp now) (observe s p now) := by
  constructor
  · simp [record,observe]
  · exact available _
  · simp [record,observe]
  · by_cases h : p ∈ s.backups <;> simp [record,observe,noLive,h]
  · simp [record,observe]
  · simp [record,observe]
  · simp [record,observe]

theorem reserve (ok : allow s p stamp now = true) :
    let r := record s p stamp now
    ¬(cell r).active ∧ ¬(cell r).held ∧ (∀ i, ¬(cell r).pending i) ∧
      Physical.Move (cell r) {cell r with deleting := True} :=
  protects (projection s p stamp now) (decision.mp ok).2.2.1 ok

def authorize (disk : Bool) (s : Cut) (p : String) (stamp now : Nat)
    (x : DeleteScan.Object) : Option Attempt := do
  let a ← DeleteScan.origin disk x
  guard (p = a.physical ∧ stamp = a.modified ∧ now = a.now ∧ allow s p stamp now = true)
  return a

theorem recorded (ok : authorize disk s p stamp now x = some a) :
    x.path = DeleteScan.address disk false a ∧ ProtocolCbor.Canonical x.bytes a.intent ∧
    p = a.physical ∧ stamp = a.modified ∧ now = a.now ∧
    stamp + 86400000 < now ∧ now < JournalFrame.maxSQL ∧ ¬live s p now ∧ p ∉ s.deleting := by
  simp [authorize,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨yes,rfl,rfl,rfl,good⟩ := ok
  exact ⟨(DeleteScan.provenance yes).1,(DeleteScan.provenance yes).2.1,rfl,rfl,rfl,decision.mp good⟩

#print axioms owner
#print axioms decision
#print axioms available
#print axioms projection
#print axioms reserve
#print axioms recorded
end Wvn.OrphanCut
