import ArchiveLedger
import DeleteLedger
/- PS-MUT-GC-01. The inventory includes affected pack incarnations
   retired before the redaction, global checkpoints at or before the
   cut, and every cache key in the affected Repository. Unregistered
   staging orphans remain the separate OrphanReaper obligation. -/
namespace Wvn.PurgeScope
open ArchiveDirectory (Listing)
open ArchiveLedger (State Delta directory)
open SequenceWire (Digest)
open DeleteRecords (Target)
open LogReplay (replay)

structure Cut where
  repo : String
  ordinal : Nat
  packs : List String

def affected (post : State) (d : Delta) : List String :=
  let earlier := post.retired.filter (fun row =>
    row.entries.any (fun member => decide (member.1 ∈ d.redact)))
  (earlier ++ d.removed).map Listing.address

def includes (c : Cut) : Target → Bool
  | .pack k => decide (k.repo = c.repo ∧ DeleteAuthority.physical k ∈ c.packs)
  | .checkpoint n => decide (n ≤ c.ordinal)
  | .cache r _ => decide (r = c.repo)

def work (c : Cut) (frozen : List Target) := frozen.filter (includes c)

theorem historical (ok : ArchiveLedger.step s delta = some t)
    (earlier : x ∈ directory s) (copy : (d,k) ∈ x.entries) (erase : d ∈ delta.redact) :
    x ∈ t.retired ∧ x.address ∈ affected t delta := by
  have known := (ArchiveLedger.inventory ok).mpr (Or.inl earlier)
  obtain ⟨eq,_,_,proof,_⟩ := ArchiveLedger.commit ok
  have tomb : d ∈ t.current.erased := by rw [eq]; exact List.mem_append_right _ erase
  have gone : x ∉ t.current.live := fun still =>
    HistoricalLookup.absent proof.2 (d := d) (k := k) ⟨x,still,copy⟩ tomb
  have retired := (List.mem_append.mp known).resolve_left gone
  have needed : x.entries.any (fun e => decide (e.1 ∈ delta.redact)) = true :=
    List.any_eq_true.mpr ⟨(d,k),copy,decide_eq_true erase⟩
  exact ⟨retired,List.mem_map_of_mem (List.mem_append_left _ (List.mem_filter.mpr ⟨retired,needed⟩))⟩

theorem repeated (good : ArchiveLedger.sound a)
    (past : replay ArchiveLedger.step a ds = some s) (ok : ArchiveLedger.step s delta = some t)
    (original : x ∈ a.current.live) (copy : (d,k) ∈ x.entries) (erase : d ∈ delta.redact) :
    x.address ∈ affected t delta := by
  have seen := (ArchiveLedger.arbitrary good past).2.1 x (List.mem_append_left _ original)
  exact (historical ok seen copy erase).2

theorem current (ok : ArchiveLedger.step s delta = some t)
    (m : x ∈ delta.removed) : x ∈ t.retired ∧ x.address ∈ affected t delta := by
  rw [(ArchiveLedger.commit ok).1]
  exact ⟨List.mem_append_right _ m,List.mem_map_of_mem (List.mem_append_right _ m)⟩

theorem inventory : key ∈ work c scan ↔ key ∈ scan ∧ includes c key = true :=
  List.mem_filter

theorem oldDb : Target.checkpoint n ∈ work c scan ↔ .checkpoint n ∈ scan ∧ n ≤ c.ordinal := by
  simp [work,includes]

theorem onDisk : Target.cache r key ∈ work c scan ↔ .cache r key ∈ scan ∧ r = c.repo := by
  simp [work,includes]

theorem pack : Target.pack k ∈ work c scan ↔ .pack k ∈ scan ∧
    k.repo = c.repo ∧ DeleteAuthority.physical k ∈ c.packs := by simp [work,includes]

#print axioms historical
#print axioms repeated
#print axioms current
#print axioms inventory
#print axioms oldDb
#print axioms onDisk
#print axioms pack

end Wvn.PurgeScope
