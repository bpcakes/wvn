import PackWire
import DeleteLedger
import Reaper
/- sharded MUT-GC-01 and sharded WIRE-DEL-01. A scan is complete only for a
   writer using its own namespace. Work with literal object key segments,
   independent of either provider's host path representation. -/
namespace Wvn.DeleteInventory
open WireCbor Reaper

structure Attempt where
  repo : String
  kind : Nat
  digest : String
  incarnation : String
  attempt : String
  modified : Nat
  now : Nat

def Attempt.physical (a : Attempt) := PackWire.key a.repo a.kind a.digest a.incarnation

def Attempt.intent (a : Attempt) : Data := .array [.nat 1,.text a.physical,.text a.repo,
  .text a.incarnation,.text a.attempt,.nat a.modified,.nat a.now]

def parse (raw : ByteArray) : Option Attempt := do
  let v ← ProtocolCbor.read raw
  guard (PackWire.intent v = true)
  let .array [.nat 1,.text p,.text r,.text i,.text a,.nat old,.nat now] := v | none
  let k := if (PackWire.parts p r 1).isSome then 1 else 2
  let (d,inc) ← PackWire.parts p r k
  guard (inc = i)
  return ⟨r,k,d,inc,a,old,now⟩

theorem canonical (ok : parse raw = some x) :
    ProtocolCbor.Canonical raw x.intent ∧ PackWire.intent x.intent = true ∧
    (x.kind = 1 ∨ x.kind = 2) := by
  unfold parse at ok
  obtain ⟨obj,read,h⟩ := Option.bind_eq_some_iff.mp ok
  by_cases good : PackWire.intent obj = true
  · simp only [guard,if_pos good,bind,pure,Option.bind_some] at h
    split at h
    · rename_i p r i a old now
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨d,k⟩,valid,tail⟩ := h
      simp at tail
      obtain ⟨rfl,rfl⟩ := tail
      have key := (PackWire.binds valid).1
      refine ⟨?_,?_,by simp; exact (Classical.em _).symm⟩
      · apply ProtocolCbor.exact.mp
        simpa only [Attempt.intent,Attempt.physical,← key] using read
      · simpa only [Attempt.intent,Attempt.physical,← key] using good
    · contradiction
  · simp [guard,good,failure] at h

def journal (a : Attempt) :=
  ["authority","deletes",a.repo,PackWire.dir a.kind,a.incarnation,a.attempt ++ ".intent.cbor"]

def legacy (a : Attempt) :=
  ["authority","deletes","packs",a.repo,PackWire.dir a.kind,
    a.digest ++ "-" ++ a.incarnation ++ PackWire.ext a.kind,a.attempt ++ ".cbor"]

def doneKey (a : Attempt) :=
  ["authority","deletes",a.repo,PackWire.dir a.kind,a.incarnation,a.attempt ++ ".done.cbor"]

theorem differentKeys (a b : Attempt) : legacy a ≠ journal b := by
  intro eq
  have wrong := congrArg List.length eq
  simp [journal,legacy] at wrong

theorem distinctRecords (a : Attempt) : journal a ≠ doneKey a := by
  simp [journal,doneKey]
  intro eq
  have h := List.append_cancel_left
    (show a.attempt.toList ++ ".intent.cbor".toList =
      a.attempt.toList ++ ".done.cbor".toList from congrArg String.toList eq)
  revert h
  decide

theorem injective (a b : Attempt) (eq : journal a = journal b) :
    a.repo = b.repo ∧ PackWire.dir a.kind = PackWire.dir b.kind ∧
    a.incarnation = b.incarnation ∧ a.attempt = b.attempt := by
  simp [journal] at eq
  refine ⟨eq.1,eq.2.1,eq.2.2.1,?_⟩
  have same := List.append_cancel_right
    (show a.attempt.toList ++ ".intent.cbor".toList =
      b.attempt.toList ++ ".intent.cbor".toList from congrArg String.toList eq.2.2.2)
  exact String.ext same

def fence (has : List String → Prop) (a : Attempt) := has (journal a) ∧ ¬has (doneKey a)

theorem undiscovered (a : Attempt) :
    let justOne := fun k => k = legacy a
    justOne (legacy a) ∧ ¬fence justOne a := by
  exact ⟨rfl,fun found => differentKeys a a found.1.symm⟩

-- Progress past an unacknowledged transmission cannot authorize reuse.
theorem delayed {s t : DeleteLedger.Ledger} (history : DeleteLedger.Trace DeleteLedger.empty s)
    (later : DeleteLedger.Trace s t) (quiesced : ∀ i, t.sent i → s.sent i)
    (record : has (journal a) ↔ i < s.next) (completion : has (doneKey a) ↔ s.closed i)
    (sent : t.sent i) (lost : ¬t.closed i) : fence has a := by
  have h := DeleteLedger.scan history later (fun _ => False) quiesced sent lost
  rcases h with no | ⟨logged,openAttempt⟩
  · contradiction
  · exact ⟨record.mpr logged,fun done => openAttempt (completion.mp done)⟩

structure Seen where
  segment : Bool
  pending : Bool
  landing : Bool
  backup : Bool
  restoreHold : Bool
  journalActive : Bool
  deleting : Bool

def clear (v : Seen) :=
  !v.segment && !v.pending && !v.landing && !v.backup && !v.restoreHold && !v.journalActive && !v.deleting

def eligible (seen : Seen) (stamp now : Nat) :=
  PackWire.oldEnough stamp now && clear seen

theorem exact : eligible a stamp now = true ↔
    stamp + 86400000 < now ∧ now < JournalFrame.maxSQL ∧
    a.segment = false ∧ a.pending = false ∧ a.landing = false ∧
    a.backup = false ∧ a.restoreHold = false ∧ a.journalActive = false ∧ a.deleting = false := by
  simp [eligible,PackWire.strictAge,clear,and_assoc]

structure Projection (r : Record) (v : Seen) : Prop where
  catalog : v.segment = false ↔ r.row = .absent
  owners : v.pending = false ↔ noLive r.pendingExpiry r.now ∧ ∀ i, ¬r.planRow i
  landing : v.landing = false ↔ ¬r.landingPinned
  backup : v.backup = false ↔ noLive r.backups r.now
  held : v.restoreHold = false ↔ ∀ b, ¬r.restoreHolds b
  active : v.journalActive = false ↔ ¬r.journalActive
  deleting : v.deleting = false ↔ ¬r.deleting

theorem agrees (rows : Projection r v) (drained : ¬r.handles) :
    eligible v r.modified r.now = true ↔ Online r ∧ r.now < JournalFrame.maxSQL := by
  rw [exact,rows.catalog,rows.owners,rows.landing,rows.backup,rows.held,rows.active,rows.deleting]
  constructor
  · rintro ⟨age,cap,row,⟨pending,plan⟩,landing,backup,held,active,idle⟩
    exact ⟨⟨⟨.inl ⟨row,age⟩,idle,drained,pending,backup,held,plan,landing,active⟩,row⟩,cap⟩
  · rintro ⟨⟨ok,row⟩,cap⟩
    exact ⟨(ageBoundary row).mp ok.selected,cap,row,⟨ok.free,ok.noPlan⟩,ok.noLanding,ok.released,
      ok.unheld,ok.noJournal,ok.idle⟩

theorem protects (rows : Projection r v) (drained : ¬r.handles)
    (auth : eligible v r.modified r.now = true) :
    ¬(cell r).active ∧ ¬(cell r).held ∧ (∀ i, ¬(cell r).pending i) ∧
    Physical.Move (cell r) {cell r with deleting := True} :=
  (onlineOrphan ((agrees rows drained).mp auth).1).2

#print axioms canonical
#print axioms differentKeys
#print axioms distinctRecords
#print axioms injective
#print axioms undiscovered
#print axioms delayed
#print axioms exact
#print axioms agrees
#print axioms protects
end Wvn.DeleteInventory
