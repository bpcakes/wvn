import QueueProjection
import PublicationState

/- PS-WIRE-LOG-03/05. Local changes to an existing admission. A writer
   publication advances the expected Revision in place. The writer
   origin and its provenance are checked on the actual kind 6 record. -/
namespace Wvn.QueueAuthority
open QueueProjection
open WireCbor (Data)
open SequenceWire (Digest)

inductive Why
  | withdraw | evict | abandon | clear | publish
  deriving DecidableEq, BEq

structure Exit where
  repo : String
  branch : Option String
  change : String
  why : Why
  automatic : Bool
  number : Option Nat
  advanced : Option Digest
  deriving DecidableEq

def readExit (b : ByteArray) : Option Exit := do
  let .array [.text r,.nat tag,.array fields] ← read b | none
  let auth ← fields.getLast?
  let auto := match auth with
    | .array [.nat 2,.array []] => true
    | _ => false
  match tag,fields with
  | 16,.array [.nat 1,.array [.text br,.text c]]::_ =>
    return ⟨r,some br,c,.withdraw,auto,none,none⟩
  | 16,.array [.nat 2,.array [.text br,.text c,.nat q,_]]::_ =>
    return ⟨r,some br,c,.evict,auto,some q,none⟩
  | 11,.text c::.nat 1::_ => return ⟨r,none,c,.abandon,auto,none,none⟩
  | 11,.text c::.nat 2::_ => return ⟨r,none,c,.clear,auto,none,none⟩
  | 10,.text c::id::_ =>
    let d ← Digest.read id
    return ⟨r,none,c,.publish,auto,none,if auto then some d else none⟩
  | _,_ => none

def targets (x : Row) (e : Exit) :=
  x.repo == e.repo && x.change == e.change && e.branch.all (· == x.branch)

def permits (q : List Row) (e : Exit) : Bool :=
  let hit := q.find? (fun x => targets x e)
  match e.why with
  | .withdraw => !e.automatic && hit.isSome
  | .evict => hit.any (fun x => e.number == some x.number)
  | .abandon | .clear => !e.automatic
  | .publish => e.automatic == e.advanced.isSome

def transform (es : List Exit) (x : Row) : Option Row :=
  match es.find? (targets x) with
  | none => some x
  | some e => e.advanced.map fun d => {x with expected := d}

theorem permission (ok : permits q e = true) (w : e.why = .withdraw) :
    e.automatic = false ∧ ∃ x ∈ q, targets x e = true := by
  simp [permits,w] at ok
  exact ok

theorem untouched (miss : ∀ e ∈ es, targets x e = false) : transform es x = some x := by
  simp [transform,List.find?_eq_none.mpr (by simpa using miss : ∀ e ∈ es, ¬ targets x e = true)]

theorem updated (hit : es.find? (targets x) = some e) (advance : e.advanced = some rev) :
    transform es x = some {x with expected := rev} := by
  simp [transform,hit,advance]

theorem removed (hit : es.find? (targets x) = some e) (drop : e.advanced = none) :
    transform es x = none := by simp [transform,hit,drop]

structure Status where
  code : Nat
  landed : List Digest
  queued : Bool  -- observed before removal
  heads : List Digest
  cleared : Option Nat
  approvals : List (Nat × Digest)

def live (s : Status) :=
  s.approvals.any fun a => decide (s.heads = [a.2]) && s.cleared.all (· < a.1)

def done (s : Status) :=
  s.heads.any fun rev => decide (rev ∈ s.landed)

theorem anyHead :
    done s = true ↔ ∃ rev ∈ s.heads, rev ∈ s.landed := by simp [done]

theorem followup (single : s.heads = [rev]) (newHead : rev ∉ s.landed) :
    done s = false := by
  simp [done,single,newHead]

theorem mixed {s : Status} (h : rev ∈ s.heads) (landed : rev ∈ s.landed) :
    done {s with heads := before ++ s.heads ++ after} = true := by
  exact anyHead.mpr ⟨rev,by simp [h],landed⟩

def restore (s : Status) : Nat :=
  if done s then 5 else if s.code = 7 then 7
  else if s.heads.length > 1 then 2 else if s.heads.length = 0 then 0 else if live s then 3 else 1

-- An admitted Change has at most one active row across all branches.
-- Withdrawal consumes it. Only a writer publication advancing the row
-- can keep a previously queued Change in status 4.
inductive Recovery | withdraw | evict | abandon | clear

def status (s : Status) : Recovery → Option Nat
  | .withdraw => some (restore s)
  | .evict => some (if done s then 5 else 6)
  | .abandon => if done s then none else some 7
  | .clear => if done s || s.code == 7 then none else
      some (restore {s with queued := false, approvals := []})

def published (offer : PublicationState.Offer) (advanced : Bool) :=
  if advanced then 4 else PublicationState.status offer

theorem publication (ok : PublicationState.admit v offer = true) :
    published offer true = 4 ∧
    (published offer false = 2 ↔ 1 < offer.next.length) ∧
    (offer.next.length = 1 → published offer false = offer.status ∧ offer.status < 2) :=
  ⟨rfl,(PublicationState.statusDerived ok).2⟩

theorem cleared (ok : status s .clear = some k) :
    done s = false ∧ s.code ≠ 7 ∧
    k = (if 1 < s.heads.length then 2 else if s.heads.length = 0 then 0 else 1) := by
  simp [status] at ok
  obtain ⟨⟨a,b⟩,rfl⟩ := ok
  simp [restore,show done {s with queued := false, approvals := []} = false from a,
    a,b,live]

theorem finality (h : done s = true) :
    status s .withdraw = some 5 ∧ status s .evict = some 5 ∧
    status s .abandon = none ∧ status s .clear = none := by
  simp [status,restore,h]

theorem withdrawalComplete (s : Status) : status s .withdraw ≠ some 4 := by
  simp only [status,restore]
  repeat' first | decide | split

theorem evidence (ok : restore s = 3) :
    s.heads.length = 1 ∧ ∃ a ∈ s.approvals, s.heads = [a.2] ∧ ∀ k ∈ s.cleared, k < a.1 := by
  unfold restore at ok
  repeat' first | contradiction | split at ok
  rename_i h
  exact ⟨by omega,by cases hc : s.cleared <;> simpa [live,hc] using h⟩

#print axioms permission
#print axioms untouched
#print axioms updated
#print axioms removed
#print axioms anyHead
#print axioms followup
#print axioms mixed
#print axioms publication
#print axioms cleared
#print axioms finality
#print axioms withdrawalComplete
#print axioms evidence
end Wvn.QueueAuthority
