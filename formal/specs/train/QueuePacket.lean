import QueueCut
import ScopeDisclosure
import RevisionBasis

/- PS-WIRE-JF-01 and PS-PROJ-06/08. Read actual disclosed LogEntries.
   The bundle observer reads only local commands. The media resolver is queried
   only for the published RevisionHeader of a disclosed tag 10. -/
namespace Wvn.QueuePacket
open QueueCut (Block State scope view)
open WireCbor (Data)
open SequenceWire (Digest)
open EntryMerkle (Item Hash)
open BundleScope (visible)
open ScopeDisclosure (Cell reveal)

abbrev Fetch := Digest → Nat → Option ByteArray
def empty : Block := ⟨[],[],[]⟩
def append (x y : Block) : Block :=
  ⟨x.exits ++ y.exits,x.fresh ++ y.fresh,x.landed ++ y.landed⟩

def oneExit (bytes : ByteArray) : Option Block := do
  return ⟨[← QueueAuthority.readExit bytes],[],[]⟩

def action (h : Hash) (fetch : Fetch) (e : Data) : Option Block := do
  let k ← LogSchemas.inspect e
  if k == 17 then
    let win ← LandingGroup.unpack e
    return ⟨[],[],QueueCohort.positions [win]⟩
  if k != 10 && k != 11 && k != 16 then return empty
  let raw ← JournalCbor.encodeAt 32 e
  match e with
  | .array [.text repo,.nat 10,.array (.text change::id::_)] =>
    let rev ← Digest.read id
    let header ← RevisionBasis.fetch h rev (← fetch rev 6)
    guard (header.repo = repo ∧ header.change = change)
    let exit ← QueueAuthority.readExit raw
    guard (!exit.automatic || header.origin == 3 || header.origin == 5)
    return ⟨[exit],[],[]⟩
  | .array [_,.nat 11,.array (_::.nat 0::_)] => return empty
  | .array [_,.nat 16,.array (.array [.nat 0,_]::_)] =>
    return ⟨[],[← QueueProjection.enqueued raw],[]⟩
  | _ => oneExit raw

def belongs (owner : Option String) (b : Block) :=
  b.exits.all (fun e => some e.repo == owner) &&
  b.fresh.all (fun e => some e.repo == owner) &&
  b.landed.all (fun e => some e.repo == owner)

def read (h : Hash) (fetch : Fetch) (e : Item) : Option Block := do
  let b ← action h fetch e.body
  guard (belongs e.scope b)
  return b

def collect (h : Hash) (fetch : Fetch) : List Item → Option Block
  | [] => some empty
  | e::es => do return append (← read h fetch e) (← collect h fetch es)

theorem identity : append empty b = b := by rfl

theorem distribute : scope r (append a b) = append (scope r a) (scope r b) := by
  simp [scope,append,QueueProjection.localRows,QueueLanding.visible,List.filter_append]

theorem restricted {α : Type} {name : α → String} {xs : List α}
    (own : xs.all (fun e => some (name e) == owner) = true) :
    xs.filter (fun e => name e == r) =
      if owner = none ∨ owner = some r then xs else [] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at own
    obtain ⟨rfl,rest⟩ := own
    specialize ih rest
    by_cases same : name x = r <;> simp [same,ih]

theorem contribution (ok : read h fetch e = some b) :
    scope r b = if visible (some r) e then b else empty := by
  simp [read,guard,Option.bind_eq_some_iff] at ok
  have bound : belongs e.scope b = true := ok.2
  simp only [belongs,Bool.and_eq_true] at bound
  obtain ⟨⟨a,c⟩,d⟩ := bound
  have l := restricted (r := r) (name := fun x : QueueAuthority.Exit => x.repo) a
  have m := restricted (r := r) (name := QueueProjection.Row.repo) c
  have n := restricted (r := r) (name := QueueCohort.Position.repo) d
  simp only [scope,QueueProjection.localRows,QueueLanding.visible,l,m,n,visible,decide_eq_true_eq]
  by_cases same : e.scope = none ∨ e.scope = some r <;> simp [same,empty]

theorem selection (ok : collect h fetch es = some b) :
    collect h fetch (es.filter (visible (some r))) = some (scope r b) := by
  induction es generalizing b with
  | nil =>
    simp [collect] at ok
    subst b
    rfl
  | cons e es ih =>
    simp [collect,Option.bind_eq_some_iff] at ok
    obtain ⟨p,one,q,many,rfl⟩ := ok
    rw [distribute,contribution one]
    by_cases yes : visible (some r) e = true
    · simp [yes,collect,one,ih many]
    · simp [yes,identity,ih many]

-- Bound is the external commitment contract on the authenticated
-- ordered slots. No assumption about queue observations occurs in it.
theorem packet (bound : ScopeDisclosure.Bound h c a n es ss)
    (accepted : ScopeDisclosure.cells h c a (some r) n ss = some ns)
    (ok : collect h fetch es = some b) :
    collect h fetch (ss.filterMap reveal) = some (scope r b) := by
  rw [ScopeDisclosure.exactProjection bound accepted]
  exact selection ok

theorem nextView (bound : ScopeDisclosure.Bound h c a n es ss)
    (accepted : ScopeDisclosure.cells h c a (some r) n ss = some ns)
    (parsed : collect h fetch es = some b)
    (step : QueueCut.replay h s [b] = some t) :
    (collect h fetch (ss.filterMap reveal)).map (QueueCut.filtered (view r s)) =
      some (view r t) := by
  rw [packet bound accepted parsed]
  simpa using congrArg some (QueueCut.observation (r := r) step)

#print axioms identity
#print axioms distribute
#print axioms restricted
#print axioms contribution
#print axioms selection
#print axioms packet
#print axioms nextView

end Wvn.QueuePacket
