import TraceSpec
import FrameWire
/- sharded PROJ-00. Decode the positional event, verify commitments against
   the same two projections, and compute the outbox delta from endpoints.
   Which transition occurred still requires the selected machine. -/
namespace Wvn.KernelTraceWire
open WireCbor WireFields TraceSpec

def reasons : List Reason :=
  [.cacheHit,.telemetryFlush,.idleHeartbeat,.readOnlyQuery,.ignoredNoOpInput]

def kind : Data → Option (Tag String)
  | .array [.nat 0,.text tag] => if identifier true tag then some (.action tag) else none
  | .array [.nat 1,.nat why] => Tag.stutter <$> reasons[why]?
  | _ => none

theorem reasonRange : (kind (.array [.nat 1,.nat n])).isSome = true ↔ n < 5 := by
  simp [kind,reasons]

theorem allReasons (r : Reason) :
    ∃ n, kind (.array [.nat 1,.nat n]) = some (.stutter r) := by
  cases r
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

structure Record where
  generation : Nat
  shard : FrameWire.Shard
  ordinal : Nat
  sampled : Nat
  machine : String
  event : Event ByteArray String
  preDigest : ByteArray
  postDigest : ByteArray
  delta : Nat

def parse (raw : ByteArray) : Option Record := do
  let .array [.nat 1,.nat g,shard,.nat n,.nat now,.text machine,tag,.bytes h,.bytes j,
       pre,post,.nat count] ← ProtocolCbor.read raw | none
  guard (positive g && bounded n && bounded now && identifier true machine)
  guard (h.size = 32 ∧ j.size = 32 ∧ count < 2^32)
  return ⟨g,← FrameWire.readShard shard,n,now,machine,
    ⟨← encodeAt 15 pre,← kind tag,← encodeAt 15 post⟩,h,j,count⟩

def exactKind (v : Event ByteArray String) : Bool :=
  match v.tag with
  | .action _ => decide (v.before ≠ v.after)
  | .stutter _ => decide (v.before = v.after)

theorem action (a b : ByteArray) (k : String) :
    exactKind ⟨a,.action k,b⟩ = true ↔ a ≠ b := by simp [exactKind]

theorem stutter (a b : ByteArray) (r : Reason) :
    exactKind ⟨a,.stutter r,b⟩ = true ↔ a = b := by simp [exactKind]

def commitments (h : ByteArray → ByteArray) (r : Record) :=
  decide (h (preimage .traceState r.event.before) = r.preDigest ∧
          h (preimage .traceState r.event.after) = r.postDigest)

-- Emission is an observation of two endpoints. A lineage reset pays
-- zero events and replaces the baseline, irrespective of snapshot length.
structure Cut where
  generation : Nat
  outbox : List Nat

def batch (a b : Cut) (reset : Bool) : Option (List Nat) :=
  if reset then
    if a.generation < b.generation then some [] else none
  else if a.generation = b.generation ∧ a.outbox <+: b.outbox then
    some (b.outbox.drop a.outbox.length)
  else none

theorem append (a : Cut) (xs : List Nat) :
    batch a ⟨a.generation,a.outbox ++ xs⟩ false = some xs := by
  simp [batch]

theorem recover (later : a.generation < b.generation) :
    batch a b true = some [] ∧ batch a b false = none := by
  simp [batch,later,Nat.ne_of_lt later]

theorem noRollback (ok : batch a b reset = some xs) :
    a.generation ≤ b.generation ∧ (reset = true ↔ a.generation < b.generation) := by
  cases reset <;> simp only [batch] at ok <;> split at ok <;> simp_all <;> omega

theorem preserves (ok : batch a b false = some xs) :
    a.generation = b.generation ∧ b.outbox = a.outbox ++ xs := by
  simp [batch] at ok
  obtain ⟨⟨same,⟨suffix,eq⟩⟩,len⟩ := ok
  simp [same,← eq] at len ⊢
  exact len

theorem compose (ab : batch a b false = some xs) (bc : batch b c false = some ys) :
    batch a c false = some (xs ++ ys) := by
  have left := preserves ab
  have right := preserves bc
  have next : c = ⟨a.generation,a.outbox ++ (xs ++ ys)⟩ := by
    cases c
    simp_all
  rw [next,append]

theorem restart (later : a.generation < b.generation) (xs : List Nat) :
    batch a b true = some [] ∧
    batch b ⟨b.generation,b.outbox ++ xs⟩ false = some xs := ⟨(recover later).1,append b xs⟩

def isReset (tag : Tag String) : Bool :=
  match tag with
  | .action label => decide (label = "RestoreLineageReset")
  | .stutter _ => false

def matchesCuts (a b : Cut) (r : Record) :=
  positive a.generation && positive b.generation && decide (r.generation = b.generation) &&
    (batch a b (isReset r.event.tag)).any (fun xs => decide (xs.length = r.delta))

theorem accounted (yes : matchesCuts a b r = true) :
    r.generation = b.generation ∧
    ∃ xs, batch a b (isReset r.event.tag) = some xs ∧ xs.length = r.delta := by
  simp only [matchesCuts,Bool.and_eq_true,decide_eq_true_eq] at yes
  refine ⟨yes.1.2,?_⟩
  cases hit : batch a b (isReset r.event.tag) <;> simp_all

theorem advances (yes : matchesCuts a b r = true) :
    (isReset r.event.tag = true ↔ a.generation < r.generation) := by
  obtain ⟨gen,_,ok,_⟩ := accounted yes
  rw [gen]
  exact (noRollback ok).2

theorem emittedOnce (yes : matchesCuts a b r = true) (ordinary : isReset r.event.tag = false) :
    b.outbox = a.outbox ++ b.outbox.drop a.outbox.length ∧
    b.outbox.length = a.outbox.length + r.delta := by
  obtain ⟨_,xs,ok,h⟩ := accounted yes
  rw [ordinary] at ok
  simp [(preserves ok).2,h]

theorem resetEmpty (yes : matchesCuts a b r = true) (reset : isReset r.event.tag = true) :
    r.delta = 0 := by
  obtain ⟨gen,xs,ok,h⟩ := accounted yes
  have later := (advances yes).mp reset
  rw [gen] at later
  rw [reset,(recover later).1] at ok
  simp [← h,← Option.some.inj ok]

-- A projection of just the state need not determine the mutation
-- count. Two append-only histories can end at the same outbox.
theorem endpoints : ∃ a b c, batch a c false = some [1,2] ∧ batch b c false = some [2] :=
  ⟨⟨1,[]⟩,⟨1,[1]⟩,⟨1,[1,2]⟩,by decide,by decide⟩

def audit (h : ByteArray → ByteArray) (a b : Cut) (raw : ByteArray) : Option (List Bool) := do
  let r ← parse raw
  return [exactKind r.event,commitments h r,matchesCuts a b r]

#print axioms reasonRange
#print axioms allReasons
#print axioms action
#print axioms stutter
#print axioms append
#print axioms recover
#print axioms noRollback
#print axioms preserves
#print axioms compose
#print axioms restart
#print axioms accounted
#print axioms advances
#print axioms emittedOnce
#print axioms resetEmpty
#print axioms endpoints
end Wvn.KernelTraceWire
