import RestackTrees
import InventoryFold
import CheckHistory

/- PS-CORE-05, PS-WIRE-LOG-05. Records come from admitted frame slots.
   The original role and its historical .widx membership are established
   by HistoricalLookup. Even a later tombstone does not exempt another
   missing member, a malformed file, or an erasure at the decision cut. -/
namespace Wvn.RevertEvidence
open SequenceWire (Digest)
open WireCbor (Data)
open TextLines (Raw)
open EvidenceClosure (Reader)

structure Cut where
  ordinal : Nat
  erasures : List (Digest × Nat)

def event (r : String) : Data → Option (Digest × Nat)
  | .array [.text repo,d,.nat n] => do
    guard (repo = r)
    return (← Digest.read d,n)
  | _ => none

def atCut (repo : String) (n : Nat) (bs : CheckHistory.History) : Option Cut := do
  let deltas ← bs.mapM fun b => InventoryFold.delta b.head.ordinal b.slots
  return ⟨n,(deltas.flatMap InventoryFold.RowsAt.tombs).filterMap (event repo)⟩

def times (c : Cut) (d : Digest) :=
  (c.erasures.filter fun x => decide (x.1 = d)).map Prod.snd

theorem onLog : n ∈ times c d ↔ (d,n) ∈ c.erasures := by simp [times]

theorem localEvent (hit : event repo v = some pair) :
    ∃ raw, v = .array [.text repo,raw,.nat pair.2] ∧ Digest.read raw = some pair.1 := by
  unfold event at hit
  split at hit
  · simp [guard,Option.bind_eq_some_iff] at hit
    obtain ⟨eq,d,read,rfl⟩ := hit
    subst eq
    exact ⟨_,rfl,read⟩
  · contradiction

theorem mappedSource {xs : List α} {f : α → Option β} (ok : xs.mapM f = some ys) (m : y ∈ ys) :
    ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => cases (show [] = ys from Option.some.inj ok); simp at m
  | cons a xs ih =>
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨v,h,vs,rest,rfl⟩ := ok
    rcases List.mem_cons.mp m with eq|hit
    · exact ⟨a,List.mem_cons_self,by rw [eq,h]⟩
    · obtain ⟨b,i,yes⟩ := ih rest hit
      exact ⟨b,List.mem_cons_of_mem _ i,yes⟩

theorem fromInventory (ok : atCut repo n blocks = some c) (erased : i ∈ times c d) :
    c.ordinal = n ∧ ∃ b ∈ blocks, ∃ delta raw,
      InventoryFold.delta b.head.ordinal b.slots = some delta ∧
      Data.array [.text repo,raw,.nat i] ∈ delta.tombs ∧ Digest.read raw = some d := by
  simp [atCut,Option.bind_eq_some_iff] at ok
  obtain ⟨ds,mapped,rfl⟩ := ok
  obtain ⟨v,inDeltas,hit⟩ := List.mem_filterMap.mp (onLog.mp erased)
  obtain ⟨part,member,row⟩ := List.mem_flatMap.mp inDeltas
  obtain ⟨raw,rfl,key⟩ := localEvent hit
  obtain ⟨b,source,checked⟩ := mappedSource mapped member
  exact ⟨rfl,b,source,part,raw,checked,row,key⟩

-- A result of some false requires an opened payload. Some true requires
-- a later erasure. None refuses both a missing payload and a missing proof.
def disposition (n : Nat) (ts : List Nat) (removed available : Bool) : Option Bool :=
  if ts.isEmpty then if !removed && available then some false else none
  else if removed && !available && ts.all (n < ·) then some true else none

theorem present : disposition n ts removed available = some false ↔
    ts = [] ∧ removed = false ∧ available = true := by
  cases ts <;> simp [disposition]

theorem later : disposition n ts removed available = some true ↔
    ts ≠ [] ∧ removed = true ∧ available = false ∧ ∀ i ∈ ts, n < i := by
  cases ts <;> simp [disposition,and_assoc]

theorem atOrBefore (m : k ∈ ts) (early : k ≤ n) :
    disposition n ts removed available = none := by
  have ne : ts ≠ [] := by rintro rfl; contradiction
  have bad : ts.all (n < ·) = false := by
    exact Bool.eq_false_iff.mpr fun ok => Nat.not_lt_of_le early
      (of_decide_eq_true (List.all_eq_true.mp ok k m))
  simp [disposition,ne,bad]

def observe (c : Cut) (r : Reader) (v : Option Data) : Option (Option Raw) := do
  let some (.array [.nat 0,.array [b,t,.flag false,.flag _,.nat n]]) := v | none
  let d ← Digest.read b
  guard (Digest.read t = some d ∧ n ≤ 262144)
  let data := (RestackTrees.content r v).map Prod.snd
  let _ ← disposition c.ordinal (times c d) (decide (d ∈ r.removed)) data.isSome
  return data

theorem missing (yes : observe c r v = some none) :
    ∃ d ∈ r.removed, (∃ i, (d,i) ∈ c.erasures) ∧
      ∀ i, (d,i) ∈ c.erasures → c.ordinal < i := by
  unfold observe at yes
  split at yes
  · simp [guard,Option.bind_eq_some_iff] at yes
    obtain ⟨d,_,_,h|h,eq⟩ := yes
    · obtain ⟨_,_,avail⟩ := present.mp h
      simp [eq] at avail
    · obtain ⟨ne,mem,_,laterAt⟩ := later.mp h
      obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ ne
      exact ⟨d,of_decide_eq_true mem,⟨i,onLog.mp m⟩,fun k mk => laterAt k (onLog.mpr mk)⟩
  · contradiction

def exact (bad pre tip out : Raw) :=
  decide (MyersBudget.decision bad pre tip = some out)

def compare : Option Raw → Option Raw → Option Raw → Option Raw → Bool
  | some b,some a,some t,some p => exact b a t p
  | _,_,_,_ => true

theorem exactMerge (ok : exact b a t p = true) :
    MyersBudget.decision b a t = some p ∧ LineMerge.merge b a t = some p := by
  have h := of_decide_eq_true ok
  exact ⟨h,(MyersBudget.refinesMerge h).1⟩

theorem conflict (failed : MyersBudget.decision b a t = none) :
    compare (some b) (some a) (some t) (some p) = false := by
  simp [compare,exact,failed]

theorem onlySkip (yes : compare b a t p = true) :
    b = none ∨ a = none ∨ t = none ∨ p = none ∨
    ∃ bad pre tip out, b = some bad ∧ a = some pre ∧ t = some tip ∧ p = some out ∧
      MyersBudget.decision bad pre tip = some out := by
  cases b <;> cases a <;> cases t <;> cases p <;> simp_all [compare,exact]

theorem oneSlot (ok : InventoryFold.slot n e = some part)
    (erased : Data.array [.text repo,v,.nat i] ∈ part.tombs) :
    n = i ∧ ∃ ids ps rs a votes, v ∈ ids ∧
      e = .array [.text repo,.nat 20,.array [.array ids,.array ps,.array rs,a,votes]] := by
  simp [InventoryFold.slot,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,rfl⟩ := ok
  change _ ∈ InventoryFold.tombstones n e at erased
  unfold InventoryFold.tombstones at erased
  split at erased
  · rename_i r ids ps rs a votes _
    simp at erased
    obtain ⟨x,hit,rfl,rfl,eq⟩ := erased
    exact ⟨eq,ids,ps,rs,a,votes,hit,rfl⟩
  · contradiction

theorem inDeltas {xs : List InventoryFold.RowsAt}
    (hit : v ∈ (xs.foldr InventoryFold.append {}).tombs) :
    ∃ delta ∈ xs, v ∈ delta.tombs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    simp [InventoryFold.append] at hit
    rcases hit with h|h
    · exact ⟨a,List.mem_cons_self,h⟩
    obtain ⟨part,m,t⟩ := ih h
    exact ⟨part,List.mem_cons_of_mem _ m,t⟩

theorem onMedia (ok : atCut repo n blocks = some c)
    (read : CheckHistory.read 0 frames = some blocks) (erased : i ∈ times c d) :
    ∃ bytes parts ids ps rs a votes x, frames[i]? = some bytes ∧
      LogSchemas.parts bytes = some parts ∧ x ∈ ids ∧ Digest.read x = some d ∧
      Data.array [.text repo,.nat 20,.array [.array ids,.array ps,.array rs,a,votes]]
        ∈ parts.entries := by
  obtain ⟨_,b,mem,rows,x,delta,hit,digest⟩ := fromInventory ok erased
  simp [InventoryFold.delta] at delta
  obtain ⟨ds,mapped,rfl⟩ := delta
  obtain ⟨one,m,t⟩ := inDeltas hit
  obtain ⟨e,atSlot,s⟩ := mappedSource mapped m
  obtain ⟨ord,ids,ps,rs,a,votes,present,rfl⟩ := oneSlot s t
  obtain ⟨j,atIndex⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨raw,atRaw,proj⟩ := (CheckHistory.projected read).2 j b atIndex
  obtain ⟨parts,_,_,decoded,_,idx,slots,_⟩ := CheckHistory.decoded proj
  have ji : i = j := by simpa [idx] using ord.symm
  exact ⟨raw,parts,ids,ps,rs,a,votes,x,by rw [ji,atRaw],decoded,present,digest,
    by rwa [slots] at atSlot⟩

-- A cold skip is tied to a later slot on the same Repository. The
-- caller of CheckHistory.read supplies an admitted authenticated log.
theorem archivalSkip (ok : atCut repo n blocks = some c)
    (read : CheckHistory.read 0 frames = some blocks) (gone : observe c r leaf = some none) :
    ∃ d ∈ r.removed, ∃ i bytes parts ids ps rs a votes x, n < i ∧ frames[i]? = some bytes ∧
      LogSchemas.parts bytes = some parts ∧ x ∈ ids ∧ Digest.read x = some d ∧
      Data.array [.text repo,.nat 20,.array [.array ids,.array ps,.array rs,a,votes]]
        ∈ parts.entries := by
  obtain ⟨d,mem,⟨i,erased⟩,later⟩ := missing gone
  have when := onLog.mpr erased
  obtain ⟨time,_⟩ := fromInventory ok when
  obtain ⟨bytes,parts,ids,ps,rs,a,votes,x,w⟩ := onMedia ok read when
  exact ⟨d,mem,i,bytes,parts,ids,ps,rs,a,votes,x,time ▸ later i erased,w⟩


#print axioms onLog
#print axioms localEvent
#print axioms mappedSource
#print axioms fromInventory
#print axioms present
#print axioms later
#print axioms atOrBefore
#print axioms missing
#print axioms exactMerge
#print axioms conflict
#print axioms onlySkip
#print axioms oneSlot
#print axioms inDeltas
#print axioms onMedia
#print axioms archivalSkip

end Wvn.RevertEvidence
