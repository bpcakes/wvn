import BuildClosure
import AsyncDispatch
import PromotionFootprint
import ProjectionLimits
/- sharded MUT-CHK-02 and sharded MUT-REL-01. Promotion is a historical
   decision. Resampling at projection or restore is observably different.
   This candidate uses the winning frame time plus its historical cut.
   The cut and applicable policies still need a reconstruction proof. -/
namespace Wvn.PromotionClock
open WireCbor WireSettlement RepoEvent

structure Source where
  dispatch : ByteArray
  settlement : ByteArray
  verify : Verify

structure Probe where
  id : String
  spec : ByteArray
  policy : ByteArray
  narrow : Bool
  cut : CheckProjection.Cut
  inputs : List Source

def retained (d : RawInventory.Hash) (store : List RawInventory.Pack)
    (repo : String) (p : Probe) (upto : Nat) (x : Source) : Option (Event × BuildClosure.Output) := do
  let a ← singleton repo 8 x.dispatch
  let b ← singleton repo 9 x.settlement
  let .array [j,.null] := a.payload | none
  let o ← origin j
  let y ← BuildClosure.retainedJob 0 d store x.verify o a b
  let spec ← ProtocolCbor.read p.spec
  guard (CheckWire.spec spec = true ∧ CheckWire.pureCheck o.kind spec = false ∧
    b.ordinal ≤ upto ∧ o.key = p.id ∧ a.time ≤ y.receipt.started ∧
    y.receipt.settled ≤ b.time)
  return (b,y)

theorem evidence (ok : retained d store repo p upto x = some (b,y)) :
    ∃ a o spec, singleton repo 8 x.dispatch = some a ∧ singleton repo 9 x.settlement = some b ∧
      a.payload = .array [WireSettlement.Origin.wire o,.null] ∧ a.ordinal < b.ordinal ∧ b.ordinal ≤ upto ∧
      ProtocolCbor.Canonical p.spec spec ∧ CheckWire.pureCheck o.kind spec = false ∧
      y.receipt.check = p.id ∧ y.receipt.settled ≤ b.time ∧
      EvidenceCut.signed y.view .receipt y.key = some y.body ∧
      QualificationRecords.positive d x.verify y.key y.body = some y.receipt := by
  simp [retained,Option.bind_eq_some_iff] at ok
  obtain ⟨a,prior,b,after,h⟩ := ok
  split at h
  · rename_i eq
    simp [guard,Option.bind_eq_some_iff] at h
    obtain ⟨o,good,out,saved,spec,doc,⟨_,stateful,le,key,_,settled⟩,rfl,rfl⟩ := h
    obtain ⟨_,lt,_,_,found,auth,_,_,k,_⟩ := BuildClosure.checkedJob saved
    refine ⟨_,_,_,prior,after,?_,lt,le,ProtocolCbor.exact.mp doc,stateful,k.trans key,settled,found,auth⟩
    rw [eq,originInverse good]
  · contradiction

def eligibility (d : RawInventory.Hash) (store : List RawInventory.Pack)
    (repo : String) (tree : ByteArray) (upto now : Nat) (p : Probe) : Bool :=
  let rows := p.inputs.filterMap fun x => (retained d store repo p upto x).map fun y => (y.2.body,x.verify)
  decide (tree = p.cut.tree) &&
    (CheckProjection.definition d repo p.narrow p.spec p.policy).any fun spec =>
      decide (spec.key.checkId = WireAtoms.name p.id) &&
      CheckProjection.evaluate spec {p.cut with now := now} rows

theorem single (yes : eligibility d store repo tree upto now p = true) :
    tree = p.cut.tree ∧ ∃ x ∈ p.inputs, ∃ b y policy receipt,
      retained d store repo p upto x = some (b,y) ∧
      CheckProjection.definition d repo p.narrow p.spec p.policy = some policy ∧
      CheckProjection.signedRow x.verify y.body = some receipt ∧
      CheckDecision.Eligible policy (CheckProjection.snapshot policy {p.cut with now := now}) receipt := by
  simp only [eligibility,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at yes
  obtain ⟨eq,spec,found,_,ok⟩ := yes
  obtain ⟨_,_,mem,r,read,valid⟩ := CheckProjection.one ok
  obtain ⟨x,hit,h⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨b,y⟩,found',rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨eq,x,hit,b,y,spec,r,found',found,read,valid⟩

def ready (required : List String) (probes : List Probe) (eligible : Probe → Bool) : Bool :=
  required.all fun k => probes.any fun p => decide (k = p.id) && eligible p

theorem every (ok : ready required probes allowed = true) (member : k ∈ required) :
    ∃ p ∈ probes, k = p.id ∧ allowed p = true := by
  simpa [List.any_eq_true] using List.all_eq_true.mp ok _ member

-- A Release stays Verified once the entire conjunction held on one
-- cut. The nonempty PendingChecks case never pools per-Check successes
-- from separate observations.
def step (prior : Bool) (decision : Bool) := prior || decision

theorem ever (past : List Bool) :
    past.foldl step initial = true ↔ initial = true ∨ true ∈ past := by
  induction past generalizing initial with
  | nil => simp
  | cons y ys ih => simp [ih,step,or_assoc]

theorem resume (prior : Bool) (prefixRows suffixRows : List Bool) :
    suffixRows.foldl step (prefixRows.foldl step prior) =
      (prefixRows ++ suffixRows).foldl step prior := (List.foldl_append).symm

def sample (now : Nat) :=
  CheckDecision.satisfied (PromotionFootprint.policy 1)
    ⟨7,0,now,1,0,0,[1],[],[]⟩ [PromotionFootprint.row 1 1]

theorem oneTick : sample 55 = true ∧ sample 56 = false := by decide

-- Same journal time, different permissible WAL authorization clocks.
-- Without a rule relating them, a function of the stamp alone cannot
-- reconstruct all possible choices of a later projection time.
structure Time where
  journal : Nat
  projection : Nat
  le : journal ≤ projection
  ceiling : projection ≤ 60000

theorem resampled : ¬∃ f : Nat → Bool, ∀ t : Time, f t.journal = sample t.projection :=
  ProjectionLimits.determined (erase := Time.journal) (answer := fun t => sample t.projection)
    (x := ⟨55,55,by decide,by decide⟩) (y := ⟨55,56,by decide,by decide⟩) rfl (by change sample 55 ≠ sample 56; rw [oneTick.1,oneTick.2]; decide)

def atFrame (d : RawInventory.Hash) (store : List RawInventory.Pack)
    (repo : String) (tree : ByteArray) (required : List String) (probes : List Probe) (e : Event) :=
  ready required probes (eligibility d store repo tree e.ordinal e.time)

theorem historical (ok : atFrame d store repo tree required probes e = true) (member : k ∈ required) :
    ∃ p ∈ probes, k = p.id ∧ ∃ x ∈ p.inputs, ∃ b y, retained d store repo p e.ordinal x = some (b,y) ∧
      b.ordinal ≤ e.ordinal ∧ y.receipt.check = k ∧ e.time ≤ p.cut.ceiling := by
  obtain ⟨p,h,eq,valid⟩ := every ok member
  obtain ⟨_,x,hit,b,y,policy,r,found,_,_,_⟩ := single valid
  obtain ⟨_,_,_,_,_,_,_,le,_,_,key,_⟩ := evidence found
  simp only [eligibility,Bool.and_eq_true,Option.any_eq_true] at valid
  obtain ⟨_,pol,_,_,yes⟩ := valid
  exact ⟨p,h,eq,x,hit,b,y,found,le,key.trans eq.symm,
    (CheckProjection.bounded (p := pol) (CheckProjection.one yes).1).1⟩

def history (rows : List Source) := rows.flatMap (fun x => [x.dispatch,x.settlement])

-- Examine a contiguous sequence of dispatch/settlement pairs following
-- a pending publication, with the same authority and policy throughout.
-- Only this specific schedule is supported. Resampling reuses that
-- exact suffix and all its evidence.
def decisions (d : RawInventory.Hash) (store : List RawInventory.Pack)
    (repo : String) (tree : ByteArray) (required : List String) (probes : List Probe)
    (rows : List Source) (projectionTime first : Nat) (prior : ByteArray) : Option (List Bool) := do
  guard (PrefixExample.check d (some repo) first (some prior) (history rows))
  guard ((probes.map Probe.id).Nodup ∧ required.Nodup)
  let events ← rows.mapM fun x => singleton repo 9 x.settlement
  guard (events.all fun e => decide (e.time ≤ projectionTime))
  let checkAt := atFrame d store repo tree required (probes.map fun p => {p with inputs := rows})
  let replay := (events.map checkAt).foldl step required.isEmpty
  let late := (events.map (fun e => checkAt {e with time := projectionTime})).foldl step required.isEmpty
  return [replay,late]

theorem contiguous (yes : decisions d store repo tree required probes rows ms n prev = some xs) :
    PrefixExample.Chain d (some repo) n (some prev) (history rows) ∧
    (probes.map Probe.id).Nodup ∧ required.Nodup := by
  simp [decisions,guard,Option.bind_eq_some_iff] at yes
  exact ⟨PrefixExample.contiguous.mp yes.1,yes.2.1⟩

#print axioms evidence
#print axioms single
#print axioms every
#print axioms ever
#print axioms resume
#print axioms oneTick
#print axioms resampled
#print axioms historical
#print axioms contiguous
end Wvn.PromotionClock
