import ShardAppender
import FrameArgs
import Incarnation
/- sharded CORE-04 and sharded MUT-REL-01. The publication rule requires global
   freshness. A successful per-shard comparison by itself supplies no
   inter-shard exclusion. This module isolates that premise and tests a
   possible shared allocation before offering the Repository frame. -/
namespace Wvn.ReleaseAllocation
open JournalFrame FrameKeys FrameAdmission ShardAppender

def releases (xs : List Extra) := xs.filterMap fun x => match x with
  | .release n => some n
  | _ => none

theorem member : i ∈ releases xs ↔ Extra.release i ∈ xs := by
  simp only [releases,List.mem_filterMap]
  constructor
  · rintro ⟨x,yes,val⟩
    cases x <;> simp_all
  · intro yes
    exact ⟨_,yes,rfl⟩

-- The two provider decisions use different conditional-create keys.
-- Both can win at the checked lengths, even with one appender per shard.
theorem distinctOffers {a b : Active} {x y : Flight}
    (started : start a x len = some b) (other : y.target ≠ x.target)
    (openSlot : a y.target = none) (synced : y.view.cursor = y.cut.length)
    (left : i ∈ releases (added x.plan.rows)) (right : i ∈ releases (added y.plan.rows)) :
    (start b y y.cut.length).isSome = true ∧
    won x.cut.length x.cut.length = true ∧ won y.cut.length y.cut.length = true ∧
    ¬((releases (added x.plan.rows) ++ releases (added y.plan.rows)).Nodup) := by
  refine ⟨parallel started other openSlot synced,by simp [won],by simp [won],?_⟩
  intro nodup
  exact (List.nodup_append.mp nodup).2.2 i left i right rfl

-- A book records one owning shard per allocated Release ID. It can be a
-- proof observer, so a failed submission never has to reuse its number.
abbrev Book := Nat → Option Shard
def Covers (b : Book) (s : Shard) (xs : List Extra) :=
  ∀ i, Extra.release i ∈ xs → b i = some s

def Extends (b c : Book) := ∀ i r, b i = some r → c i = some r

theorem pending (ok : Covers b s xs) (later : Extends b c) : Covers c s xs :=
  fun i hit => later i s (ok i hit)

theorem disjoint (one : Covers b x left) (two : Covers b y right) (apart : x ≠ y)
    (a : i ∈ releases left) (f : i ∈ releases right) : False :=
  apart (Option.some.inj ((one i (member.mp a)).symm.trans (two i (member.mp f))))

theorem projected (old : Covers b s ids) (fresh : Covers b s (added rows)) :
    Covers b s (ids ++ added rows) := by
  intro i hit
  rcases List.mem_append.mp hit with h | h
  · exact old i h
  · exact fresh i h

-- Within one shard the history is permanent. Across two different shards
-- no Release identity with evidence in the same book can occur in both.
theorem composed (one : History d s a left) (two : History d t b right)
    (cert₁ : Covers book s left) (cert₂ : Covers book t right) (apart : s ≠ t) :
    left.Nodup ∧ right.Nodup ∧ ∀ i ∈ releases left, i ∉ releases right :=
  ⟨(authenticated one).1,(authenticated two).1,fun _ h k => disjoint cert₁ cert₂ apart h k⟩

open Incarnation

def futureFree (clock : Cursor) (b : Book) :=
  ∀ u v key, Run clock u → reserve u = some (v,key) → b (WireAtoms.name key) = none

def bindId (b : Book) (s : Shard) (key : String) : Book :=
  fun i => if i = WireAtoms.name key then some s else b i

theorem empty (clock : Cursor) : futureFree clock (fun _ => none) := by
  intro _ _ _ _ _
  rfl

theorem concat (first : Run s t) (next : Run t u) : Run s u := by
  induction next with
  | start => exact first
  | next _ step ih => exact .next ih step

theorem carry (ready : futureFree clock b) (progress : Run clock next) :
    futureFree next b := fun u v k run ok => ready u v k (concat progress run) ok

theorem reserveBeforeOffer (ready : futureFree clock b)
    (assigned : reserve clock = some (next,key)) (s : Shard) :
    futureFree next (bindId b s key) ∧ Extends b (bindId b s key) ∧
    bindId b s key (WireAtoms.name key) = some s ∧ WireFields.ulid key = true := by
  refine ⟨?_,?_,if_pos rfl,(issued assigned).2.2.1⟩
  · intro u v k run ok
    have apart : WireAtoms.name k ≠ WireAtoms.name key :=
      fun h => neverReuse assigned run ok (WireAtoms.names _ _ h.symm)
    rw [bindId,if_neg apart]
    exact carry ready (.next .start (.stage assigned)) u v k run ok
  · intro i r hit
    have vacant := ready _ _ _ .start assigned
    have apart : i ≠ WireAtoms.name key := by
      intro eq
      rw [eq,vacant] at hit
      contradiction
    rw [bindId,if_neg apart]
    exact hit

def inspect (raw aux : ByteArray) : Option (Shard × List Nat × Bool) := do
  let (v,hs) ← FrameArgs.decode (← ProtocolCbor.read aux)
  let p ← prepare v hs raw
  let (_,ok) ← decideFrame v hs raw
  return (p.head.shard,releases (added p.rows),ok)

def pair (x a y b : ByteArray) : Option (List Bool) := do
  let (s,p,u) ← inspect x a
  let (t,q,v) ← inspect y b
  return [u,v,decide (s ≠ t),decide (p ++ q).Nodup]

#print axioms member
#print axioms distinctOffers
#print axioms pending
#print axioms disjoint
#print axioms projected
#print axioms composed
#print axioms empty
#print axioms concat
#print axioms carry
#print axioms reserveBeforeOffer
end Wvn.ReleaseAllocation
