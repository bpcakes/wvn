import FiniteGraph
import ReadLease

/- PS-PROJ-01. Independent Safe successor relation. Each edge carries
   the action number in Work order and the full destination state. -/
namespace Wvn.LogAppenderGraph
open FiniteGraph

structure State where
  len : Nat
  epoch : Nat
  clock : Nat
  tick : Nat
  cursor : Nat
  last : Nat
  halted : Nat
  overlap : Nat
  offered : Nat
  revoked : Nat
  read : Nat
  minimum : Nat
  width : Nat
  claimed : Nat
  ack : Nat

def encode (s : State) : Row :=
  [s.len, s.epoch, s.clock, s.tick, s.cursor, s.last, s.halted, s.overlap, s.offered, s.revoked, s.read, s.minimum, s.width, s.claimed, s.ack]

def decode : Row → Option State
  | [len, epoch, clock, tick, cursor, last, halted, overlap, offered, revoked, read, minimum, width, claimed, ack] => some ⟨len, epoch, clock, tick, cursor, last, halted, overlap, offered, revoked, read, minimum, width, claimed, ack⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

theorem injective (eq : encode a = encode b) : a = b := by
  have h := congrArg decode eq
  simpa only [roundtrip, Option.some.injEq] using h

def edge (n : Nat) (s : State) : Row := n :: encode s

def start (overlap minimum : Nat) : State :=
  ⟨1,1,0,0,1,0,0,overlap,0,0,0,minimum,0,0,0⟩

def initial : Rows := [encode (start 0 0), encode (start 1 0),
    encode (start 0 1), encode (start 1 1)]

def admits (s : State) :=
  ReadLease.eligible ⟨5000*s.last, s.cursor, 1, s.halted != 0⟩ (5000*s.tick)
    (if s.minimum == 1 then s.len else 0)

def moves (s : State) : Rows :=
  let offer := s.offered == 0
  let old := s.epoch == 1
  let newWriter := s.epoch == 2
  let canServe := admits s
  (if offer && old && s.cursor == s.len then
    [edge 0 {s with len := s.len+1, cursor := s.cursor+1, width := if s.overlap == 1 then 1 else 2, offered := 1}] else []) ++
  (if old && LogBounds.claimOK s.epoch (s.clock*5000) 2 10000 then
    [edge 1 {s with len := s.len+1, epoch := 2, clock := 2, claimed := s.tick}] else []) ++
  (if offer && newWriter then [edge 2 {s with offered := 1}] else []) ++
  (if newWriter && s.revoked == 0 then
    [edge 3 {s with revoked := 1, len := s.len+1}] else []) ++
  (if s.tick < (if old then 4 else s.claimed+3) then [edge 4 {s with tick := s.tick+1}] else []) ++
  (if s.halted == 0 && s.last < s.tick && old then
    [edge 5 {s with last := s.tick}] else []) ++
  (if s.halted == 0 && newWriter then [edge 6 {s with halted := 1}] else []) ++
  (if s.read == 0 then
    if canServe then [edge 7 {s with read := if s.ack == 1 then 6 else s.revoked+1}]
    else [edge 8 {s with read := 5}] else []) ++
  (if s.revoked == 1 && s.ack == 0 && s.tick == s.claimed+3 then
    [edge 9 {s with ack := 1}] else [])

theorem observedStale :
    let a := start 0 0
    let b := {a with len := 2, epoch := 2, clock := 2}
    let c := {b with len := 3, revoked := 1}
    edge 1 b ∈ moves a ∧ edge 3 c ∈ moves b ∧ edge 7 {c with read := 2} ∈ moves c ∧
      admits {c with minimum := 1} = false := by decide

theorem equalFence (atLimit : s.tick = s.last+2) :
    admits s = false := by
  apply ReadLease.mandatoryRefresh
  simp only
  omega

theorem pastDrain (age : s.tick = s.claimed+3) (old : s.last ≤ s.claimed) :
    admits s = false := by
  apply ReadLease.mandatoryRefresh
  simp only
  omega

def model : Model := ⟨initial, fun row => (decode row).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms injective
#print axioms observedStale
#print axioms equalFence
#print axioms pastDrain
#print axioms onState

end Wvn.LogAppenderGraph
