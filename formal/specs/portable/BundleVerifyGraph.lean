import FiniteGraph
import BundleCompleteness
import InventorySubset
import ProjectionBudget
import ReceiptBytes

/- PS-PROJ-08. Independent Safe successor relation. Each edge carries
   the action number in Work order and the full destination state. -/
namespace Wvn.BundleVerifyGraph
open FiniteGraph

structure State where
  filtered : Nat
  fault : Nat
  step : Nat
  anchor : Nat
  signer : Nat
  merkle : Nat
  packs : Nat
  localOnly : Nat
  visible : Nat
  audited : Nat
  pages : Nat
  seeded : Nat

def encode (s : State) : Row :=
  [s.filtered, s.fault, s.step, s.anchor, s.signer, s.merkle, s.packs, s.localOnly, s.visible, s.audited, s.pages, s.seeded]

def decode : Row → Option State
  | [filtered, fault, step, anchor, signer, merkle, packs, localOnly, visible, audited, pages, seeded] => some ⟨filtered, fault, step, anchor, signer, merkle, packs, localOnly, visible, audited, pages, seeded⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

theorem injective (eq : encode a = encode b) : a = b := by
  have h := congrArg decode eq
  simpa only [roundtrip, Option.some.injEq] using h

def edge (n : Nat) (s : State) : Row := n :: encode s

def start (filterFlag bad : Nat) : State := ⟨filterFlag,bad,0,0,0,0,0,0,0,0,0,0⟩
def initial : Rows := (((List.range 5) ++ [8,9,12,13,14,15,16,17,18]).map (encode ∘ start 0)) ++
  (List.range 19).map (encode ∘ start 1)

def valid (s : State) :=
  [s.anchor,s.signer,s.merkle,s.packs,s.localOnly,s.visible,s.audited,s.pages,s.seeded].all (· == 1)

def visibility (s : State) :=
  let slots : List (BundleScope.Slot Nat Nat) :=
    if [5,7,11].contains s.fault then [.stub 1] else [.openEntry ⟨some "acme",0⟩]
  BundleCompleteness.complete [s.fault != 11] slots

def budget (s : State) :=
  let slots : List ProjectionBudget.Cell :=
    [⟨none,if s.fault = 14 then 16777215 else 16777214⟩]
  let first := InventorySubset.first
    (if s.filtered = 1 then InventorySubset.restricted else InventorySubset.stored) 65536
  let rows := if s.fault = 17 then 4294967297 else 4294967296
  ProjectionBudget.allFit 0 32 slots && rows ≤ 4294967296 &&
    (s.fault != 15 || first ≤ 16777216)

def privateFields (s : State) :=
  let v : WireCbor.Data := if s.fault = 16 then
    .array [.text "upstream",.text "main",.null,.null] else .null
  s.fault != 6 && (ReceiptBytes.binding v).isSome

theorem boundaries : budget (start 0 15) = true ∧ budget (start 1 15) = false ∧
    budget (start 1 14) = false ∧ budget (start 1 18) = true ∧
    budget (start 1 17) = false ∧ privateFields (start 1 16) = false := by decide

def moves (s : State) : Rows :=
  let ok := fun i => (s.fault != i).toNat
  match s.step with
  | 0 => [edge 0 {s with step := 1, anchor := ok 1}]
  | 1 => [edge 1 {s with step := 2, signer := ok 2}]
  | 2 => [edge 2 {s with step := 3, merkle := ok 3}]
  | 3 => [edge 3 {s with step := 4, packs := ok 4 * ok 12, pages := ok 9 * ok 13 * (budget s).toNat}]
  | 4 => [edge 4 {s with step := 5, localOnly := (privateFields s).toNat, visible := (visibility s).toNat, audited := ok 8, seeded := ok 10}]
  | 5 => if valid s then [edge 5 {s with step := 6}] else [edge 6 {s with step := 7}]
  | _ => []

theorem omissions :
    visibility (start 1 5) = false ∧ visibility (start 1 7) = false ∧
    visibility (start 1 11) = true ∧ visibility (start 1 0) = true := by decide

theorem retiredAndLength :
    (moves {start 0 12 with step := 3}).head? =
      some (edge 3 {start 0 12 with step := 4, pages := 1}) ∧
    (moves {start 1 13 with step := 3}).head? =
      some (edge 3 {start 1 13 with step := 4, packs := 1}) := by decide

def model : Model := ⟨initial, fun row => (decode row).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms injective
#print axioms boundaries
#print axioms omissions
#print axioms retiredAndLength
#print axioms onState

end Wvn.BundleVerifyGraph
