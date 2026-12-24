import OperatorWire
/- sharded WIRE-TOK-02 and sharded WIRE-CTL-02. Projection after losing the
   local copy of a command. No assumptions about signature encodings. -/
namespace Wvn.OperatorReplay
open WireCbor OperatorWire

structure Creation where
  repo : String
  sponsor : String
  idem : String
  request : ByteArray

def published (x : Creation) : Data := .array [.nat 1,.array [.text x.repo,.text x.sponsor]]

def revised (x : Creation) : Data :=
  .array [.nat 1,.array [.text x.repo,.text x.sponsor,.text x.idem,.bytes x.request]]

inductive Reply where
  | fresh | replay | conflict
  deriving DecidableEq

def retry (saved query : Creation) :=
  if saved.sponsor = query.sponsor ∧ saved.idem = query.idem then
    if saved.request = query.request then Reply.replay else .conflict
  else .fresh

-- All other coordinates, including shard, ordinal, entry position,
-- clock and predecessor, may be the same. The next frame digest cannot
-- add information omitted by the CreateRepository payload.
theorem lostKey (x : Creation) (h : other ≠ x.idem) (digest : ByteArray) :
    let y := {x with idem := other,request := digest}
    published x = published y ∧ retry x x = .replay ∧ retry y x = .fresh := by
  simp [published,retry,h]

theorem lostHash (x : Creation) (h : changed ≠ x.request) :
    let y := {x with request := changed}
    published x = published y ∧ retry x x = .replay ∧ retry y x = .conflict := by
  simp [published,retry,h]

theorem impossible (x y : Creation) (entry : published x = published y)
    (diff : y.idem ≠ x.idem) :
    ¬∃ recover : Data → Creation → Reply, ∀ v w, recover (published v) w = retry v w := by
  rintro ⟨f,valid⟩
  have known := valid x x
  rw [entry,valid] at known
  simp [retry,diff] at known

def project : Data → Option Creation
  | .array [.nat 1,.array [.text r,.text s,.text i,.bytes h]] => some ⟨r,s,i,h⟩
  | _ => none

theorem fixed (x q : Creation) :
    project (published x) = none ∧ (project (revised x)).map (fun v => retry v q) =
      some (retry x q) := ⟨rfl,rfl⟩

theorem distinct (eq : revised x = revised y) : x = y := by
  have p := congrArg project eq
  exact Option.some.inj (show some x = some y from p)

theorem wire {x : Creation} (valid : FrameWire.control 1 t 1 (.array [.text x.repo,.text x.sponsor]) = true) :
    FrameWire.validEntry .ctl 1 t 1 (published x) = true ∧
    FrameWire.control 1 t 1 (.array [.text x.repo,.text x.sponsor,.text x.idem,.bytes x.request]) =
      false := by
  constructor
  · simpa [FrameWire.validEntry,FrameWire.payload,published] using valid
  · rfl

#print axioms lostKey
#print axioms lostHash
#print axioms impossible
#print axioms fixed
#print axioms distinct
#print axioms wire
end Wvn.OperatorReplay
