import ConsumerCut
/- sharded MUT-LAND-02. Validate a candidate replacement WAL image after
   projecting a collision. Window validity is a separate premise here.
   Preserve the exact authenticated grant, window, receipts and pins.
   A changed consumer observation must appear in the proposed image. -/
namespace Wvn.Resample
open WireCbor LandingWorker ReservationSweep ConsumerCut

structure Image where
  row : Hold
  grant : ByteArray
  fixed : ByteArray
  consumers : List Window.ConsumerView
  retries : Nat

def read (d : Data) : Option Image := do
  guard (RpcWire.reservation d)
  let .array [_,.nat id,.text repo,branch,.bytes grant,receipts,items,pins,waiver,undo,
    .array consumers,.nat atMs,.nat expires,.nat retry,.nat checked] := d | none
  let fixed ← encodeAt 16 (.array [.text repo,branch,receipts,items,pins,waiver,undo])
  return ⟨⟨id,WireAtoms.name repo,checked,atMs,expires⟩,grant,fixed,← readList consumers,retry⟩

def sameWindow (a b : Image) :=
  decide (a.fixed = b.fixed ∧ a.grant = b.grant ∧
    a.consumers.map ConsumerCut.key = b.consumers.map ConsumerCut.key)

def rebind (view : TokenWire.Live) (c : Context) (old next : Image)
    (fresh : List Window.ConsumerView) (t : Tape) (cursor now duration : Nat)
    (admitted : Bool) : Bool :=
  sameWindow old next && sampleMatches next.consumers fresh &&
  decide (c.retries = old.retries ∧ next.retries = old.retries+1 ∧ admitted = true) &&
  (current view now old.grant).isSome &&
  decide (after .rfc c old.row (some old.row) t cursor ⟨now,duration,admitted⟩ =
    .rebind next.row)

theorem exact (ok : rebind s c a b fresh t cursor now span allowedWindow = true) :
    a.fixed = b.fixed ∧ a.grant = b.grant ∧
    a.consumers.map ConsumerCut.key = b.consumers.map ConsumerCut.key ∧
    b.consumers = fresh ∧ c.retries = a.retries ∧ b.retries = a.retries+1 ∧
    allowedWindow = true ∧ (current s now a.grant).isSome = true ∧
    after .rfc c a.row (some a.row) t cursor ⟨now,span,allowedWindow⟩ = .rebind b.row := by
  simpa only [rebind,sameWindow,sampleMatches,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ok

theorem replaced (ok : rebind s c a b fresh t cursor now span valid = true) :
    b.row.checked = cursor ∧ cursor = t.cursor ∧ a.row.checked < cursor ∧
    b.row.decided = now ∧ b.row.due = now+span ∧ b.retries ≤ 8 ∧
    c.boot = false ∧ c.owner = true ∧ now < a.row.due := by
  obtain ⟨_,_,_,_,ct,increment,_,_,win⟩ := exact ok
  obtain ⟨_,_,slot,pos,inc,time,limit,room,_⟩ := projectedBeforePut win
  obtain ⟨boot,owner,live,_⟩ := activeOnly win
  exact ⟨slot,pos,inc,time,limit,by omega,boot,owner,live⟩

theorem staleTip (changed : a.consumers ≠ fresh) (copied : b.consumers = a.consumers) :
    rebind s c a b fresh t cursor now span valid = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact changed (copied.symm.trans (exact ok).2.2.2.1)

#print axioms exact
#print axioms replaced
#print axioms staleTip
end Wvn.Resample
