import RevertPoint

/- PS-WIRE-LOG-05, PS-PROJ-00/06. Each classified retraction is indexed
   by the exact encoded landing entry. A dependency projection without
   its validated classification fails closed. Release eligibility uses
   the complete interval regardless of that classification. -/
namespace Wvn.DependencyCut
open SequenceWire (Digest)
open WireCbor (Data)
open ReleaseLineage (State Member)
open RevertShape (Result)
open LandingGroup (Branch)

abbrev Ledger := List (List UInt8 × Result)

structure Opening where
  reader : EvidenceClosure.Reader
  nodes : List Digest
  scopes : List Digest
  -- Same admitted first pass as HistoricalLookup, including later erasures.
  raw : List ByteArray
  history : CheckHistory.History
  decoded : CheckHistory.read 0 raw = some history

abbrev Openings := List (Branch × Opening)

def classify (o : Opening) (n : Nat) (prior : List Data) (e : Data) :
    Option RevertPoint.Proof := do
  let w ← LandingGroup.unpack e
  let [x] := w.rows | none
  let b ← RevertPoint.clause e
  let s ← LogReplay.replay (ReleaseLineage.advance w.branch) ReleaseLineage.empty prior
  guard (w.prior.map LandingGroup.Tip.revision = s.sequence.getLast?)
  let cut ← RevertEvidence.atCut w.branch.1 n o.history
  let trees ← SubmitCatalog.trees o.reader o.nodes
  RevertPoint.inspect o.reader cut trees w.branch.1 s b o.scopes x

theorem sameDecision {before : CheckHistory.History} (h : classify o before.length (before.flatMap CheckHistory.Block.slots) e =
    some proof) :
    ∃ w c trees, LandingGroup.unpack e = some w ∧
      RevertEvidence.atCut w.branch.1 before.length o.history = some c ∧
      SubmitCatalog.trees o.reader o.nodes = some trees ∧
      RevertPoint.check o.reader c trees before e o.scopes = some proof := by
  simp [classify,Option.bind_eq_some_iff] at h
  obtain ⟨w,parse,rest⟩ := h
  split at rest
  · rename_i x row
    simp [guard,Option.bind_eq_some_iff] at rest
    obtain ⟨b,ret,s,old,tip,c,hit,trees,got,ok⟩ := rest
    refine ⟨w,c,trees,parse,hit,got,?_⟩
    have oldAt : ReleaseLineage.state before w.branch = some s := by
      exact old
    simp [RevertPoint.check,parse,row,ret,oldAt,guard,tip,ok]
  · contradiction

def capture (n : Nat) (os : Openings) (prior : List Data) (e : Data) : Option Ledger := do
  let .array [_,.nat 17,.array [_,.array [_,_,_,_,_,_,_,_,_,_,_,ret],_,_,_,_,_]] := e
    | return []
  if let .null := ret then return []
  let w ← LandingGroup.unpack e
  let o ← os.lookup w.branch
  let proof ← classify o n prior e
  let raw ← JournalCbor.encodeAt 32 e
  return [(raw.data.toList,RevertShape.priority proof.result)]

-- The ledger contains one canonical form per actual retraction. Any
-- evidence that proves another form at the same immutable end points
-- produces the same removal interval.
theorem canonical (ok : capture n os prior e = some entries)
    (member : row ∈ entries) :
    ∃ branch o p raw, os.lookup branch = some o ∧ classify o n prior e = some p ∧
      JournalCbor.encodeAt 32 e = some raw ∧
      row = (raw.data.toList,RevertShape.priority p.result) := by
  unfold capture at ok
  split at ok
  · split at ok
    · simp at ok
      subst entries
      contradiction
    · simp [Option.bind_eq_some_iff] at ok
      obtain ⟨w,_,o,openAt,p,hit,raw,encoded,rfl⟩ := ok
      exact ⟨w.branch,o,p,raw,openAt,hit,encoded,List.mem_singleton.mp member⟩
  · simp at ok
    subst entries
    contradiction

-- Reuse branch lineage validation before changing the membership projection.
-- Only live differs here. The immutable base path and branch tip do not.
def observe (ledger : Ledger) (b : Branch) (s : State)
    (w : LandingGroup.Window) (ret : Data) (raw : ByteArray) : Option State := do
  let next ← ReleaseLineage.observe b s w ret raw
  if w.branch ≠ b then return next
  if let .null := ret then return next
  let span ← ReleaseLineage.removed s ret
  let form ← ledger.lookup raw.data.toList
  guard (RevertShape.valid form)
  let add := w.rows.map fun row => (row.revision,raw)
  return {next with live := (ReleaseLineage.publish s (RevertShape.drop form span) add).live}

def advance (ledger : Ledger) (b : Branch) (s : State) (e : Data) : Option State := do
  let .array [.text repo,.nat 17,.array [_,.array [_,_,_,_,_,_,_,_,_,_,_,ret],_,_,_,_,_]] := e
    | return s
  if repo ≠ b.1 then return s
  observe ledger b s (← LandingGroup.unpack e) ret (← JournalCbor.encodeAt 32 e)

theorem aligned (accepted : observe ledger b s w ret raw = some out) :
    ∃ next, ReleaseLineage.observe b s w ret raw = some next ∧
      out.sequence = next.sequence ∧ out.paths = next.paths := by
  simp [observe,Option.bind_eq_some_iff] at accepted
  obtain ⟨next,old,h⟩ := accepted
  refine ⟨_,old,?_⟩
  split at h
  · split at h
    · cases h; exact ⟨rfl,rfl⟩
    simp [Option.bind_eq_some_iff,guard] at h
    obtain ⟨_,_,_,_,_,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  cases h
  exact ⟨rfl,rfl⟩

theorem bound (accepted : observe ledger b s w ret raw = some out)
    (localBranch : w.branch = b) (retract : ret ≠ .null) :
    ∃ span form, ReleaseLineage.removed s ret = some span ∧
      ledger.lookup raw.data.toList = some form ∧ RevertShape.valid form = true ∧
      ∀ m, m ∈ out.live ↔
        (m ∈ s.live ∧ m.1 ∉ RevertShape.drop form span) ∨
        m ∈ w.rows.map (fun x => (x.revision,raw)) := by
  simp [observe,localBranch,Option.bind_eq_some_iff] at accepted
  obtain ⟨_,_,h⟩ := accepted
  simp [guard] at h
  obtain ⟨span,cut,form,hit,valid,rfl⟩ := h
  exact ⟨span,form,cut,hit,valid,fun _ => ReleaseLineage.eligibility⟩

theorem twoIndices {form : Result} {s : State} {m : Member} (sel : form.rollback = false ∨ form.forward = true)
    (keep : m ∈ s.live) (suffixMember : m.1 ∈ tail) (other : m.1 ≠ bad)
    (fresh : m ∉ add) :
    m ∉ (ReleaseLineage.publish s (bad::tail) add).live ∧
    m ∈ (ReleaseLineage.publish s (RevertShape.drop form (bad::tail)) add).live := by
  simp [ReleaseLineage.eligibility,RevertShape.first sel,keep,suffixMember,other,fresh]

theorem stable {live cold : Result} (before : live.rollback = cold.rollback)
    (tip : live.forward = cold.forward) :
    ReleaseLineage.publish s (RevertShape.drop live span) add =
      ReleaseLineage.publish s (RevertShape.drop cold span) add := by
  rw [RevertShape.stable before tip]

#print axioms sameDecision
#print axioms canonical
#print axioms aligned
#print axioms bound
#print axioms twoIndices
#print axioms stable

end Wvn.DependencyCut
