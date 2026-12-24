import InventoryFold
import ModuleReplay
import EffectBatch
import ClockAuthority
import ProjectionBudget

/- PS-PROJ-00. A composed *candidate* transition for S03 / S06 / X01.
   Drive the ordinal, writer, clock, selectors, external jobs, Pack rows
   and filtered page checks with one and the same full frame. The active
   key and administrator cuts, seed openings, authenticated settlement
   bodies and primitive observations are inputs. Eligibility of all other
   entries and physical custody remain separate conjunctive obligations. -/
namespace Wvn.AdmissionView
open WireCbor (Data)
open SequenceWire (Digest)
open EntryMerkle (Hash)
open InventoryFold (Plans)
open ProjectionBudget (Cell allFit fixed size cap)

structure Frame where
  src : CheckedFrame.Source
  keys : WriterAuthority.Keys
  hash : Hash
  verify : SignatureBinding.Verify
  registry : EntityRing.Registry
  signers : List RootAction.Signer
  evidence : Digest → Option ByteArray
  plans : Plans

structure State where
  cursor : ClockAuthority.Cursor
  tips : List Digest
  node : Option String
  index : SlotAuthority.Index
  jobs : EffectBatch.State
  inventory : InventoryFold.RowsAt
  plans : Plans

def empty : State :=
  ⟨⟨LogOrder.genesis,false⟩,[],none,{},EffectBatch.start,{},[]⟩

def writer (anchor : Digest) (s : State) (f : Frame) : WriterAuthority.Pre :=
  ⟨s.node,f.keys,anchor⟩
def clock (s : State) (f : Frame) : ClockAuthority.View :=
  ⟨f.registry,f.signers,s.tips⟩

def measure (x : Data) : Option Cell := do
  let .array [r,_,_] := x | none
  let repo ← SequenceWire.readString r
  let b ← JournalCbor.encodeAt 32 x
  return ⟨repo,b.size⟩

def header (v : CheckedFrame.Verified) :=
  [Data.bytes v.data.bytes,v.data.kid,v.data.sig].mapM (JournalCbor.encodeAt 32)

def projected (v : CheckedFrame.Verified) :=
  (header v).any fun hs => (v.data.entries.mapM measure).any fun es =>
    allFit (fixed hs es.length) v.fields.root.bytes.size es

def job (f : Frame) (n : Nat) (x : Data) : Option (Option EffectJournal.Event) := do
  let raw ← JournalCbor.encodeAt 32 x
  guard (RecordEquality.agrees raw x)
  match x with
  | .array [_,.nat 13,.array [.array (_::.nat 3::_),_]] =>
    return some (← EffectJournal.read f.hash n raw none)
  | .array [_,.nat 14,.array (sid::.array (_::.nat 3::_)::_)] =>
    let k ← Digest.read sid
    let body ← f.evidence k
    guard (EntryMerkle.evaluate f.hash k.alg ("wvn-settlement-v1".toUTF8.push 0 ++ body) = some k)
    return some (← EffectJournal.read f.hash n raw (some body))
  | _ => return none

def effects (f : Frame) (v : CheckedFrame.Verified) :=
  (v.data.entries.mapM (job f v.fields.ordinal)).map (List.filterMap id)

def advance (s : State) (f : Frame) (v : CheckedFrame.Verified)
    (c : ClockAuthority.Cursor) : Option State := do
  guard (projected v)
  let steps ← FrameSelectors.batch s.index v.data.entries
  let jobs ← EffectBatch.commit s.jobs (v.fields.ordinal,← effects f v)
  let inv ← InventoryFold.propose s.inventory v.fields.ordinal v.data.entries f.plans
  return ⟨c,s.tips ++ [v.id],some v.fields.writer,
    steps.foldl (fun t entry => entry.effect t) s.index,jobs,inv,f.plans⟩

def step (anchor : Digest) (s : State) (f : Frame) : Option State := do
  let (v,c) ← ClockAuthority.step f.hash f.verify (clock s f) (writer anchor s f) s.cursor f.src
  advance s f v c

theorem measured (gate : projected v = true) :
    ∃ h es, header v = some h ∧ v.data.entries.mapM measure = some es ∧
      ∀ filter, size (fixed h es.length) v.fields.root.bytes.size es filter ≤ cap := by
  simp only [projected,Option.any_eq_true] at gate
  obtain ⟨parts,e,xs,c,b⟩ := gate
  exact ⟨parts,xs,e,c,ProjectionBudget.complete.mp b⟩

theorem joined (ok : step a s f = some t) :
    ∃ v, ClockAuthority.step f.hash f.verify (clock s f) (writer a s f) s.cursor f.src =
      some (v,t.cursor) ∧ advance s f v t.cursor = some t := by
  simp only [step,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨v,c⟩,yes,out⟩ := ok
  have eq := out
  simp [advance,guard,Option.bind_eq_some_iff] at eq
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := eq
  exact ⟨v,yes,out⟩

theorem checked (ok : advance s f v c = some t) :
    projected v = true ∧ f.plans = t.plans ∧
    InventoryFold.propose s.inventory v.fields.ordinal v.data.entries f.plans = some t.inventory ∧
    (∃ steps, FrameSelectors.batch s.index v.data.entries = some steps) ∧
    ∃ es, effects f v = some es ∧
      EffectBatch.commit s.jobs (v.fields.ordinal,es) = some t.jobs := by
  simp [advance,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨gate,_,steps,_,jobs,_,commit,_,inv,rfl⟩ := ok
  exact ⟨gate,rfl,inv,⟨_,steps⟩,_,jobs,commit⟩

theorem endpoints (ok : advance s f v c = some t) :
    t.cursor = c ∧ t.tips = s.tips ++ [v.id] ∧ t.node = some v.fields.writer ∧
    t.jobs.lower = v.fields.ordinal+1 := by
  obtain ⟨es,_,commit⟩ := (checked ok).2.2.2.2
  have height : t.jobs.lower = v.fields.ordinal+1 := by
    have eq := congrArg (Option.map EffectBatch.State.lower) commit
    rw [EffectBatch.commit] at eq
    split at eq <;> simp_all only [Option.map_some,Option.map_none,Option.some.injEq,reduceCtorEq]
  simp [advance,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  exact ⟨rfl,rfl,rfl,height⟩

def safe (s : State) :=
  s.tips.length = s.cursor.log.len ∧ s.cursor.log.last = s.tips.getLast?.map CheckedFrame.key ∧
  s.jobs.lower = s.cursor.log.len ∧ EffectBatch.safe s.jobs ∧
  (0 < s.cursor.log.len → InventoryCut.admitted (InventoryFold.materialize s.inventory s.plans) = true)

theorem initial : safe empty := by
  simp [safe,empty,LogOrder.genesis,EffectBatch.start,EffectBatch.safe]

theorem bound (ok : step a s f = some t) :
    ∃ v, CheckedFrame.read f.hash f.src = some v ∧
      LogOrder.step s.cursor.log v.order = some t.cursor.log ∧
      (∃ k, WriterAuthority.authenticated f.hash f.verify (writer a s f) v = some k) ∧
      advance s f v t.cursor = some t := by
  obtain ⟨v,left,out⟩ := joined ok
  obtain ⟨read,ord,_,active⟩ := WriterAuthority.ordered (ClockAuthority.joined left).1
  exact ⟨v,read,ord,active,out⟩

theorem preserved (before : safe s) (ok : step a s f = some t) :
    safe t ∧ t.cursor.log.len = s.cursor.log.len+1 := by
  obtain ⟨v,_,order,_,out⟩ := bound ok
  obtain ⟨_,plans,fold,_,_,_,jobs⟩ := checked out
  obtain ⟨_,tips,_,height⟩ := endpoints out
  obtain ⟨ord,_,length,_,last,_⟩ := LogOrder.onTip order
  have position : v.fields.ordinal = s.cursor.log.len := ord
  have tip : t.cursor.log.last = some (CheckedFrame.key v.id) := last
  refine ⟨⟨?_,?_,?_,EffectBatch.preserved before.2.2.2.1 jobs,?_⟩,length⟩
  · simp [tips,length,before.1]
  · simp [tips,tip]
  · rw [height,position,length]
  · rw [← plans]
    exact fun _ => (InventoryFold.commit fold).2

theorem reached (pre : safe s) (ok : LogReplay.replay (step a) s fs = some t) :
    safe t ∧ t.cursor.log.len = s.cursor.log.len+fs.length := by
  induction fs generalizing s with
  | nil => cases ok; exact ⟨pre,rfl⟩
  | cons f fs ih =>
    obtain ⟨m,left,right⟩ :=
      LogReplay.committedPrefixes _ s t (before:=[f]) (after:=fs) ok
    obtain ⟨invariant,length⟩ := preserved pre (f:=f) left
    obtain ⟨done,size⟩ := ih invariant right
    refine ⟨done,?_⟩
    rw [size,length,List.length_cons]
    omega

theorem atPrefix (ok : LogReplay.replay (step a) empty (fs ++ suffix) = some t) :
    ∃ s, LogReplay.replay (step a) empty fs = some s ∧ safe s ∧
      s.cursor.log.len = fs.length ∧ LogReplay.replay (step a) s suffix = some t := by
  obtain ⟨s,left,right⟩ := LogReplay.committedPrefixes _ _ _ ok
  obtain ⟨valid,len⟩ := reached initial left
  exact ⟨s,left,valid,by simpa [empty,LogOrder.genesis] using len,right⟩

theorem recovery (valid : LogReplay.Valid (step a) empty fs cp)
    (ok : LogReplay.restore (step a) cp fs = some s) (live : fs ≠ []) :
    EffectBatch.safe s.jobs ∧ InventoryCut.admitted (InventoryFold.materialize s.inventory s.plans) = true := by
  rw [LogReplay.checkpoint valid] at ok
  obtain ⟨safety,len⟩ := reached initial ok
  refine ⟨safety.2.2.2.1,safety.2.2.2.2 ?_⟩
  rw [len]
  have := List.length_pos_iff.mpr live
  omega

theorem sameFrame (ok : step a s f = some t) :
    ∃ v steps,
      CheckedFrame.read f.hash f.src = some v ∧
      FrameSelectors.batch s.index v.data.entries = some steps ∧
      (steps.map SlotAuthority.Step.uses).Pairwise (fun x y =>
        FrameIndependence.independent x y = true) ∧
      projected v = true ∧
      InventoryFold.propose s.inventory v.fields.ordinal v.data.entries f.plans = some t.inventory ∧
      ∃ es, effects f v = some es ∧ EffectBatch.commit s.jobs (v.fields.ordinal,es) = some t.jobs := by
  obtain ⟨v,read,_,_,out⟩ := bound ok
  obtain ⟨gate,_,fold,⟨steps,cells⟩,jobs⟩ := checked out
  exact ⟨v,steps,read,cells,(FrameSelectors.independentAtCut cells).2.2,gate,fold,jobs⟩

#print axioms measured
#print axioms joined
#print axioms checked
#print axioms endpoints
#print axioms initial
#print axioms bound
#print axioms preserved
#print axioms reached
#print axioms atPrefix
#print axioms recovery
#print axioms sameFrame

end Wvn.AdmissionView
