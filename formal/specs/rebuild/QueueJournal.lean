import QueuePacket
import FrameProjection
import AuthorizedView
import TrainReplay

/- PS-PROJ-00. One authenticated frame drives the timing, inventory,
   authority, job, queue, sequence and bundle observations. The queue
   is derived from the same raw slots and RevisionHeaders, never a
   separately supplied list of intended exits. Domain guards on the
   underlying requests (e.g. CheckFailed evidence) are separate.
   MergeConflict and retraction evidence are checked during replay. -/
namespace Wvn.QueueJournal
open SequenceWire (Digest)
open AuthorizedView (Frame)
open LogReplay (replay)
open QueuePacket (collect)
open QueueCut (Block view scope)
open EntryMerkle (Item disclose)

structure State where
  auth : AuthorizedView.State := {}
  queue : QueueCut.State := ⟨[],[],[]⟩
  seq : SequenceFold.View := SequenceFold.empty
  branches : BranchProtection.Roster := {}
  tape : TrainReplay.Tape := {}

def items (p : LogSchemas.Parts) := p.entries.mapM disclose

def step (anchor : Digest) (s : State) (f : Frame) : Option State := do
  let auth ← AuthorizedView.step anchor s.auth f
  let p ← LogSchemas.parts f.raw
  let es ← items p
  let b ← collect f.hash f.fetch es
  let queue ← QueueCut.replay f.hash s.queue [b]
  let seq ← SequenceFold.replay s.seq (FrameProjection.events p)
  let branches ← p.entries.foldlM BranchProtection.observe s.branches
  let tape ← TrainReplay.advance s.auth.view.cursor.log.len f.openings f.hash f.fetch s.tape s.queue s.auth.book
    s.auth.view.index s.branches es b
  return ⟨auth,queue,seq,branches,tape⟩

-- Executable projection. This reads only selected entries. The
-- independent packet proof below connects it to authenticated cells.
def localStep (r : String) (s : QueueCut.State) (f : Frame) : Option QueueCut.State := do
  let p ← LogSchemas.parts f.raw
  let es ← items p
  let b ← collect f.hash f.fetch (es.filter (BundleScope.visible (some r)))
  return QueueCut.filtered s b

variable {s t : State} {f : Frame}

theorem components (ok : step a s f = some t) :
    AuthorizedView.step a s.auth f = some t.auth ∧
    ∃ p es b, LogSchemas.parts f.raw = some p ∧ items p = some es ∧
      collect f.hash f.fetch es = some b ∧ QueueCut.replay f.hash s.queue [b] = some t.queue ∧
      SequenceFold.replay s.seq (FrameProjection.events p) = some t.seq := by
  simp [step,Option.bind_eq_some_iff] at ok
  obtain ⟨_,auth,p,parse,es,decoded,b,commands,_,transition,_,order,_,_,_,_,rfl⟩ := ok
  exact ⟨auth,_,_,_,parse,decoded,commands,transition,order⟩

theorem branchCut (ok : step a s f = some t) (wire : LogSchemas.parts f.raw = some p) :
    p.entries.foldlM BranchProtection.observe s.branches = some t.branches := by
  simp [step,wire,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,branch,_,_,rfl⟩ := ok
  exact branch

theorem train (ok : step a s f = some t) (wire : LogSchemas.parts f.raw = some p)
    (decoded : items p = some es) (action : collect f.hash f.fetch es = some b) :
    TrainReplay.advance s.auth.view.cursor.log.len f.openings f.hash f.fetch s.tape s.queue s.auth.book s.auth.view.index
      s.branches es b = some t.tape := by
  simp [step,wire,decoded,action,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,seen,rfl⟩ := ok
  exact seen

-- Even a filtered reader sees the release needed for a later automatic
-- admission. The constraint comes from the earlier wire fields, with no
-- assumption about the number or authors of intervening publications.
theorem visibleRelease (ok : step a s f = some t) (wire : LogSchemas.parts f.raw = some p)
    (decoded : items p = some es) (commands : collect f.hash f.fetch es = some b)
    (present : x ∈ b.fresh) (automatic : TrainReplay.autonomous es x = true)
    (prior : s.tape.items = pre ++ e :: tail) (own : e.scope = some x.repo)
    (raw : e.body = .array [.text x.repo,.nat 16,.array
      (.array [.nat 0,.array [.nat n,.text x.branch,.text x.change,d,parent,group]]::args)])
    (caller : QueueStop.writer args = false) (declared : parent ≠ .null ∨ group ≠ .null) :
    ∃ y ∈ tail.filter (BundleScope.visible (some x.repo)),
      QueueStop.action (QueuePermit.site x) y = .enter false ∨
      QueueStop.action (QueuePermit.site x) y = .land := by
  have grant := (TrainReplay.frozen (train ok wire decoded commands)).1
  have tagged := (QueueStop.callerEnqueue (k := QueuePermit.site x) own raw caller).mpr declared
  obtain ⟨y,mem,release⟩ := TrainReplay.requiresRelease grant present automatic prior tagged
  have same : y.scope = some x.repo := by
    by_cases h : y.scope = some x.repo
    · exact h
    · simp [QueueStop.action,QueuePermit.site,h] at release
  exact ⟨y,List.mem_filter.mpr ⟨mem,by simp [BundleScope.visible,same]⟩,release⟩

theorem eviction (ok : step a s f = some t) (wire : LogSchemas.parts f.raw = some p)
    (decoded : items p = some es) (present : e ∈ es)
    (evict : e.body = .array [.text repo,.nat 16,.array (.array [.nat 2,
      .array [.text branch,.text change,.nat k,.array [.nat 0,.array [d]]]]::xs)]) :
    EvictionProof.decision s.auth.view.cursor.log.len f.openings
      (s.tape.items.map BundleScope.Entry.body) s.queue.live repo branch change k d = some true := by
  obtain ⟨_,_,_,b,pr,de,co,_⟩ := components ok
  cases Option.some.inj (pr.symm.trans wire)
  cases Option.some.inj (de.symm.trans decoded)
  have allow := TrainReplay.conflicts (train ok pr de co) present
  rw [evict] at allow
  exact EvictionProof.accepted allow

theorem sameFrame (ok : step a s f = some t) :
    ∃ v : CheckedFrame.Verified,
      CheckedFrame.read f.hash ⟨v.fields.root.alg,f.raw,t.auth.book.seeds⟩ = some v ∧
      ControlPrefix.run f.hash f.verify s.auth.book v.fields.epoch v.fields.clock
        v.data.entries = some t.auth.book ∧
      PrefixJobs.step (AuthorizedView.jobCut s.auth f v.fields)
        s.auth.attempts v.data.entries = some t.auth.attempts ∧
      (∃ selectors, FrameSelectors.batch s.auth.view.index v.data.entries = some selectors) ∧
      InventoryFold.propose s.auth.view.inventory v.fields.ordinal
        v.data.entries f.plans = some t.auth.view.inventory ∧
      SequenceFold.replay s.seq (FrameProjection.events v.data) = some t.seq ∧
      ∃ es b, items v.data = some es ∧ collect f.hash f.fetch es = some b ∧
        QueueCut.replay f.hash s.queue [b] = some t.queue := by
  obtain ⟨auth,p,es,b,parsed,rows,commands,project,order⟩ := components ok
  obtain ⟨v,read,controls,jobs,_,advance⟩ := AuthorizedView.oneFrame auth
  have raw := (CheckedFrame.checked read).1
  change LogSchemas.parts f.raw = some v.data at raw
  have eq := Option.some.inj (parsed.symm.trans raw)
  subst p
  obtain ⟨_,_,inventory,selectors,_⟩ := AdmissionView.checked advance
  exact ⟨v,read,controls,jobs,selectors,inventory,order,_,_,rows,commands,project⟩

theorem localObservation (ok : step a s f = some t) :
    localStep r (view r s.queue) f = some (view r t.queue) := by
  obtain ⟨_,p,es,b,parsed,rows,commands,project,_⟩ := components ok
  simp [localStep,parsed,rows,QueuePacket.selection commands]
  exact QueueCut.observation project

theorem bundle (ok : step a s f = some t)
    (bound : ScopeDisclosure.Bound f.hash c alg n es ss)
    (packet : ScopeDisclosure.cells f.hash c alg (some r) n ss = some ns)
    (wire : (LogSchemas.parts f.raw).bind items = some es) :
    (collect f.hash f.fetch (ss.filterMap ScopeDisclosure.reveal)).map
      (QueueCut.filtered (view r s.queue)) = some (view r t.queue) := by
  obtain ⟨_,p,xs,b,parsed,rows,commands,project,_⟩ := components ok
  rw [parsed,Option.bind_some,rows] at wire
  cases wire
  exact QueuePacket.nextView bound packet commands project

theorem prefixes (ok : replay (step a) s fs = some t) :
    replay (AuthorizedView.step a) s.auth fs = some t.auth ∧
    ∀ r, replay (localStep r) (view r s.queue) fs = some (view r t.queue) := by
  induction fs generalizing s with
  | nil =>
    cases Option.some.inj ok
    exact ⟨rfl,fun _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨mid,hd,tl⟩ := LogReplay.committedPrefixes (step a) s t
      (before := [f]) (after := fs) ok
    change step a s f = some mid at hd
    obtain ⟨auth,filtered⟩ := ih tl
    constructor
    · have h := LogReplay.append (AuthorizedView.step a) s.auth [f] fs
      change replay _ _ _ = (AuthorizedView.step a s.auth f).bind _ at h
      rw [(components hd).1] at h
      exact h.trans auth
    · intro r
      have h := LogReplay.append (localStep r) (view r s.queue) [f] fs
      change replay _ _ _ = (localStep r (view r s.queue) f).bind _ at h
      rw [localObservation hd] at h
      exact h.trans (filtered r)

theorem restart (cut : LogReplay.Valid (step a) s fs cp)
    (ok : replay (step a) s fs = some t) :
    replay (localStep r) (view r cp.value.queue) (fs.drop cp.len) = some (view r t.queue) :=
  (prefixes ((LogReplay.checkpoint cut).trans ok)).2 r

theorem highWater (ok : replay (step a) s fs = some t)
    (run : replay (localStep r) (view r s.queue) fs = some localState) :
    QueueCut.history r localState = QueueCut.history r t.queue := by
  have eq := Option.some.inj (run.symm.trans ((prefixes ok).2 r))
  rw [eq]
  simp [QueueCut.history,view,QueueProjection.localRows,List.filter_filter]

#print axioms components
#print axioms branchCut
#print axioms train
#print axioms visibleRelease
#print axioms eviction
#print axioms sameFrame
#print axioms localObservation
#print axioms bundle
#print axioms prefixes
#print axioms restart
#print axioms highWater

end Wvn.QueueJournal
