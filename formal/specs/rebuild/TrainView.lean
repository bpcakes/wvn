import QueueAdmissionFence
import QueueJournal
import QueueDisclosure

/- PS-PROJ-06/08. For an admitted prefix the same disclosed slots determine
   the local credentials, active parents and stop markers. The issuer index
   and denials are global control observations at the named pre-frame cut. -/
namespace Wvn.TrainView
open QueueJournal (State items step)
open AuthorizedView (Frame)
open QueueDisclosure (Keys Registry own once)
open EntryMerkle (Item disclose)
open BundleScope (visible)
open WireCbor (Data)
open LogReplay (replay)

variable {s t : State} {f : Frame}

def keys (r : String) (s : State) := own r s.auth.view.index.admissions

theorem signed (ok : step a s f = some t)
    (wire : (LogSchemas.parts f.raw).bind items = some es) :
    QueueDisclosure.disclosed r s.auth.view.index.issuers (keys r s) es =
      some (keys r t) := by
  obtain ⟨v,read,_,_,_,advance⟩ := AuthorizedView.oneFrame (QueueJournal.components ok).1
  have parsed := (CheckedFrame.checked read).1
  change LogSchemas.parts f.raw = some v.data at parsed
  rw [parsed,Option.bind_some] at wire
  have next : ∃ xs, FrameSelectors.batch s.auth.view.index v.data.entries = some xs ∧
        t.auth.view.index = xs.foldl (fun u x => x.effect u) s.auth.view.index := by
    simp [AdmissionView.advance,guard,Option.bind_eq_some_iff] at advance
    obtain ⟨_,xs,sel,_,_,_,_,_,_,out⟩ := advance
    rw [← out]
    exact ⟨xs,sel,rfl⟩
  obtain ⟨xs,sel,same⟩ := next
  unfold keys
  rw [same]
  exact QueueDisclosure.batch sel wire r

theorem bundle (ok : step a s f = some t)
    (bound : ScopeDisclosure.Bound f.hash c alg n es ss)
    (packet : ScopeDisclosure.cells f.hash c alg (some r) n ss = some ns)
    (wire : (LogSchemas.parts f.raw).bind items = some es) :
    (ss.filterMap ScopeDisclosure.reveal).foldlM
      (once s.auth.view.index.issuers) (keys r s) = some (keys r t) := by
  rw [ScopeDisclosure.exactProjection bound packet]
  exact signed ok wire

def replayKeys (q : Keys) (blocks : List (Registry × List Item)) :=
  blocks.foldlM (fun u x => x.2.foldlM (once x.1) u) q

inductive Disclosed (r : String) (a : SequenceWire.Digest) :
    State → List Frame → State → List (Registry × List Item) → Prop
  | start {st : State} : Disclosed r a st [] st []
  | next {st mid final : State} {fr : Frame} : step a st fr = some mid →
      (LogSchemas.parts fr.raw).bind items = some es →
      Disclosed r a mid fs final bs →
      Disclosed r a st (fr::fs) final ((st.auth.view.index.issuers,es.filter (visible (some r)))::bs)

theorem history (r : String) (ok : replay (step a) s fs = some t) :
    ∃ blocks, Disclosed r a s fs t blocks := by
  induction fs generalizing s with
  | nil => cases Option.some.inj ok; exact ⟨_,.start⟩
  | cons f fs ih =>
    obtain ⟨u,h,tl⟩ := LogReplay.committedPrefixes (step a) s t
      (before := [f]) (after := fs) ok
    change step a s f = some u at h
    obtain ⟨_,_,es,_,parsed,enc,_⟩ := QueueJournal.components h
    have wire : (LogSchemas.parts f.raw).bind items = some es := by
      rw [parsed,Option.bind_some,enc]
    obtain ⟨_,rest⟩ := ih tl
    exact ⟨_,.next h wire rest⟩

theorem credentials (d : Disclosed r a s fs t bs) :
    replayKeys (keys r s) bs = some (keys r t) := by
  induction d with
  | start => rfl
  | next ok wire _ ih =>
    have h := signed (r := r) ok wire
    unfold QueueDisclosure.disclosed at h
    unfold replayKeys
    rw [List.foldlM_cons]
    simp only [h]
    exact ih

def linked (es : List Item) := ∀ e ∈ es, disclose e.body = some e

theorem decoded {ds : List Data} (raw : ds.mapM disclose = some es) :
    linked es := by
  induction ds generalizing es with
  | nil => simp at raw; simp [linked,raw]
  | cons d ds ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at raw
    obtain ⟨e,good,tail,seen,rfl⟩ := raw
    rw [linked,List.forall_mem_cons]
    refine ⟨?_,ih seen⟩
    unfold disclose at good
    split at good
    · simp [Option.bind_eq_some_iff] at good
      obtain ⟨r,h,rfl⟩ := good
      simp [disclose,h]
    · contradiction

theorem prefixes (ok : replay (step a) s fs = some t) (valid : linked s.tape.items) :
    linked t.tape.items := by
  induction fs generalizing s with
  | nil => cases Option.some.inj ok; exact valid
  | cons f fs ih =>
    obtain ⟨u,h,tl⟩ := LogReplay.committedPrefixes (step a) s t
      (before := [f]) (after := fs) ok
    change step a s f = some u at h
    obtain ⟨_,_,es,_,parsed,enc,commands,_⟩ := QueueJournal.components h
    apply ih tl
    have rows := TrainReplay.frozen (QueueJournal.train h parsed enc commands)
    rw [rows.2.1]
    exact fun e m => (List.mem_append.mp m).elim (valid e) (decoded enc e)

theorem hidden {e : Item} (seen : disclose e.body = some e)
    (miss : visible (some r) e = false) :
    DependencyCut.advance ledger (r,b) z e.body = some z := by
  have foreign : ∀ repo tag args,
      e.body = .array [.text repo,tag,args] → repo ≠ r := by
    intro repo t fs eq same
    subst r
    rw [eq] at seen
    simp [disclose,SequenceWire.readString] at seen
    subst e
    simp [visible] at miss
  generalize e.body = raw at foreign ⊢
  unfold DependencyCut.advance
  split
  · have diff := foreign _ _ _ rfl
    simp [diff]
  · rfl

theorem branch (well : linked es) (r b : String) (z : ReleaseLineage.State) :
    ((es.filter (visible (some r))).map BundleScope.Entry.body).foldlM
      (DependencyCut.advance ledger (r,b)) z =
    (es.map BundleScope.Entry.body).foldlM (DependencyCut.advance ledger (r,b)) z := by
  induction es generalizing z with
  | nil => rfl
  | cons e es ih =>
    have h := well e (by simp)
    specialize ih (fun x mem => well x (List.mem_cons_of_mem _ mem))
    by_cases active : visible (some r) e = true
    · simp only [List.filter_cons,active,if_true,List.map_cons,List.foldlM_cons,ih]
    · have off := hidden (ledger := ledger) (b := b) (z := z) h (Bool.eq_false_iff.mpr active)
      simp [active,List.foldlM_cons,off,ih]

theorem live (well : linked es) :
    QueueLineage.active ledger (es.filter (visible (some r))) (QueueLanding.prior r past) r b c =
      QueueLineage.active ledger es past r b c := by
  unfold QueueLineage.active QueueLineage.atBranch
  rw [branch well]
  have same (rows : List ReleaseLineage.Member) :
      QueueLineage.eligible (QueueLanding.prior r past) r b c rows =
        QueueLineage.eligible past r b c rows := by
    apply Bool.eq_iff_iff.mpr
    rw [QueueLineage.member,QueueLineage.member]
    constructor
    · rintro ⟨x,m,rest⟩
      exact ⟨x,(List.mem_filter.mp m).1,rest⟩
    · rintro ⟨x,m,repo,rest⟩
      exact ⟨x,List.mem_filter.mpr ⟨m,by simp [repo]⟩,repo,rest⟩
  simp only [same]

theorem permit (p : QueueCohort.Position) :
    QueuePermit.permit book (own p.repo q) (QueueProjection.localRows p.repo rows) p =
      QueuePermit.permit book q rows p := by
  simp only [QueuePermit.permit,QueueLanding.permission,QueueDisclosure.sameSite,
    QueueLanding.sameLookup (p := p) (r := p.repo) rfl]

theorem parent (well : linked es) (p : QueueCohort.Position) :
    QueueLineage.ordered ledger (es.filter (visible (some p.repo))) (QueueCut.view p.repo state) p =
      QueueLineage.ordered ledger es state p := by
  simp only [QueueLineage.ordered,QueueCut.view,QueueLanding.sameLookup (p := p) (r := p.repo) rfl,
    live well]

-- Joint comparison at an actual prefix, including the empty history.
theorem atCut (ok : replay (step a) {} fs = some t)
    (p : QueueCohort.Position) :
    ∃ blocks, Disclosed p.repo a {} fs t blocks ∧
      ∃ q, replayKeys [] blocks = some q ∧
        QueuePermit.permit t.auth.book q (QueueCut.view p.repo t.queue).live p =
          QueuePermit.permit t.auth.book t.auth.view.index.admissions t.queue.live p ∧
        QueueLineage.ordered t.tape.ledger (t.tape.items.filter (visible (some p.repo)))
            (QueueCut.view p.repo t.queue) p = QueueLineage.ordered t.tape.ledger t.tape.items t.queue p := by
  obtain ⟨blocks,opened⟩ := history p.repo ok
  have well := prefixes ok (by simp [linked])
  exact ⟨blocks,opened,keys p.repo t,credentials opened,permit p,parent well p⟩

theorem hold (es : List Item) :
    QueueLineage.hold (es.filter (visible (some r))) r c = QueueLineage.hold es r c := by
  unfold QueueLineage.hold
  generalize QueueLineage.Hold.free = z
  induction es generalizing z with
  | nil => rfl
  | cons e es ih =>
    by_cases v : visible (some r) e = true
    · simp [v,ih]
    · have other : e.scope ≠ some r := by
        intro same
        simp [visible,same] at v
      simp [v,other,ih]

theorem prerequisite (well : linked es) (x : QueueProjection.Row) :
    QueueLineage.admit ledger (es.filter (visible (some x.repo))) (QueueCut.view x.repo state) x =
      QueueLineage.admit ledger es state x := by
  simp only [QueueLineage.admit,hold,QueueAdmissionFence.localEntry]
  simp only [QueueCut.view,live well]

theorem admission (well : linked es) (x : QueueProjection.Row) :
    QueuePermit.mayEnter ledger (es.filter (visible (some x.repo))) (QueueCut.view x.repo state)
        (records.filter fun y : QueueOrigin.Record => y.repo == x.repo) x aut en =
      QueuePermit.mayEnter ledger es state records x aut en := by
  have same : QueueLineage.ever (QueueCut.view x.repo state).past x.repo =
      QueueLineage.ever state.past x.repo := by
    simp [QueueCut.view,QueueLineage.ever,QueueLanding.prior,List.filter_filter]
  have headers : QueueOrigin.links (records.filter fun y : QueueOrigin.Record => y.repo == x.repo)
      x.repo x.change = QueueOrigin.links records x.repo x.change := by
    simp [QueueOrigin.links,List.filter_filter]
    congr 2
    funext y
    by_cases ok : y.repo = x.repo <;> simp [ok]
  have stopped : QueuePermit.stopped (es.filter (visible (some x.repo))) x =
      QueuePermit.stopped es x :=
    QueueStop.visibleOnly (k := QueuePermit.site x)
  simp only [QueuePermit.mayEnter,hold,prerequisite well,same,headers,stopped]

theorem resume (r : String) (ok : replay (step a) {} (pre ++ post) = some t) :
    ∃ snap front tail,
      Disclosed r a {} pre snap front ∧ Disclosed r a snap post t tail ∧
      replayKeys [] front = some (keys r snap) ∧
      replayKeys (keys r snap) tail = some (keys r t) ∧
      replayKeys [] (front ++ tail) = some (keys r t) := by
  obtain ⟨mid,fst,snd⟩ := LogReplay.committedPrefixes _ _ _ ok
  obtain ⟨xs,left⟩ := history r fst
  obtain ⟨ys,right⟩ := history r snd
  have stop : replayKeys [] xs = some (keys r mid) := credentials left
  have cont := credentials right
  refine ⟨_,_,_,left,right,stop,cont,?_⟩
  unfold replayKeys at *
  rw [List.foldlM_append,stop]
  exact cont

-- The executable comparison keeps the separately derived local queues
-- and credentials. It never replaces a local observation with the full one.
def compareStep (a : SequenceWire.Digest) (r : String)
    (u : State × QueueCut.State × Keys) (f : Frame) :
    Option (State × QueueCut.State × Keys) := do
  let next ← step a u.1 f
  let branch ← QueueJournal.localStep r u.2.1 f
  let es ← (LogSchemas.parts f.raw).bind items
  let visibleKeys ← QueueDisclosure.disclosed r u.1.auth.view.index.issuers u.2.2 es
  return (next,branch,visibleKeys)

def paired (r : String) (s : State) := (s, QueueCut.view r s.queue, keys r s)

theorem one (r : String) (ok : step a s f = some t) :
    compareStep a r (paired r s) f = some (paired r t) := by
  obtain ⟨_,_,es,_,parsed,enc,_⟩ := QueueJournal.components ok
  have wire : (LogSchemas.parts f.raw).bind items = some es := by
    rw [parsed,Option.bind_some,enc]
  have localEq := QueueJournal.localObservation (r := r) ok
  simp [compareStep,paired,ok,localEq,wire,signed (r := r) ok wire]

theorem compared (r : String) (ok : replay (step a) s fs = some t) :
    replay (compareStep a r) (paired r s) fs = some (paired r t) := by
  induction fs generalizing s with
  | nil => cases Option.some.inj ok; rfl
  | cons f fs ih =>
    obtain ⟨mid,hd,tl⟩ := LogReplay.committedPrefixes (step a) s t
      (before := [f]) (after := fs) ok
    change step a s f = some mid at hd
    have eq := LogReplay.append (compareStep a r) (paired r s) [f] fs
    change replay _ _ _ = (compareStep a r (paired r s) f).bind _ at eq
    rw [one r hd] at eq
    exact eq.trans (ih tl)

theorem accepted {u v : State × QueueCut.State × Keys}
    (ok : replay (compareStep a r) u fs = some v) :
    replay (step a) u.1 fs = some v.1 := by
  induction fs generalizing u with
  | nil => cases Option.some.inj ok; rfl
  | cons f fs ih =>
    obtain ⟨mid,hd,tl⟩ := LogReplay.committedPrefixes (compareStep a r) u v
      (before := [f]) (after := fs) ok
    change compareStep a r u f = some mid at hd
    have first : step a u.1 f = some mid.1 := by
      simp [compareStep,Option.bind_eq_some_iff] at hd
      obtain ⟨_,yes,_,_,_,_,_,_,rfl⟩ := hd
      exact yes
    have eq := LogReplay.append (step a) u.1 [f] fs
    change replay _ _ _ = (step a u.1 f).bind _ at eq
    rw [first] at eq
    exact eq.trans (ih tl)

-- A retraction can consult a strictly later tag 20. Require the exact
-- first-pass bytes for this replay, including the suffix. Agreement just
-- up to the retraction cannot distinguish a later erase from a missing file.
def rebuild (a : SequenceWire.Digest) (r : String) (fs : List Frame) :
    Option (State × QueueCut.State × Keys) := do
  let raw := fs.map Frame.raw
  guard (fs.all (fun fr => fr.openings.all fun o => decide (o.2.raw = raw)))
  replay (compareStep a r) (paired r {}) fs

theorem sameHistory {fs : List Frame} (ok : rebuild a r fs = some u) :
    replay (step a) {} fs = some u.1 ∧
    ∀ fr ∈ fs, ∀ o ∈ fr.openings, CheckHistory.read 0 (fs.map Frame.raw) = some o.2.history := by
  simp [rebuild,guard,Option.bind_eq_some_iff,List.all_eq_true] at ok
  refine ⟨accepted ok.2,?_⟩
  intro fr h o m
  rw [← ok.1 fr h o.1.1 o.1.2 o.2 m]
  exact o.2.decoded

#print axioms sameHistory
#print axioms signed
#print axioms bundle
#print axioms history
#print axioms credentials
#print axioms decoded
#print axioms prefixes
#print axioms hidden
#print axioms branch
#print axioms live
#print axioms permit
#print axioms parent
#print axioms atCut
#print axioms hold
#print axioms prerequisite
#print axioms admission
#print axioms resume
#print axioms one
#print axioms compared
#print axioms accepted

end Wvn.TrainView
