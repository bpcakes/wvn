import CheckedFrame

/- End-to-end T02 projection of mixed committed frames. The first header
   must match an external anchor. The hash interface accepts exact type,
   domain and bytes. A legal history also needs each other group's guards.
   This projection allows *more* interleavings than any such history. -/
namespace Wvn.SequenceBridge
open CheckedFrame SequenceWire SequenceFold SequenceOrder
open EntryMerkle (Hash)

structure Result where
  frames : List Verified
  cursor : LogOrder.Cursor
  view : View

def batches (frames : List Verified) := frames.map Verified.batch
def ledger (res : Result) := (batches res.frames).flatten

def first (fs : List Verified) := fs.head?.map Verified.id

def run (hash : Hash) (anchor : Digest) (sources : List Source) : Option Result := do
  let fs ← sources.mapM (CheckedFrame.read hash)
  guard (first fs = some anchor)
  let c ← LogReplay.replay LogOrder.step LogOrder.genesis (fs.map Verified.order)
  let v ← history empty (batches fs)
  return ⟨fs,c,v⟩

variable {hash : Hash} {sources : List Source}

theorem runs (ok : run hash anchor sources = some r) :
    sources.mapM (CheckedFrame.read hash) = some r.frames ∧
    first r.frames = some anchor ∧
    LogReplay.replay LogOrder.step LogOrder.genesis (r.frames.map Verified.order) = some r.cursor ∧
    history empty (batches r.frames) = some r.view := by
  simp only [run,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨fs,parsed,_,check,c,order,v,view,out⟩ := ok
  cases Option.some.inj out
  exact ⟨parsed,by split at check <;> first | assumption | contradiction,order,view⟩

theorem lengths (ok : sources.mapM (CheckedFrame.read hash) = some frames) :
    frames.length = sources.length ∧
    ∀ f ∈ frames, ∃ src ∈ sources, CheckedFrame.read hash src = some f := by
  induction sources generalizing frames with
  | nil => simp at ok; simp [ok]
  | cons s ss ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨v,hv,vs,hvs,rfl⟩ := ok
    obtain ⟨len,reads⟩ := ih hvs
    refine ⟨congrArg Nat.succ len,?_⟩
    intro f m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨s,List.mem_cons_self,hv⟩
    · obtain ⟨src,mem,read⟩ := reads f m
      exact ⟨src,List.mem_cons_of_mem _ mem,read⟩

theorem cursorAtEnd (ok : run hash anchor sources = some r) :
    r.cursor.len = sources.length := by
  obtain ⟨input,_,order,_⟩ := runs ok
  rw [LogOrder.cursorLength _ order,List.length_map,(lengths input).1]
  simp [LogOrder.genesis]

theorem historyExact (ok : run hash anchor sources = some r) (k : Counter) :
    (ledger r).filterMap (pick k) = List.range' 1 (r.view.seq k) ∧ r.view.seq k < LogBounds.M :=
  exactHistory (runs ok).2.2.2 k

theorem counted {fs : List Verified}
    (all : ∀ f ∈ fs, ∃ src ∈ sources, CheckedFrame.read hash src = some f) :
    (batches fs).flatten.length = (fs.map (fun v => v.order.tags.count 19)).sum := by
  induction fs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨_,_,accepted⟩ := all v List.mem_cons_self
    have tail := ih fun f m => all f (List.mem_cons_of_mem _ m)
    simp only [batches,List.map_cons,List.flatten_cons,List.length_append,
      List.sum_cons,(allSlots accepted).1]
    exact congrArg (_ + ·) tail

theorem everyOccurrence (ok : run hash anchor sources = some r) :
    (ledger r).length = (r.frames.map (fun v => v.order.tags.count 19)).sum :=
  counted (lengths (runs ok).1).2

def effect : Event → Option Effect
  | .issue _ => none
  | .record x => some x

theorem effects (ok : SequenceFold.replay s xs = some t) :
    t.effects.reverse = s.effects.reverse ++ xs.filterMap effect := by
  induction xs generalizing s with
  | nil => simp [SequenceFold.replay,LogReplay.replay] at ok; simp [ok]
  | cons a xs ih =>
    obtain ⟨m,first,tail⟩ := LogReplay.committedPrefixes apply s t (before := [a]) (after := xs) ok
    rw [ih tail]
    obtain ⟨_,_,_,rfl⟩ := commit.mp (show apply s a = some m from first)
    cases a <;> simp [publish,effect]

theorem exactEffects (ok : run hash anchor sources = some r) :
    r.view.effects.reverse = (ledger r).filterMap effect := by
  have hist := (runs ok).2.2.2
  rw [flatten] at hist
  simpa [empty,ledger] using effects hist

theorem idemRetained (ok : SequenceFold.replay s xs = some t) (m : a ∈ xs) :
    t.idem (identity a) = some a := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem m
  obtain ⟨u,_,rest⟩ := LogReplay.committedPrefixes apply s t ok
  obtain ⟨v,head,tail⟩ := LogReplay.committedPrefixes apply u t (before := [a]) (after := post) rest
  exact replayStable tail (retained (show apply u a = some v from head)).1

theorem noRetry (ok : run hash anchor sources = some r)
    (m : a ∈ ledger r) (same : identity b = identity a) : apply r.view b = none := by
  have hist := (runs ok).2.2.2
  rw [flatten] at hist
  have stored := idemRetained hist m
  simp [apply,same,stored]

theorem resume (ok : run hash anchor sources = some r)
    (valid : LogReplay.Valid SequenceOrder.step empty (batches r.frames) cp) :
    LogReplay.restore SequenceOrder.step cp (batches r.frames) = some r.view :=
  (LogReplay.checkpoint valid).trans (runs ok).2.2.2

#print axioms runs
#print axioms lengths
#print axioms cursorAtEnd
#print axioms historyExact
#print axioms counted
#print axioms everyOccurrence
#print axioms effects
#print axioms exactEffects
#print axioms idemRetained
#print axioms noRetry
#print axioms resume

end Wvn.SequenceBridge
