import AuthorizedView

/- PS-MUT-CHK-01. Every logical replacement is justified by an exact
   earlier signed tombstone in this history. Identify the frame and
   the slot, and check its Runner authority at that earlier cut. -/
namespace Wvn.RetryProvenance
open WireCbor (Data)
open EffectJournal (Ticket Event)
open SequenceWire (Digest)
open AuthorizedView (State Frame step input jobCut)
open LogReplay (replay)

variable {s t : State} {f : Frame}

def appeared (s t : State) (e : Event) :=
  e ∈ t.view.jobs.prior ∧ e ∉ s.view.jobs.prior

theorem origin (ok : replay (step a) {} fs = some t) (m : e ∈ t.view.jobs.prior) :
    ∃ before g after left right, fs = before ++ g :: after ∧
      replay (step a) {} before = some left ∧ step a left g = some right ∧
      appeared left right e := by
  rw [← List.reverse_reverse fs] at ok ⊢
  generalize fs.reverse = backwards at ok ⊢
  induction backwards generalizing t with
  | nil => cases ok; contradiction
  | cons f rev ih =>
    rw [List.reverse_cons] at ok ⊢
    obtain ⟨mid,hd,tl⟩ := LogReplay.committedPrefixes _ _ _ ok
    by_cases h : e ∈ mid.view.jobs.prior
    · obtain ⟨xs,g,ys,l,r,eq,left,right,new⟩ := ih h hd
      exact ⟨xs,g,ys ++ [f],l,r,by simp [eq],left,right,new⟩
    · exact ⟨rev.reverse,f,[],mid,t,rfl,hd,tl,m,h⟩

theorem slot {xs : List Data} {ys : List (Option Event)} {j : Data → Option (Option Event)}
    (ok : xs.mapM j = some ys) (m : e ∈ ys.filterMap id) :
    ∃ x ∈ xs, j x = some (some e) := by
  induction xs generalizing ys with
  | nil => simp at ok; subst ys; contradiction
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨y,h,tail,rest,rfl⟩ := ok
    cases y with
    | none =>
      obtain ⟨z,mem,hit⟩ := ih rest (by simpa using m)
      exact ⟨z,List.mem_cons_of_mem _ mem,hit⟩
    | some w =>
      simp at m
      rcases m with same | prior
      · subst w; exact ⟨x,.head _,h⟩
      obtain ⟨z,mem,hit⟩ := ih rest (by simpa using prior)
      exact ⟨z,List.mem_cons_of_mem _ mem,hit⟩

theorem current (ok : step a s f = some t) (new : appeared s t e) :
    ∃ (v : CheckedFrame.Verified) (events : List Event),
      v.fields.ordinal = s.view.cursor.log.len ∧ EffectBatch.time e = v.fields.ordinal ∧
      PrefixJobs.step (jobCut s f v.fields) s.attempts v.data.entries = some t.attempts ∧
      CheckedFrame.read f.hash ⟨v.fields.root.alg,f.raw,t.book.seeds⟩ = some v ∧
      AdmissionView.effects (input s f v.fields.root.alg t.book) v = some events ∧
      e ∈ events ∧ EffectBatch.commit s.view.jobs (v.fields.ordinal,events) = some t.view.jobs := by
  obtain ⟨v,read,_,jobs,clock,advance⟩ := AuthorizedView.oneFrame ok
  obtain ⟨_,ord,_⟩ := WriterAuthority.ordered (ClockAuthority.joined clock).1
  obtain ⟨events,source,batch⟩ := (AdmissionView.checked advance).2.2.2.2
  have proof := batch
  simp [EffectBatch.commit] at proof
  have active := new.1
  rw [← proof.2] at active
  have member : e ∈ events := by
    simpa [new.2] using active
  have date := ((EffectBatch.checked.mp proof.1.2.2.2).2 e member).1
  exact ⟨v,events,(LogOrder.onTip ord).1,date,jobs,read,source,member,batch⟩

theorem external (ok : step a s f = some t) (new : appeared s t (.issue n b))
    (previous : Event.issue i q ∈ s.view.jobs.prior) (same : q.effect = b.effect)
    (safe : AuthorizedView.safe s) :
    ∃ j, i < j ∧ j < n ∧ Event.settle j q 3 ∈ s.view.jobs.prior := by
  obtain ⟨_,_,_,_,_,_,_,m,commit⟩ := current ok new
  obtain ⟨j,lt,done⟩ := (EffectJournal.replacement (EffectBatch.atCut commit m) previous same).2
  exact ⟨j,safe.1.2.2.2.1.2.2 _ _ _ previous _ done,lt,done⟩

theorem decode (hit : EffectJournal.read h n entry evidence = some (.settle j key 3)) :
    ∃ r tag first o other q added raw msg req,
      RecordCbor.decode entry = some (.array [r,tag,.array [first,o,.nat 3,other,q,added]]) ∧
      evidence = some raw ∧ RecordCbor.decode raw = some msg ∧
      ColdJob.authorized h o q 3 msg = some req ∧ EffectJournal.ticket req = some key := by
  simp [EffectJournal.read,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,x,decoded,k,_,cases⟩ := hit
  split at cases
  · simp [Option.bind_eq_some_iff] at cases
  · simp [Option.bind_eq_some_iff] at cases
    obtain ⟨msg,value,r,authorized,k,ticket,_,rfl,rfl⟩ := cases
    exact ⟨_,_,_,_,_,_,_,_,_,_,decoded,rfl,value,authorized,ticket⟩
  · contradiction

theorem located (hit : AdmissionView.job raw n x = some (some (.settle j key 3))) :
    ∃ r d origin other q added sid bytes msg req,
      x = .array [r,.nat 14,.array [d,origin,.nat 3,other,q,added]] ∧
      Digest.read d = some sid ∧ raw.evidence sid = some bytes ∧
      RecordCbor.decode bytes = some msg ∧ ColdJob.authorized raw.hash origin q 3 msg = some req ∧
      EffectJournal.ticket req = some key := by
  simp [AdmissionView.job,RecordEquality.matchesIff,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨b,_,decoded,cases⟩ := hit
  split at cases
  · simp [Option.bind_eq_some_iff] at cases
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,no,_⟩ := decode cases
    contradiction
  · simp [Option.bind_eq_some_iff] at cases
    obtain ⟨sid,d,bdy,op,_,done⟩ := cases
    obtain ⟨_,_,_,_,_,_,_,_,_,_,shape,pair,find,yes,req⟩ := decode done
    cases Option.some.inj pair
    have eq := Option.some.inj (decoded.symm.trans shape)
    simp only [Data.array.injEq,List.cons.injEq] at eq
    obtain ⟨rfl,rfl,⟨rfl,rfl,rfl⟩,_⟩ := eq
    exact ⟨_,_,_,_,_,_,_,_,_,_,rfl,d,op,find,yes,req⟩
  · simp at cases

def Witness (s : State) (f : Frame) (v : CheckedFrame.Verified) (key : Ticket) :=
  ∃ r d origin other q added sid o bytes raw msg req vk sig,
    Data.array [r,.nat 14,.array [d,origin,.nat 3,other,q,added]] ∈ v.data.entries ∧
    Digest.read d = some sid ∧ PrefixJobs.parse origin = some o ∧
    PrefixJobs.resolve s.book o = some vk ∧ f.fetch sid 8 = some raw ∧
    MemberInput.identify f.hash sid.alg 8 raw = some sid ∧
    JournalCbor.encodeAt 32 (.array [.bytes bytes,sig]) = some raw ∧
    SignatureBinding.accept f.hash f.verify SignatureBinding.settlementDomain
      bytes o.kid vk sig = true ∧
    RecordCbor.decode bytes = some msg ∧ ColdJob.authorized f.hash origin q 3 msg = some req ∧
    EffectJournal.ticket req = some key ∧
    ∃ version inputs reported, msg = .array [version,origin,inputs,
      .array [.nat 3,.array [.nat 1,.nat reported,.flag true]]]

theorem signed (ok : step a s f = some t) (new : appeared s t (.settle j key 3)) :
    ∃ v : CheckedFrame.Verified,
      v.fields.ordinal = s.view.cursor.log.len ∧ v.fields.ordinal = j ∧
      CheckedFrame.read f.hash ⟨v.fields.root.alg,f.raw,t.book.seeds⟩ = some v ∧
      Witness s f v key := by
  obtain ⟨v,es,ord,date,jobs,read,trace,m,_⟩ := current ok new
  obtain ⟨parts,parsed,rfl⟩ := Option.map_eq_some_iff.mp trace
  obtain ⟨x,mem,one⟩ := slot parsed m
  obtain ⟨r,d,o,other,q,extra,sid,bytes,msg,req,rfl,digest,record,body,auth,request⟩ :=
    located one
  obtain ⟨delta,slotOK⟩ := (PrefixJobs.exactFrame jobs).2.2.2.2.2 _ mem
  simp [PrefixJobs.delta,digest,Option.bind_eq_some_iff] at slotOK
  obtain ⟨origin,hit,⟨_,admitted⟩,_⟩ := slotOK
  obtain ⟨_,_,_,_,z,_,_,proof,_⟩ := PrefixJobs.earlier admitted
  obtain ⟨vk,raw,allowed,source,tag,encoded,_,same,valid⟩ := PrefixJobs.inspected proof
  have eq := Option.some.inj (record.symm.trans same)
  subst bytes
  obtain ⟨version,fields,time,tombstone,_⟩ := ColdJob.dispatchBeforeRetry auth
  exact ⟨v,ord,date.symm,read,r,d,o,other,q,extra,sid,origin,_,_,_,_,_,_,
    mem,digest,hit,allowed,source,tag,encoded,valid,body,auth,request,_,_,_,tombstone⟩

-- The exact earlier journal slot is on the *same* authenticated prefix.
-- A stale checkpoint, a later report, or a tombstone for a different
-- dispatch cannot serve as this witness.
theorem afterRestart (valid : LogReplay.Valid (step a) {} fs cp)
    (restored : LogReplay.restore (step a) cp fs = some s)
    (ok : step a s f = some t) (fresh : appeared s t (.issue n b))
    (previous : Event.issue i q ∈ s.view.jobs.prior) (same : q.effect = b.effect) :
    ∃ (before : List Frame) (g : Frame) (after : List Frame) (l r : State)
      (v : CheckedFrame.Verified),
      fs = before ++ g :: after ∧ replay (step a) {} before = some l ∧
      step a l g = some r ∧ v.fields.ordinal = before.length ∧
      i < before.length ∧ before.length < n ∧
      CheckedFrame.read g.hash ⟨v.fields.root.alg,g.raw,r.book.seeds⟩ = some v ∧
      Witness l g v q := by
  rw [LogReplay.checkpoint valid] at restored
  obtain ⟨safety,_⟩ := AuthorizedView.reachable AuthorizedView.initial restored
  obtain ⟨j,lt,gt,earlier⟩ := external ok fresh previous same safety
  obtain ⟨xs,g,ys,l,r,h,pre,issue,added⟩ := origin restored earlier
  obtain ⟨v,ord,date,read,witness⟩ := signed issue added
  have size := (AuthorizedView.reachable AuthorizedView.initial pre).2
  have length : v.fields.ordinal = xs.length := by
    rw [ord,size]
    simp [AdmissionView.empty,LogOrder.genesis]
  rw [← date,length] at lt gt
  exact ⟨xs,g,ys,l,r,v,h,pre,issue,length,lt,gt,read,witness⟩

#print axioms origin
#print axioms slot
#print axioms current
#print axioms external
#print axioms decode
#print axioms located
#print axioms signed
#print axioms afterRestart

end Wvn.RetryProvenance
