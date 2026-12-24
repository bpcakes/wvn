import CheckHistory

/- PS-MUT-CHK-01 and PS-PROJ-05. One accepted prefix supplies every
   ordinal, clock, Runner authorization and taint generation. The caller
   supplies the current evaluation context, published Trees and governing
   policy, and identifies the original physical evidence at each slot.
   A pre-handover job may settle after the writer changes. Classification
   as a Check is specific to the qualification cohort, not ordinary reuse. -/
namespace Wvn.CheckResolution
open CheckHistory
open ReceiptRule (Enrollment enrolled)
open ReceiptBytes (Claim Slot)
open EvidenceClosure (Reader)
open SignatureBinding (Verify)
open ConfiguredCheck (Evidence Decision claims)
open SequenceWire (Digest)
open RetractEpoch (Counts total)

structure Row where
  pos : Position
  entry : ReceiptCut.Entry

structure Proof where
  pos : Position
  raw : ByteArray
  narrow : Row
  parity : Row
  negative : Row

structure Context where
  repo : String
  checkId : String
  policy : Digest
  now : Nat
  candidate : Digest
  scope : Digest
  base : Digest
  baseScope : Digest
  trees : List Digest

def authorized (h : History) (stop : Nat) (x : Row) (g : Enrollment) :=
  recorded h x.pos x.entry && decide (stop ≤ h.length) &&
    RunnerPrefix.reuse (facts h) x.pos.1 stop g && RunnerPrefix.live (facts h) h.length g

def prior (r : Reader) (v : Verify) (h : History) (stop : Nat) (x : Row) :
    Option (Enrollment × Counts) := do
  let (s,c) ← ReceiptCut.checked r v x.entry
  guard (QualificationEvidence.fromCheck s && authorized h stop x (enrolled s c))
  return (enrolled s c,← counts h c.repo c.scope)

def support (r : Reader) (v : Verify) (h : History) (q : Proof) :
    Option (List Enrollment × Evidence) := do
  guard (rawAt h q.pos q.raw)
  let t ← QualificationEvidence.row q.raw
  let (n,i) ← prior r v h q.pos.1 q.narrow
  let (p,j) ← prior r v h q.pos.1 q.parity
  let s ← NegativeControl.slot q.negative.entry
  let g := NegativeControl.grant (QualificationEvidence.target t) s
  guard (authorized h q.pos.1 q.negative g)
  return ([n,p,g],⟨t,i.localGen,j.localGen,q.narrow.entry,q.parity.entry,q.negative.entry⟩)

def includeProof (r : Reader) (v : Verify) (h : History) :
    Option Proof → Option (List Enrollment × Option Evidence)
  | none => some ([],none)
  | some q => do
    let (gs,e) ← support r v h q
    return (gs,some e)

def context (d : Context) (b : Counts) (gs : List Enrollment) (q : Option Evidence) : Decision :=
  ⟨d.repo,d.checkId,d.policy,⟨d.now,d.candidate,d.scope,d.base,d.baseScope,b.epoch,b.localGen,
    gs,[]⟩,d.trees,q⟩

def assess (r : Reader) (v : Verify) (h : History) (d : Context) (x : Row) (q : Option Proof) :
    Option (Slot × Claim) := do
  guard (current h d.now)
  let b ← counts h d.repo d.scope
  let (others,ev) ← includeProof r v h q
  let (s,c) ← ReceiptCut.checked r v x.entry
  guard (authorized h h.length x (enrolled s c))
  claims r v (context d b (enrolled s c :: others) ev) x.entry

variable {v : Verify}

theorem threeCuts (ok : authorized h stop x g = true) :
    recorded h x.pos x.entry = true ∧ x.pos.1 < stop ∧ stop ≤ h.length ∧
      RunnerPrefix.live (facts h) x.pos.1 g = true ∧
      RunnerPrefix.live (facts h) stop g = true ∧ RunnerPrefix.live (facts h) h.length g = true := by
  obtain ⟨⟨⟨slot,lim⟩,both⟩,now⟩ := by simpa only [authorized,Bool.and_eq_true,decide_eq_true_eq] using ok
  obtain ⟨before,early,mid⟩ := RunnerPrefix.both both
  exact ⟨slot,before,lim,early,mid,now⟩

theorem earlier (ok : prior r v h stop x = some (g,n)) :
    ∃ s c, ReceiptCut.checked r v x.entry = some (s,c) ∧ QualificationEvidence.fromCheck s = true ∧
      g = enrolled s c ∧ authorized h stop x g = true ∧ counts h c.repo c.scope = some n := by
  simp [prior,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨s,c,read,⟨job,live⟩,gen,rfl⟩ := ok
  exact ⟨_,_,read,job,rfl,live,gen⟩

theorem guards (ok : support r v h q = some (gs,e)) :
    rawAt h q.pos q.raw = true ∧ QualificationEvidence.row q.raw = some e.row ∧
      e.a = q.narrow.entry ∧ e.b = q.parity.entry ∧ e.c = q.negative.entry ∧
      ∃ n p i j s,
        prior r v h q.pos.1 q.narrow = some (n,i) ∧ prior r v h q.pos.1 q.parity = some (p,j) ∧
        NegativeControl.slot q.negative.entry = some s ∧ i.localGen = e.narrow ∧ j.localGen = e.parity ∧
        let g := NegativeControl.grant (QualificationEvidence.target e.row) s
        gs = [n,p,g] ∧ authorized h q.pos.1 q.negative g = true := by
  simp [support,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨atSlot,t,hit,n,i,a,p,j,b,s,c,yes,rfl,rfl⟩ := ok
  exact ⟨atSlot,hit,rfl,rfl,rfl,_,_,_,_,_,a,b,c,rfl,rfl,rfl,yes⟩

theorem result (ok : assess r v h d x q = some (s,c)) :
    current h d.now = true ∧ s.epoch ≤ x.entry.epoch ∧
      authorized h h.length x (enrolled s c) = true ∧
      ∃ b gs ev, counts h d.repo d.scope = some b ∧ includeProof r v h q = some (gs,ev) ∧
      claims r v (context d b (enrolled s c :: gs) ev) x.entry = some (s,c) := by
  simp [assess,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨now,b,time,gs,ev,data,a,m,read,valid,good⟩ := ok
  obtain ⟨_,_,_,_,_,again,_⟩ := ConfiguredCheck.singleRow good
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans again))
  exact ⟨now,(ReceiptCut.verified read).2.1,valid,_,_,_,time,data,good⟩

theorem covered (ok : assess r v h d x q = some (s,c)) :
    c.scope = d.scope ∧ c.generation = tally (edits h d.repo) d.scope ∧
      ∃ b, counts h d.repo d.scope = some b ∧ c.generation = total b := by
  obtain ⟨_,_,_,b,_,_,gen,_,claim⟩ := result ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,eligible⟩ := ConfiguredCheck.singleRow claim
  have eq : c.generation = total b := (ReceiptRule.taintBound eligible).1
  exact ⟨eligible.2.2.2.2.2.1,eq.trans (snapshot gen),b,gen,eq⟩

theorem invalidated (pre : counts xs d.repo d.scope = some u) (generation : c.generation = total u)
    (later : change ∈ edits ys d.repo) (affected : change.all = true ∨ d.scope ∈ change.scopes) :
    assess r v (xs ++ ys) d x q ≠ some (s,c) := by
  intro valid
  obtain ⟨_,_,_,count,eq⟩ := covered valid
  exact (Nat.ne_of_lt (stale count pre later affected)) (generation.symm.trans eq)

theorem cross (ok : assess r v h d x q = some (s,c)) (diff : c.root ≠ d.candidate) :
    c.strict = true ∧ ∃ proof gs e b, q = some proof ∧ support r v h proof = some (gs,e) ∧
      counts h d.repo d.scope = some b ∧
      ConfiguredCheck.qualify r v (context d b (enrolled s c :: gs) (some e)) e = true := by
  obtain ⟨_,_,_,b,gs,ev,gen,row,claim⟩ := result ok
  obtain ⟨strict,e,hit,yes,_⟩ := ConfiguredCheck.cross claim diff
  change ev = some e at hit
  subst ev
  cases q with
  | none => simp [includeProof] at row
  | some proof =>
    simp [includeProof,Option.bind_eq_some_iff] at row
    exact ⟨strict,proof,gs,e,b,rfl,row,gen,yes⟩

theorem boundSlot (prefixOk : read 0 xs = some h) (ok : assess r v h d x q = some (s,c)) :
    x.pos.1 < xs.length ∧ RunnerPrefix.live (facts h) x.pos.1 (enrolled s c) = true ∧
      RunnerPrefix.live (facts h) h.length (enrolled s c) = true ∧
      ∃ bs p f t, xs[x.pos.1]? = some bs ∧ LogSchemas.parts bs = some p ∧
        CheckedFrame.extract p.head = some f ∧ f.ordinal = x.pos.1 ∧ f.clock = x.entry.recorded ∧
        f.epoch = x.entry.epoch ∧ p.entries[x.pos.2]? = some t ∧ RecordCbor.decode x.entry.raw = some t := by
  obtain ⟨slot,_,_,initial,_,last⟩ := threeCuts (result ok).2.2.1
  obtain ⟨limit,fromLog⟩ := anchored prefixOk slot
  exact ⟨limit,initial,last,fromLog⟩

theorem configured (ok : assess r v h d x q = some (s,c)) :
    ∃ b gs ev p spec env, counts h d.repo d.scope = some b ∧
      includeProof r v h q = some (gs,ev) ∧
      PolicyConfiguration.policyAt r d.repo d.policy d.checkId = some p ∧
      ReceiptRule.configured r.hash p = some spec ∧ ReceiptCut.checked r v x.entry = some (s,c) ∧
      EvidenceClosure.opened r c.env 12 = some env ∧
      let cut := context d b (enrolled s c :: gs) ev
      ConfiguredCheck.inputs r cut p spec c = true ∧
      ReceiptRule.Eligible r p (ConfiguredCheck.atCut r v cut) spec env s c := by
  obtain ⟨_,_,_,b,gs,ev,gen,data,yes⟩ := result ok
  obtain ⟨p,spec,env,id,active,issued,environment,_,_,inputs,reuse⟩ := ConfiguredCheck.singleRow yes
  exact ⟨b,gs,ev,p,spec,env,gen,data,id,active,issued,environment,inputs,reuse⟩

def atAll (h : History) (stop : Nat) (x : Row) (g : Enrollment) :=
  recorded h x.pos x.entry = true ∧ x.pos.1 < stop ∧ stop ≤ h.length ∧
    RunnerPrefix.live (facts h) x.pos.1 g = true ∧
    RunnerPrefix.live (facts h) stop g = true ∧ RunnerPrefix.live (facts h) h.length g = true

theorem cohort (ok : assess r v h d x (some proof) = some (s,c)) (change : c.root ≠ d.candidate) :
    rawAt h proof.pos proof.raw = true ∧ proof.pos.1 < h.length ∧
    ∃ a b qa qb neg t, QualificationEvidence.row proof.raw = some t ∧
      ReceiptCut.checked r v proof.narrow.entry = some (a,qa) ∧
      ReceiptCut.checked r v proof.parity.entry = some (b,qb) ∧
      NegativeControl.slot proof.negative.entry = some neg ∧
      atAll h proof.pos.1 proof.narrow (enrolled a qa) ∧
      atAll h proof.pos.1 proof.parity (enrolled b qb) ∧
      atAll h proof.pos.1 proof.negative (NegativeControl.grant (QualificationEvidence.target t) neg) := by
  obtain ⟨_,_,_,_,_,eq,selected,_,_⟩ := cross ok change
  cases Option.some.inj eq
  obtain ⟨present,wire,_,_,_,g,u,_,_,neg,first,second,slot,_,_,_,last⟩ := guards selected
  obtain ⟨a,qa,ha,_,rfl,liveA,_⟩ := earlier first
  obtain ⟨b,qb,hb,_,rfl,liveB,_⟩ := earlier second
  exact ⟨present,(original present).1,a,b,qa,qb,neg,_,wire,ha,hb,slot,
    threeCuts liveA,threeCuts liveB,threeCuts last⟩

#print axioms threeCuts
#print axioms earlier
#print axioms guards
#print axioms result
#print axioms covered
#print axioms invalidated
#print axioms cross
#print axioms boundSlot
#print axioms configured
#print axioms cohort

end Wvn.CheckResolution
