import AdmissionView
import PrefixJobs
import DependencyCut
/- PS-PROJ-00..05,08. A full-prefix check for the proposed frame and
   inventory guards. Derive signers, Writer keys, clock voters, scope
   openings and settlement authentication from the same raw frames.
   Primitive observations, the fetched Pack members and page plans
   remain external inputs. This is a conjunction of admission checks,
   not an implementation of every domain action. -/
namespace Wvn.AuthorizedView
open WireCbor (Data)
open SequenceWire (Digest)
open AuthorityPrefix (Book)
open EntryMerkle (Hash)
open SignatureBinding (Verify)
open LogReplay (replay)

structure Frame where
  raw : ByteArray
  hash : Hash
  verify : Verify
  fetch : PrefixJobs.Fetch
  plans : InventoryFold.Plans
  openings : DependencyCut.Openings := []

structure State where
  book : Book := {}
  attempts : PrefixJobs.State := {}
  view : AdmissionView.State := AdmissionView.empty

def input (s : State) (f : Frame) (alg : Nat) (post : Book) : AdmissionView.Frame :=
  ⟨⟨alg,f.raw,post.seeds⟩,s.book.writer,f.hash,f.verify,s.book.registry,s.book.signers,
    PrefixJobs.openBody f.hash f.fetch,f.plans⟩

def jobCut (s : State) (f : Frame) (hd : CheckedFrame.Fields) : PrefixJobs.Cut :=
  ⟨s.book,f.hash,f.verify,f.fetch,hd.ordinal,hd.epoch,hd.clock⟩

def roster (t : State) :=
  let keys := t.book.seeds.map Prod.fst
  let names := t.view.inventory.repos
  keys.all (fun r => names.contains r) && names.all (fun r => keys.contains r)

def step (anchor : Digest) (s : State) (f : Frame) : Option State := do
  let parsed ← LogSchemas.parts f.raw
  let hd ← CheckedFrame.extract parsed.head
  let b ← ControlPrefix.run f.hash f.verify s.book hd.epoch hd.clock parsed.entries
  let j ← PrefixJobs.step (jobCut s f hd) s.attempts parsed.entries
  let a ← AdmissionView.step anchor s.view (input s f hd.root.alg b)
  let t : State := ⟨b,j,a⟩
  guard (roster t)
  return t

variable {s t : State} {f : Frame}

theorem projected (ok : step a s f = some t) :
    ∃ p hd, LogSchemas.parts f.raw = some p ∧ CheckedFrame.extract p.head = some hd ∧
      ControlPrefix.run f.hash f.verify s.book hd.epoch hd.clock p.entries = some t.book ∧
      PrefixJobs.step (jobCut s f hd) s.attempts p.entries = some t.attempts ∧
      AdmissionView.step a s.view (input s f hd.root.alg t.book) = some t.view ∧
      roster t = true := by
  simp [step,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨p,bytes,hd,header,b,control,j,jobs,v,advance,same,rfl⟩ := ok
  exact ⟨p,hd,bytes,header,control,jobs,advance,same⟩

-- The keys and roles are from the old cut. A CreateRepository command
-- already commits its seed inside its own scoped slot. Its authenticated
-- post-state seed is used for that frame's Merkle calculation.
theorem oneFrame (ok : step a s f = some t) :
    ∃ v : CheckedFrame.Verified, CheckedFrame.read f.hash ⟨v.fields.root.alg,f.raw,t.book.seeds⟩ = some v ∧
      ControlPrefix.run f.hash f.verify s.book v.fields.epoch v.fields.clock
        v.data.entries = some t.book ∧
      PrefixJobs.step (jobCut s f v.fields) s.attempts v.data.entries = some t.attempts ∧
      ClockAuthority.step f.hash f.verify (s.book.clock s.view.tips)
        ⟨s.view.node,s.book.writer,a⟩ s.view.cursor
        ⟨v.fields.root.alg,f.raw,t.book.seeds⟩ = some (v,t.view.cursor) ∧
      AdmissionView.advance s.view (input s f v.fields.root.alg t.book)
        v t.view.cursor = some t.view := by
  obtain ⟨p,hd,bytes,header,control,jobs,admit,_⟩ := projected ok
  obtain ⟨v,left,out⟩ := AdmissionView.joined admit
  obtain ⟨read,_⟩ := WriterAuthority.ordered (ClockAuthority.joined left).1
  obtain ⟨packed,parsed,_⟩ := CheckedFrame.checked read
  change LogSchemas.parts f.raw = some v.data at packed
  have ea := Option.some.inj (bytes.symm.trans packed)
  subst p
  have eb := Option.some.inj (header.symm.trans parsed)
  subst hd
  exact ⟨v,read,control,jobs,left,out⟩

theorem writer (ok : step a s f = some t) (previous : s.view.cursor.log.len ≠ 0) :
    ∃ (v : CheckedFrame.Verified) (k : Digest) (vk : Data),
      CheckedFrame.read f.hash ⟨v.fields.root.alg,f.raw,t.book.seeds⟩ = some v ∧
      Digest.read v.data.kid = some k ∧ s.book.writer v.fields.writer k = some vk ∧
      SignatureBinding.accept f.hash f.verify 14 v.data.bytes k vk v.data.sig = true := by
  obtain ⟨v,read,_,_,clock,_⟩ := oneFrame ok
  obtain ⟨_,ord,_,k,active⟩ := WriterAuthority.ordered (ClockAuthority.joined clock).1
  have pos : v.fields.ordinal ≠ 0 := by
    have eq : v.fields.ordinal = s.view.cursor.log.len := (LogOrder.onTip ord).1
    exact eq.symm ▸ previous
  simp [WriterAuthority.authenticated,guard,Option.bind_eq_some_iff] at active
  obtain ⟨_,kid,vk,found,signed,rfl⟩ := active
  exact ⟨v,_,vk,read,kid,(WriterAuthority.prefixKey found pos).1,signed⟩

theorem rosterAt (ok : step a s f = some t) :
    ∀ r, r ∈ t.view.inventory.repos ↔ ∃ seed, (r,seed) ∈ t.book.seeds := by
  obtain ⟨_,_,_,_,_,_,_,bound⟩ := projected ok
  simp [roster] at bound
  exact fun r => ⟨fun h => bound.2 r h,fun ⟨seed,hit⟩ => bound.1 r seed hit⟩

def safe (s : State) :=
  AdmissionView.safe s.view ∧ roster s = true ∧ s.attempts.sent.Nodup ∧ s.attempts.closed.Nodup ∧
    (0 < s.view.cursor.log.len → s.book.good = true)

theorem initial : safe {} := by
  exact ⟨AdmissionView.initial,rfl,.nil,.nil,by simp [AdmissionView.empty,LogOrder.genesis]⟩

theorem localStep (before : safe s) (ok : step a s f = some t) :
    safe t ∧ t.view.cursor.log.len = s.view.cursor.log.len + 1 := by
  obtain ⟨_,_,_,_,controls,jobs,admit,post⟩ := projected ok
  obtain ⟨valid,len⟩ := AdmissionView.preserved before.1 admit
  obtain ⟨sent,closed,_⟩ := PrefixJobs.exactFrame jobs
  exact ⟨⟨valid,post,sent,closed,fun _ => (ControlPrefix.computed controls).choose_spec.2.2⟩,len⟩

theorem reachable (before : safe s) (ok : replay (step a) s fs = some t) :
    safe t ∧ t.view.cursor.log.len = s.view.cursor.log.len + fs.length := by
  induction fs generalizing s with
  | nil => cases ok; exact ⟨before,rfl⟩
  | cons f fs ih =>
    obtain ⟨m,left,right⟩ :=
      LogReplay.committedPrefixes _ s t (before:=[f]) (after:=fs) ok
    obtain ⟨invariant,length⟩ := localStep before (f:=f) left
    obtain ⟨done,size⟩ := ih invariant right
    refine ⟨done,?_⟩
    rw [size,length,List.length_cons]
    omega

theorem recovery (valid : LogReplay.Valid (step a) {} fs cp)
    (ok : LogReplay.restore (step a) cp fs = some t) :
    safe t ∧ t.view.cursor.log.len = fs.length := by
  rw [LogReplay.checkpoint valid] at ok
  simpa [AdmissionView.empty,LogOrder.genesis] using reachable initial ok

theorem samePrefix (ok : replay (step a) {} (before ++ f :: suffix) = some t) :
    ∃ left right, replay (step a) {} before = some left ∧ left.view.cursor.log.len = before.length ∧
      step a left f = some right ∧ safe left ∧ safe right ∧
      replay (step a) right suffix = some t := by
  obtain ⟨left,part,extend⟩ := LogReplay.committedPrefixes _ _ _ ok
  obtain ⟨right,one,rest⟩ :=
    LogReplay.committedPrefixes _ left t (before:=[f]) (after:=suffix) extend
  obtain ⟨pre,len⟩ := reachable initial part
  exact ⟨_,_,part,by simpa [AdmissionView.empty,LogOrder.genesis] using len,
    one,pre,(localStep pre (f:=f) one).1,rest⟩

#print axioms projected
#print axioms oneFrame
#print axioms writer
#print axioms rosterAt
#print axioms initial
#print axioms localStep
#print axioms reachable
#print axioms recovery
#print axioms samePrefix

end Wvn.AuthorizedView
