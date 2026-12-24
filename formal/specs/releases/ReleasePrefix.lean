import FailureOrigin

/- PS-MUT-REL-01. The publication and the decision may have different
   evidence cuts. Index every row into the continuation of that exact
   prefix. A physical proof alone cannot introduce an unrecorded attempt. -/
namespace Wvn.ReleasePrefix
open SignatureBinding (Verify)
open EvidenceClosure (Reader)
open Release (Publish Finish)
open ReleasePublication (Bundle)
open ReleasePromotion (Job Verdict)
open CheckHistory (History Position)
open WireCbor (Data)
open SequenceWire (Digest)

structure Location where
  pos : Position
  qualification : Option CheckResolution.Proof

structure Extension where
  publication : Nat
  frames : List ByteArray
  proofs : List Location

def relates (b : Bundle) : Data → Bool
  | .array [.text repo,.nat 18,.array [.nat 0,.array (.array (_::_::.text name::_)::_)]] =>
    decide (repo = b.repo ∧ name = b.release)
  | .array [.text repo,.nat 18,.array [.nat 1,.array (.text name::_)]] =>
    decide (repo = b.repo ∧ name = b.release)
  | _ => false

def stem (b : Bundle) (p : Publish) (f : Finish) (x : Extension) : Option History := do
  let h ← CheckHistory.read 0 (p.frames ++ x.frames)
  guard (p.frames.length = p.ordinal ∧ h.length = f.ordinal)
  guard (CheckHistory.current h f.context.now)
  guard (CheckHistory.rawAt h (p.ordinal,x.publication) p.raw)
  guard (((h.flatMap CheckHistory.Block.slots).filter (relates b)).length = 1)
  return h

def locator (b : Bundle) (d : ConfiguredCheck.Decision) : CheckResolution.Context :=
  ⟨b.repo,d.checkId,b.policy,d.snapshot.now,b.root,d.snapshot.scope,
   d.snapshot.base,d.snapshot.baseScope,d.trees⟩

def row (r : Reader) (v : Verify) (b : Bundle) (h : History) (pass : Bool)
    (j : Job) (a : Location) :=
  let x : CheckResolution.Row := ⟨a.pos,j.2⟩
  if pass then
    (CheckResolution.assess r v h (locator b j.1) x a.qualification).isSome
  else
    a.qualification.isNone &&
    (NegativeControl.slot j.2).any fun s =>
    (PolicyConfiguration.policyAt r b.repo b.policy j.1.checkId).any fun p =>
    CheckResolution.authorized h h.length x
      (NegativeControl.grant ⟨p.key,s.sid,b.root,""⟩ s)

def admit (r : Reader) (v : Verify) (b : Bundle) (p : Publish) (f : Finish) (x : Extension)
    (d : Verdict) :=
  (stem b p f x).any fun h =>
    decide (x.proofs.length = f.jobs.length) &&
    (f.jobs.zip x.proofs).all (fun (j,a) => row r v b h d.verified j a)

def finish (r : Reader) (v : Verify) (b : Bundle) (p : Publish) (f : Finish)
    (x : Extension) : Option Verdict := do
  let d ← Release.decideAt r v b p.ordinal p.decision.snapshot.now f
  guard (admit r v b p f x d)
  return d

variable {v : Verify}

theorem unique (ok : stem b p f x = some h) :
    CheckHistory.read 0 (p.frames ++ x.frames) = some h ∧ p.frames.length = p.ordinal ∧
    h.length = f.ordinal ∧ CheckHistory.rawAt h (p.ordinal,x.publication) p.raw = true ∧
    ((h.flatMap CheckHistory.Block.slots).filter (relates b)).length = 1 := by
  simp [stem,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,read,⟨k,n⟩,_,old,one,rfl⟩ := ok
  exact ⟨read,k,n,old,one⟩

theorem atBoth (ok : row r v b h pass j a = true) :
    CheckHistory.recorded h a.pos j.2 = true ∧ a.pos.1 < h.length ∧
    ∃ g, RunnerPrefix.live (CheckHistory.facts h) a.pos.1 g = true ∧
      RunnerPrefix.live (CheckHistory.facts h) h.length g = true := by
  have yes : ∃ g, CheckResolution.authorized h h.length ⟨a.pos,j.2⟩ g = true := by
    cases pass with
    | false =>
      simp only [row,Bool.false_eq_true,if_false,Bool.and_eq_true,Option.any_eq_true] at ok
      obtain ⟨_,_,_,_,_,yes⟩ := ok
      exact ⟨_,yes⟩
    | true =>
      simp only [row,if_true,Option.isSome_iff_exists] at ok
      obtain ⟨⟨_,_⟩,obs⟩ := ok
      exact ⟨_,(CheckResolution.result obs).2.2.1⟩
  obtain ⟨g,observed⟩ := yes
  obtain ⟨recAt,lt,_,thenAt,_,nowAt⟩ := CheckResolution.threeCuts observed
  exact ⟨recAt,lt,g,thenAt,nowAt⟩

theorem bound (ok : finish r v b p f x = some d) :
    Release.decideAt r v b p.ordinal p.decision.snapshot.now f = some d ∧
    ∃ h, stem b p f x = some h ∧ x.proofs.length = f.jobs.length ∧
      ∀ pair ∈ f.jobs.zip x.proofs, row r v b h d.verified pair.1 pair.2 = true := by
  simp [finish,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨decided,checks⟩ := ok
  simp only [admit,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checks
  exact ⟨decided,checks⟩

theorem provenance (ok : finish r v b p f x = some d) (i : Nat)
    (j : i < f.jobs.length) :
    ∃ h a, stem b p f x = some h ∧ x.proofs[i]? = some a ∧
      CheckHistory.recorded h a.pos f.jobs[i].2 = true ∧ a.pos.1 < f.ordinal := by
  obtain ⟨_,h,hh,len,all⟩ := bound ok
  have m : i < x.proofs.length := len.symm ▸ j
  have mem : (f.jobs[i],x.proofs[i]) ∈ f.jobs.zip x.proofs := by
    have z : i < (f.jobs.zip x.proofs).length := by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨j,m⟩
    simpa using List.getElem_mem z
  have hit := atBoth (all _ mem)
  exact ⟨h,_,hh,List.getElem?_eq_getElem m,hit.1,by simpa [(unique hh).2.2.1] using hit.2.1⟩

#print axioms unique
#print axioms atBoth
#print axioms bound
#print axioms provenance

end Wvn.ReleasePrefix
