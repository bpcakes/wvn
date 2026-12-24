import ReleaseResources
import ReleasePromotion
import CallerGrant
import ReleaseLineage
import LoggedRequest
import CheckResolution
import BonsaiCommit
/- PS-WIRE-LOG-06, PS-MUT-REL-01. The publication and the later
   verdict are two committed entries. Resolve the full branch history,
   caller and pinned content at publication, and use that same bundle's
   fixed policy at promotion. The cuts need not have the same roster. -/
namespace Wvn.Release
open SignatureBinding (Verify)
open EvidenceClosure (Reader)
open ReleasePublication (Bundle)
open ReleasePromotion (Verdict)
open SequenceWire (Digest)

structure Publish where
  ordinal : Nat
  raw : ByteArray
  caller : CallerGrant.Context
  branch : String
  frames : List ByteArray
  buildAt : CheckHistory.Position
  landing : ByteArray
  decision : ConfiguredCheck.Decision
  build : ReceiptCut.Entry
  nodes : List Digest

structure Finish where
  ordinal : Nat
  raw : ByteArray
  context : ReleasePromotion.Context
  jobs : List ReleasePromotion.Job

def attributed (cut : CallerGrant.Context) (b : Bundle) (q : CallerGrant.Call)
    (proof : CallerGrant.Proof) :=
  decide (b.actor = q.actor ∧ b.sponsor = q.sponsor ∧ (q.sponsor,b.sponsorKind) ∈ cut.cut.live.sponsors) &&
    match proof with
    | .direct _ => true
    | .delegated chain => chain.getLast?.any fun g =>
        decide (g.kind = b.sponsorKind ∧ g.thread = b.thread)
    | .autonomous => false

def principal (v : Verify) (cut : CallerGrant.Context) (raw : ByteArray) (b : Bundle) :=
  (CallerGrant.check cut v raw).any fun (q,proof) =>
    decide (q.repo = b.repo ∧ q.tag = 18 ∧ q.verb = 9 ∧ proof ≠ .autonomous) &&
      attributed cut b q proof

def authorize (v : Verify) (p : Publish) (b : Bundle) := principal v p.caller p.raw b

theorem delegated (ok : attributed cut b q (.delegated chain) = true) :
    b.actor = q.actor ∧ b.sponsor = q.sponsor ∧ (q.sponsor,b.sponsorKind) ∈ cut.cut.live.sponsors ∧
      ∃ g, chain.getLast? = some g ∧ g.kind = b.sponsorKind ∧ g.thread = b.thread := by
  simpa only [attributed,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq,and_assoc] using ok

def publicationCut (r : Reader) (v : Verify) (b : Bundle) (p : Publish) :=
  (CheckHistory.read 0 p.frames).any fun h =>
    decide (p.ordinal = p.frames.length) &&
    ReleaseLineage.present h (b.repo,p.branch) (b.rev,p.landing) &&
    (LoggedRequest.verify r.hash b.rev.alg p.raw).isSome &&
    (CheckResolution.assess r v h
      ⟨b.repo,p.decision.checkId,b.policy,p.decision.snapshot.now,b.root,p.decision.snapshot.scope,
       p.decision.snapshot.base,p.decision.snapshot.baseScope,p.decision.trees⟩
      ⟨p.buildAt,p.build⟩ none).any fun (s,_) => decide (s.receipt = b.build)

def physical (r : Reader) (b : Bundle) (p : Publish) :=
  (ReleaseResources.check r b p.nodes).any fun xs =>
    (ReleasePublication.pins r b).any fun cut =>
      decide (BonsaiCommit.policy cut b.rev.alg xs xs = some (some b.policy))

def issue (r : Reader) (v : Verify) (p : Publish) : Option Bundle := do
  let b ← ReleasePublication.publication p.raw
  guard (p.ordinal < LogBounds.M-2 ∧
    p.caller.cut.live.now = p.decision.snapshot.now ∧ p.decision.snapshot.now < LogBounds.M-100000000)
  guard (authorize v p b)
  guard (ReleasePublication.check r v b p.branch p.landing p.decision p.build)
  guard (publicationCut r v b p)
  guard (physical r b p)
  return b

def decideAt (r : Reader) (v : Verify) (b : Bundle) (n now : Nat) (f : Finish) : Option Verdict := do
  guard (n < f.ordinal ∧ f.ordinal < LogBounds.M-2 ∧ now ≤ f.context.now ∧ f.context.policy = b.policy)
  let result ← ReleasePromotion.verdict b f.raw
  guard (ReleasePromotion.check r v b f.context result f.jobs)
  return result

inductive State where
  | absent
  | pending (bundle : Bundle) (ordinal now : Nat)
  | decided (bundle : Bundle) (verdict : Verdict)

inductive Action where
  | start (cut : Reader) (verify : Verify) (p : Publish)
  | finish (cut : Reader) (verify : Verify) (f : Finish)

def step : State → Action → Option State
  | .absent,.start r v p => do return .pending (← issue r v p) p.ordinal p.decision.snapshot.now
  | .pending b n now,.finish r v f => do return .decided b (← decideAt r v b n now f)
  | _,_ => none

variable {v : Verify}

theorem published (ok : issue r v p = some b) :
    ReleasePublication.publication p.raw = some b ∧ publicationCut r v b p = true ∧
    p.caller.cut.live.now = p.decision.snapshot.now ∧
    (∃ q proof, CallerGrant.check p.caller v p.raw = some (q,proof) ∧
      q.repo = b.repo ∧ q.tag = 18 ∧ q.verb = 9 ∧ proof ≠ .autonomous ∧
      attributed p.caller b q proof = true) ∧
    ReleasePublication.check r v b p.branch p.landing p.decision p.build = true ∧
    physical r b p = true := by
  simp [issue,guard,Option.bind_eq_some_iff,authorize,principal,Option.any_eq_true] at ok
  obtain ⟨_,header,⟨_,clock,_⟩,grant,checks,prior,files,rfl⟩ := ok
  exact ⟨header,prior,clock,grant,checks,files⟩

theorem effectivePolicy (ok : issue r v p = some b) :
    ∃ xs cut, ReleaseResources.check r b p.nodes = some xs ∧
      ReleasePublication.pins r b = some cut ∧
      BonsaiCommit.policy cut b.rev.alg xs xs = some (some b.policy) := by
  have yes := (published ok).2.2.2.2.2
  simp only [physical,Option.any_eq_true,decide_eq_true_eq] at yes
  obtain ⟨xs,hit,cut,pin,ctl⟩ := yes
  exact ⟨xs,cut,hit,pin,ctl⟩

theorem atOrdinal (ok : issue r v p = some b) :
    p.ordinal = p.frames.length ∧
    (∃ input, LoggedRequest.verify r.hash b.rev.alg p.raw = some input) ∧
    ∃ h, CheckHistory.read 0 p.frames = some h ∧
    ReleaseLineage.present h (b.repo,p.branch) (b.rev,p.landing) = true ∧
    CheckHistory.recorded h p.buildAt p.build = true := by
  have yes := (published ok).2.1
  simp only [publicationCut,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Option.isSome_iff_exists] at yes
  obtain ⟨h,hh,⟨⟨ordinal,land⟩,input⟩,⟨s,c⟩,hit,_⟩ := yes
  have a := (CheckResolution.threeCuts (CheckResolution.result hit).2.2.1).1
  exact ⟨ordinal,input,h,hh,land,a⟩

theorem decided (ok : decideAt r v b n time f = some d) :
    n < f.ordinal ∧ time ≤ f.context.now ∧ f.context.policy = b.policy ∧
    ReleasePromotion.verdict b f.raw = some d ∧ ReleasePromotion.check r v b f.context d f.jobs = true := by
  simp [decideAt,guard,Option.bind_eq_some_iff] at ok
  exact ⟨ok.1.1,ok.1.2.2.1,ok.1.2.2.2,ok.2⟩

theorem transition (ok : step s e = some (.decided b d)) :
    ∃ n time r v f, s = .pending b n time ∧ e = .finish r v f ∧ decideAt r v b n time f = some d := by
  cases s <;> cases e <;> simp [step,Option.bind_eq_some_iff] at ok
  obtain ⟨hit,rfl⟩ := ok
  exact ⟨_,_,_,_,_,rfl,rfl,hit⟩

theorem immutable : step (.decided b d) e = none := by cases e <;> rfl

theorem notTwice : step (.pending b k t) (.start r v p) = none := rfl

theorem paired (ok : LogReplay.replay step .absent [.start r v p,.finish t u f] =
    some (.decided b d)) :
    issue r v p = some b ∧ decideAt t u b p.ordinal p.decision.snapshot.now f = some d := by
  simp [LogReplay.replay,step,Option.bind_eq_some_iff] at ok
  obtain ⟨_,⟨a,pub,rfl⟩,final⟩ := ok
  simp [Option.bind_eq_some_iff] at final
  obtain ⟨result,rfl⟩ := final
  exact ⟨pub,result⟩

#print axioms delegated
#print axioms published
#print axioms effectivePolicy
#print axioms atOrdinal
#print axioms decided
#print axioms transition
#print axioms immutable
#print axioms notTwice
#print axioms paired

end Wvn.Release
