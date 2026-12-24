import BisectClosure
import RecordEquality
/- A completed PS-WIRE-REL-01 session. The phase numbering and probe
   counter are diagnostic conventions. Phase 2 here means finished and
   the count includes midpoint queries, excluding the two endpoints.
   Recompute both indices, every observation and both authority fields
   from the supplied path before classifying a report. -/
namespace Wvn.BisectWire
open BisectClosure SequenceWire
open WireCbor (Data)

def point : Data → Option Point
  | .array [rev,.text cid,pol,.flag b] => return ⟨← Digest.read rev,cid,← Digest.read pol,some b⟩
  | .array [rev,.text cid,pol,.null] => return ⟨← Digest.read rev,cid,← Digest.read pol,none⟩
  | _ => none

def index : Data → Option Nat
  | .nat n => some n
  | _ => none

def path : Data → Option Path
  | .array [.text id,.text repo,.text b,.text c,pol,.array tips,.array xs] => do
    let points ← xs.mapM point
    guard (points.all (fun e => RecordCbor.segment (.text e.change) && RecordCbor.digest e.policy.wire))
    return ⟨id,repo,b,c,← Digest.read pol,← tips.mapM index,points⟩
  | _ => none

def snapshot (p : Path) : Data :=
  .array [.nat 1,.text p.id,.text p.repo,.text p.branch,.text p.checkId,p.evalPolicy.wire,
    .flag (!stable p),.array ((revs p).map Digest.wire),.array (p.tips.map Data.nat),
    .array ((history p).results.map (optWire Data.flag)),.nat 2,.nat (bounds p).1,
    .nat (bounds p).2,.nat (ProbeSchedule.plan (history p)).length]

def report (p : Path) (x : Point) : Data :=
  if (bounds p).1+1 = (bounds p).2 then
    .array [.nat 0,.array [.nat (bounds p).2,x.revision.wire,.text x.change,.flag (permit p)]]
  else
    .array [.nat 1,.array [.nat ((bounds p).1+1),.nat (bounds p).2,
      .array ((candidates p).map Digest.wire)]]

def matchesBytes (test : Data → Bool) (bs : ByteArray) (d : Data) :=
  test d && RecordEquality.agrees bs d

theorem decoded (hit : matchesBytes test bs d = true) :
    test d = true ∧ RecordCbor.decode bs = some d := by
  simpa only [matchesBytes,Bool.and_eq_true,RecordEquality.matchesIff] using hit

def assess (p : Path) (session answer : ByteArray) : Option Bool := do
  guard (ready p)
  guard (matchesBytes CompanionRecords.bisect session (snapshot p))
  let bad ← p.points[(bounds p).2]?
  guard (matchesBytes CompanionRecords.regressed answer (report p bad))
  return permit p

theorem bound (ok : assess p bytes out = some action) :
    ready p = true ∧ action = permit p ∧
    RecordCbor.decode bytes = some (snapshot p) ∧
    ∃ bad, p.points[(bounds p).2]? = some bad ∧ RecordCbor.decode out = some (report p bad) := by
  simp [assess,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨readyHere,session,bad,atIndex,answer,rfl⟩ := ok
  exact ⟨readyHere,rfl,(decoded session).2,bad,atIndex,(decoded answer).2⟩

theorem authorized (ok : assess p bytes out = some action) :
    action = true ↔ (bounds p).1+1 = (bounds p).2 ∧
      ∀ x ∈ p.points, ∀ y ∈ p.points, x.policy = y.policy := by
  rw [(bound ok).2.1]
  exact BisectClosure.exact p

theorem automatic (ok : assess p bytes out = some true) :
    ∃ good bad, p.points[(bounds p).1]? = some good ∧
      p.points[(bounds p).1+1]? = some bad ∧ good.result = some true ∧ bad.result = some false ∧
      RecordCbor.decode out = some (.array [.nat 0,.array [.nat (bounds p).2,bad.revision.wire,
        .text bad.change,.flag true]]) := by
  obtain ⟨valid,yes,_,x,atIndex,read⟩ := bound ok
  obtain ⟨a,b,left,right,pass,fail,_⟩ := adjacent valid yes.symm
  have eq := ((authorized ok).mp rfl).1
  rw [← eq] at atIndex
  cases Option.some.inj (atIndex.symm.trans right)
  exact ⟨a,x,left,right,pass,fail,by rw [read,report,if_pos eq,← yes]⟩

theorem wide (ok : assess p bytes out = some action)
    (gap : (bounds p).1+1 ≠ (bounds p).2) :
    action = false ∧ RecordCbor.decode out = some (.array [.nat 1,.array [
      .nat ((bounds p).1+1),.nat (bounds p).2,.array ((candidates p).map Digest.wire)]]) := by
  obtain ⟨valid,act,_,_,_,read⟩ := bound ok
  exact ⟨act.trans (ambiguous valid gap).1,by rw [read,report,if_neg gap]⟩

def inspect (source session verdict : ByteArray) : Option Bool := do
  let p ← path (← RecordCbor.decode source)
  assess p session verdict

#print axioms decoded
#print axioms bound
#print axioms authorized
#print axioms automatic
#print axioms wide

end Wvn.BisectWire
