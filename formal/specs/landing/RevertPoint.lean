import RevisionBasis
import ReleaseLineage
import RestackTrees
import RevertShape
import SubmitCatalog

/- PS-WIRE-LOG-05. The interval ends on the pre-append branch. Every
   intervening snapshot participates in the taint calculation. The revert
   itself must restore the pre-change Tree, take the exact clean inverse,
   or leave the tip Tree unchanged with a distinct earlier target.
   A per-path comparison includes metadata, absence and conflict sides.
   The scope evaluator supplies the affected digests for this interval. -/
namespace Wvn.RevertPoint
open EvidenceClosure (Reader opened)
open ResidualFiles (same changed)
open RevisionBasis (Header fetch)
open TreeSplice (Leaves Trees)
open SequenceWire (Digest)
open WireCbor (Data)
open RetractionRange (Binding)
open CheckHistory (History)
open ReleaseLineage (State)

def rollback (before candidate : Leaves) :=
  (changed ⟨before,candidate⟩).isEmpty

open RevertEvidence (Cut observe compare)

def mode : Option Data → Option Bool
  | some (.array [.nat 0,.array [_,_,.flag false,.flag m,_]]) => some m
  | _ => none

def regular (b a t p : Option Data) :=
  (mode b).any fun m => decide (mode a = some m ∧ mode t = some m ∧ mode p = some m)

def file (r : Reader) (c : Cut) (b a t p : Option Data) :=
  (observe c r b).any fun x => (observe c r a).any fun y =>
    (observe c r t).any fun z => (observe c r p).any fun out =>
      compare x y z out

-- In a both-modified path there is no fallback to the entire pre-change
-- file. In particular that shortcut could discard a later clean region.
def correct (r : Reader) (c : Cut) (b a t p : Option Data) :=
  if same a b then same p t
  else if same t b || same t a then same p a
  else regular b a t p && file r c b a t p

def inverse (r : Reader) (c : Cut) (before bad tip candidate : Leaves) :=
  !(changed ⟨before,bad⟩).isEmpty &&
    (RestackTrees.paths ⟨bad,before,tip,candidate⟩).all (fun p =>
      correct r c (bad.lookup p) (before.lookup p) (tip.lookup p) (candidate.lookup p))

def classify (r : Reader) (c : Cut) (before candidate : Leaves) (span : List Leaves)
    (distinct : Bool) : RevertShape.Result :=
  match span.head?, span.getLast? with
  | some bad, some tip =>
    ⟨rollback before candidate, inverse r c before bad tip candidate,
      distinct && rollback tip candidate⟩
  | _, _ => ⟨false,false,false⟩

def restored (r : Reader) (c : Cut) (before candidate : Leaves) (span : List Leaves)
    (distinct : Bool) :=
  RevertShape.valid (classify r c before candidate span distinct)

theorem exactRollback (ok : rollback before candidate = true) (p : RepositoryAccess.Path) :
    candidate.lookup p = before.lookup p := by
  simp only [rollback,List.isEmpty_iff] at ok
  apply Eq.symm
  apply Classical.byContradiction
  intro diff
  have item := ResidualFiles.complete (d := ⟨before,candidate⟩) diff
  rw [ok] at item
  contradiction

theorem forms (ok : restored r c before candidate span distinct = true) :
    ∃ bad tip, span.head? = some bad ∧ span.getLast? = some tip ∧
      (rollback before candidate = true ∨ inverse r c before bad tip candidate = true ∨
       distinct = true ∧ rollback tip candidate = true) := by
  unfold restored classify at ok
  split at ok
  · rename_i bad tip hd tl
    exact ⟨bad,tip,hd,tl,by simpa [RevertShape.valid,or_assoc] using ok⟩
  · contradiction

theorem selective (ok : restored r c before candidate span distinct = true)
    (diff : before.lookup p ≠ candidate.lookup p)
    (noFix : ∀ tip, span.getLast? = some tip → distinct = true → rollback tip candidate ≠ true) :
    ∃ bad tip, span.head? = some bad ∧ span.getLast? = some tip ∧
      inverse r c before bad tip candidate = true := by
  obtain ⟨bad,tip,hd,tl,form⟩ := forms ok
  have rest := form.resolve_left fun h => diff (exactRollback h p).symm
  exact ⟨bad,tip,hd,tl,rest.resolve_right fun h => noFix tip tl h.1 h.2⟩

theorem forward (ok : (classify r c before candidate span d).forward = true) :
    d = true ∧ ∃ tip, span.getLast? = some tip ∧
      ∀ p, candidate.lookup p = tip.lookup p := by
  unfold classify at ok
  split at ok
  · rename_i bad tip hd tl
    obtain ⟨differ,copy⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨differ,tip,tl,exactRollback copy⟩
  · contradiction

theorem progress (ok : inverse r c before bad tip candidate = true) :
    changed ⟨before,bad⟩ ≠ [] := by
  simpa using (Bool.and_eq_true_iff.mp ok).1

theorem point (ok : inverse r c before bad tip candidate = true) (p : RepositoryAccess.Path) :
    correct r c (bad.lookup p) (before.lookup p) (tip.lookup p) (candidate.lookup p) = true := by
  by_cases m : p ∈ RestackTrees.paths ⟨bad,before,tip,candidate⟩
  · exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 p m
  simp only [RestackTrees.paths,List.mem_append,not_or] at m
  simp [correct,ResidualFiles.missing m.1.1.1,ResidualFiles.missing m.1.1.2,
    ResidualFiles.missing m.1.2,ResidualFiles.missing m.2,same]

theorem untouched (ok : inverse r c before bad tip candidate = true)
    (stable : same (before.lookup p) (bad.lookup p) = true) :
    candidate.lookup p = tip.lookup p := by
  have x := point ok p
  simp [correct,stable] at x
  exact ResidualFiles.compared x

theorem touched (ok : inverse r c before bad tip candidate = true)
    (stable : same (tip.lookup p) (bad.lookup p) = true) :
    candidate.lookup p = before.lookup p := by
  by_cases h : same (before.lookup p) (bad.lookup p) = true
  · exact (untouched ok h).trans ((ResidualFiles.compared stable).trans
      (ResidualFiles.compared h).symm)
  have x := point ok p
  simp [correct,h,stable] at x
  exact ResidualFiles.compared x

theorem fixForward (ok : inverse r c before bad tip candidate = true)
    (fixed : same (tip.lookup p) (before.lookup p) = true) :
    candidate.lookup p = before.lookup p := by
  by_cases sameTip : same (before.lookup p) (bad.lookup p) = true
  · exact (untouched ok sameTip).trans (ResidualFiles.compared fixed)
  apply ResidualFiles.compared
  simpa [correct,sameTip,fixed] using point ok p

theorem modeConflict (ok : correct r c b a t p = true)
    (dirty : same a b = false) (special : regular b a t p = false) :
    (t = b ∨ t = a) ∧ p = a := by
  simp [correct,dirty,special] at ok
  exact ⟨ok.1.imp ResidualFiles.compared ResidualFiles.compared,ResidualFiles.compared ok.2⟩

theorem intermediate (ok : correct r c b a t p = true)
    (both : same a b = false) (later : same t b = false) (fixed : same t a = false) :
    regular b a t p = true ∧ ∃ x y z out, observe c r b = some x ∧ observe c r a = some y ∧
      observe c r t = some z ∧ observe c r p = some out ∧ compare x y z out = true := by
  simp only [correct,both,later,fixed,Bool.false_eq_true,if_false,Bool.or_self,
    Bool.and_eq_true,file,Option.any_eq_true] at ok
  obtain ⟨reg,x,f,y,g,z,h,u,i,j⟩ := ok
  exact ⟨reg,x,y,z,u,f,g,h,i,j⟩

theorem exactMerge (ok : file r c b a t p = true)
    (x : observe c r b = some (some bad)) (y : observe c r a = some (some pre))
    (z : observe c r t = some (some tip)) (w : observe c r p = some (some out)) :
    MyersBudget.decision bad pre tip = some out ∧ LineMerge.merge bad pre tip = some out := by
  exact RevertEvidence.exactMerge (by simpa [file,x,y,z,w,RevertEvidence.compare] using ok)

theorem laterOnly
    (noBytes : ∃ v ∈ [b,a,t,p], observe c r v = some none) :
    ∃ d ∈ r.removed, ∃ i, (d,i) ∈ c.erasures ∧ c.ordinal < i := by
  obtain ⟨v,_,hit⟩ := noBytes
  obtain ⟨d,mem,⟨i,erased⟩,lt⟩ := RevertEvidence.missing hit
  exact ⟨d,mem,i,erased,lt i erased⟩

def header (r : Reader) (repo : String) (id : Digest) : Option Header := do
  let h ← fetch r.hash id (← opened r id 6)
  guard (h.repo = repo)
  return h

def snapshot (r : Reader) (ts : Trees) (repo : String) (rev : Digest) : Option Leaves := do
  ts.lookup (← header r repo rev).root

def base (r : Reader) (ts : Trees) (repo : String) (id : Digest) : Option Leaves := do
  match (← header r repo id).base with
  | none => return []
  | some pre => snapshot r ts repo pre

structure Proof where
  before : Leaves
  during : List Leaves
  after : Leaves
  result : RevertShape.Result

def inspect (r : Reader) (c : Cut) (ts : Trees) (repo : String) (s : State)
    (binding : Binding) (scopes : List Digest) (x : LandingGroup.Row) : Option Proof := do
  let span ← ReleaseLineage.removal s binding scopes
  let endAt ← span.getLast?
  let rev ← header r repo x.revision
  guard (rev.origin = 6 ∧ rev.base = some endAt ∧ RevisionBasis.ended x rev)
  let before ← base r ts repo binding.start
  let during ← span.mapM (snapshot r ts repo)
  let after ← ts.lookup rev.root
  let result := classify r c before after during (decide (endAt ≠ binding.start))
  guard (RevertShape.valid result)
  return ⟨before,during,after,result⟩

theorem confirmed (ok : inspect r c ts repo s binding scopes x = some v) :
    ∃ span tip rev, span = ReleaseLineage.interval s binding ∧
      RetractionRange.admitted binding span scopes = true ∧ span.getLast? = some tip ∧
      header r repo x.revision = some rev ∧ rev.origin = 6 ∧ rev.base = some tip ∧
      RevisionBasis.ended x rev = true ∧ base r ts repo binding.start = some v.before ∧
      span.mapM (snapshot r ts repo) = some v.during ∧ ts.lookup rev.root = some v.after ∧
      v.result = classify r c v.before v.after v.during (decide (tip ≠ binding.start)) ∧
      RevertShape.valid v.result = true := by
  simp [inspect,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨span,a,tip,b,rev,c,⟨d,e,f⟩,_,old,_,all,_,out,valid,rfl⟩ := ok
  obtain ⟨eq,_,_,covered⟩ := ReleaseLineage.inclusive a
  exact ⟨_,_,_,eq,covered,b,c,d,e,f,old,all,out,by simp,valid⟩

def clause : Data → Option Binding
  | .array [_,.nat 17,.array (_::.array [_,_,_,_,_,_,_,_,_,_,_,ret]::_)] => do
    RetractionRange.parse (← JournalCbor.encodeAt 32 ret)
  | _ => none

def check (r : Reader) (c : Cut) (ts : Trees) (h : History) (e : Data) (affected : List Digest) :
    Option Proof := do
  let w ← LandingGroup.unpack e
  let [x] := w.rows | none
  let b ← clause e
  let s ← ReleaseLineage.state h w.branch
  guard (w.prior.map LandingGroup.Tip.revision = s.sequence.getLast?)
  inspect r c ts w.branch.1 s b affected x

theorem preFrame (ok : check r c ts h e scopes = some p) :
    ∃ w x b s, LandingGroup.unpack e = some w ∧ w.rows = [x] ∧ clause e = some b ∧
      ReleaseLineage.state h w.branch = some s ∧
      w.prior.map LandingGroup.Tip.revision = s.sequence.getLast? ∧
      inspect r c ts w.branch.1 s b scopes x = some p := by
  simp [check,Option.bind_eq_some_iff] at ok
  obtain ⟨w,unpacked,ok⟩ := ok
  split at ok
  · rename_i x row
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨b,parsed,s,old,t,valid⟩ := ok
    exact ⟨w,x,b,s,unpacked,row,parsed,old,t,valid⟩
  · contradiction


-- If the tip is itself the target, an unchanged candidate cannot be a
-- selective inverse or a fix-forward. A content-neutral tip can still
-- be retracted by the full rollback rule.
theorem soloInverse (self : rollback tip tip = true) :
    inverse r c before tip tip tip = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have reflexive (p : RepositoryAccess.Path) : same (tip.lookup p) (tip.lookup p) = true := by
    by_cases h : p ∈ tip.map Prod.fst
    · apply Classical.byContradiction
      intro no
      have m : p ∈ changed ⟨tip,tip⟩ :=
        List.mem_filter.mpr ⟨by simp [h],
          by simp [no]⟩
      simp only [rollback,List.isEmpty_iff] at self
      rw [self] at m
      contradiction
    simp [ResidualFiles.missing h,same]
  apply progress ok
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p m
  have off : (!same (before.lookup p) (tip.lookup p)) = true := (List.mem_filter.mp m).2
  rw [← touched ok (reflexive p),reflexive] at off
  contradiction

theorem sameTip (self : rollback tip tip = true) :
    restored r c before tip [tip] false = rollback before tip := by
  simp [restored,classify,RevertShape.valid,soloInverse self]

#print axioms soloInverse
#print axioms sameTip
#print axioms exactRollback
#print axioms forms
#print axioms selective
#print axioms forward
#print axioms progress
#print axioms point
#print axioms untouched
#print axioms touched
#print axioms fixForward
#print axioms modeConflict
#print axioms intermediate
#print axioms exactMerge
#print axioms laterOnly
#print axioms confirmed
#print axioms preFrame

end Wvn.RevertPoint
