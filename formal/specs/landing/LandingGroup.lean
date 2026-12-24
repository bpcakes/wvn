import CallerGrant
import EpochOwner
import EvidenceClosure

/- PS-WIRE-LOG-05, PS-MUT-LAND-01. Read every tag 17 from the
   actual array. Validate on one pre-frame state and overlay the
   complete group. No parser or policy classifier is invoked here.
   Indexed object checks and approval authorization are separate. -/
namespace Wvn.LandingGroup
open WireCbor (Data)
open SequenceWire (Digest readDigest)
open RecordCbor (decode)

abbrev Branch := String × String

structure Tip where
  revision : Digest
  policy : Digest
  deriving DecidableEq

abbrev View := Branch → Option Tip

structure Row where
  change : String
  envelope : Data
  approval : ApprovalAuthority.Record
  revision : Digest
  base : Option Digest
  root : Digest
  projection : Option Digest
  intent : Digest
  last : Bool

def item (repo : String) : Data → Option Row
  | .array [.text change,.array [.bytes raw,auth,sig],rev,base,root,projected,intent,_,.flag last] => do
    let a ← ApprovalAuthority.parse (← decode raw)
    let id ← Digest.read rev
    let tree ← Digest.read root
    let direct ← readDigest projected
    guard (a.repo = repo ∧ a.change = change ∧
      (direct = none → id = a.rev ∧ tree = a.root))
    return ⟨change,.array [.bytes raw,auth,sig],a,id,← readDigest base,tree,direct,← Digest.read intent,last⟩
  | _ => none

def chain (previous : Option Digest) : List Row → Option Digest
  | [] => none
  | i::xs => do
    guard (i.base = previous ∧ i.last = xs.isEmpty)
    if xs.isEmpty then some i.revision else chain (some i.revision) xs

structure Window where
  raw : Data
  groupId : String
  branch : Branch
  prior : Option Tip
  basis : Option Tip
  post : Tip
  rows : List Row

def previous : Option Digest → Option Digest → Option (Option Tip)
  | none,none => some none
  | some d,some p => some (some ⟨d,p⟩)
  | _,_ => none

-- PS-MUT-LAND-01 permits a vacant branch to name a landed base
-- and omit its policy only for BootstrapPolicy. These three constants
-- are the canonical kind 13 digests of the fixed bootstrap record.
-- The interoperability suite recomputes them from the pinned bytes.
def bootstrap : Nat → Option Digest
  | 1 => some { alg := 1, bytes := ⟨#[
      181,168,116,97,58,48,177,27,65,31,60,155,22,26,117,23,
      89,149,17,218,235,249,215,160,64,89,118,252,41,194,89,181]⟩ }
  | 2 => some { alg := 2, bytes := ⟨#[
      179,76,0,3,138,204,34,11,126,144,131,243,108,78,79,255,
      247,9,10,152,10,134,34,24,105,206,144,8,208,70,87,56,
      11,10,117,173,187,33,57,210,120,217,245,213,104,116,164,39]⟩ }
  | 3 => some { alg := 3, bytes := ⟨#[
      228,239,231,4,153,125,247,143,188,112,143,77,183,104,128,60,
      154,199,64,30,75,175,96,175,163,81,3,97,177,190,116,105,
      106,196,62,199,59,73,36,200,38,76,180,24,113,9,125,216,
      43,197,205,210,173,166,82,40,135,194,9,181,221,214,137,152]⟩ }
  | _ => none

def basisPolicy (tip first old : Option Digest) :=
  match tip,first,old with
  | none,some d,none => bootstrap d.alg
  | _,_,_ => old

theorem implicitFork : basisPolicy none (some d) none = bootstrap d.alg := rfl
theorem livePolicy : basisPolicy (some t) first old = old := rfl
theorem explicitPolicy : basisPolicy tip first (some d) = some d := by
  cases tip <;> cases first <;> rfl

def unpack (e : Data) : Option Window := do
  guard (LogSchemas.inspect e = some 17)
  let .array [.text repo,_,.array (.text group ::
    .array [_,.text branch,tip,old,new,.array changes,_,_,_,_,_,_]::_)] := e | none
  let base ← readDigest tip
  let rows ← changes.mapM (item repo)
  let first ← rows.head?
  let origin := base.or first.base
  let pre ← previous origin (basisPolicy base first.base (← readDigest old))
  let last ← chain origin rows
  return ⟨e,group,(repo,branch),if base.isSome then pre else none,pre,
    ⟨last,← Digest.read new⟩,rows⟩

-- A vacant branch may fork only from a prior landed revision of this
-- Repository. That revision supplies the policy without occupying the tip.
def anchored (landed : String → Tip → Bool) (w : Window) :=
  match w.prior, w.basis with
  | none, some b => landed w.branch.1 b
  | _, _ => decide (w.prior = w.basis)

theorem fork (yes : anchored landed w = true)
    (vacant : w.prior = none) (origin : w.basis = some b) :
    landed w.branch.1 b = true := by
  simpa [anchored,vacant,origin] using yes

theorem occupied (yes : anchored landed w = true) (live : w.prior = some b) :
    w.basis = some b := by
  simpa [anchored,live,eq_comm] using yes

def selected (es : List Data) :=
  es.filter (fun d => decide (LogSchemas.inspect d = some 17))

def group (xs : List Window) (id : String) := xs.filter (fun w => w.groupId == id)

def shape (xs : List Window) :=
  decide (0 < xs.length ∧ xs.length ≤ 64 ∧ (xs.map Window.branch).Nodup) &&
  xs.all (fun w => decide ((group xs w.groupId).length ≤ 16 ∧
    ((group xs w.groupId).map (fun x => x.branch.1)).Nodup))

def applyAll (before : View) (xs : List Window) : View := fun b =>
  match xs.find? (fun w => decide (w.branch = b)) with
  | none => before b
  | some w => some w.post

def commit (s : View) (es : List Data) : Option View := do
  let ids ← es.mapM LogSchemas.inspect
  guard (es.length ≤ 64 ∧ 0 ∉ ids ∧ 1 ∉ ids ∧ 20 ∉ ids)
  let xs ← (selected es).mapM unpack
  guard (shape xs ∧ xs.all (fun w => decide (s w.branch = w.prior)))
  return applyAll s xs

theorem approved (ok : item repo wire = some i) :
    i.approval.repo = repo ∧ i.approval.change = i.change ∧
    (i.projection = none → i.revision = i.approval.rev ∧ i.root = i.approval.root) := by
  unfold item at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,a,_,_,_,_,_,_,_,guarded,_,_,_,_,rfl⟩ := ok
    exact guarded
  · contradiction

theorem succession (ok : chain start (i::xs) = some rev) :
    i.base = start ∧ i.last = xs.isEmpty ∧
    (if xs.isEmpty then i.revision = rev else chain (some i.revision) xs = some rev) := by
  simp [chain,guard,Option.bind_eq_some_iff] at ok
  split <;> simp_all

theorem lastItem (ok : chain start rows = some rev) :
    ∃ i ∈ rows, i.last = true ∧ i.revision = rev := by
  induction rows generalizing start with
  | nil => contradiction
  | cons i rows ih =>
    obtain ⟨_,tag,next⟩ := succession ok
    split at next
    · exact ⟨i,.head _,tag.trans (by assumption),next⟩
    · obtain ⟨j,m,h⟩ := ih next
      exact ⟨j,.tail _ m,h⟩

theorem slot (ok : unpack e = some w) :
    LogSchemas.inspect e = some 17 ∧ w.raw = e ∧
    (∀ i ∈ w.rows, i.approval.repo = w.branch.1 ∧ i.approval.change = i.change ∧
      (i.projection = none → i.revision = i.approval.rev ∧ i.root = i.approval.root)) ∧
    ∃ i ∈ w.rows, i.last = true ∧ i.revision = w.post.revision := by
  simp [unpack,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨check,rest⟩ := ok
  split at rest
  · simp [Option.bind_eq_some_iff] at rest
    obtain ⟨_,_,ys,bound,_,_,_,_,_,_,_,ch,_,_,rfl⟩ := rest
    refine ⟨check,rfl,?_,lastItem ch⟩
    intro i mem
    obtain ⟨v,_,hit⟩ := EvidenceClosure.allOutputs bound mem
    exact approved hit
  · contradiction

theorem all (ok : commit s es = some t) :
    ∃ xs, (selected es).mapM unpack = some xs ∧ shape xs = true ∧
    (∀ w ∈ xs, s w.branch = w.prior) ∧ t = applyAll s xs := by
  simp [commit,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,xs,a,⟨b,c⟩,rfl⟩ := ok
  exact ⟨xs,a,b,c,rfl⟩

theorem installed (ok : shape xs = true) (m : w ∈ xs) :
    applyAll s xs w.branch = some w.post := by
  have unique := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2.2
  clear ok
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨h,nd⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp m with rfl|later
    · simp [applyAll]
    · have diff : y.branch ≠ w.branch := fun eq => h (List.mem_map.mpr ⟨w,later,eq.symm⟩)
      simpa [applyAll,diff] using ih later nd

theorem outside (miss : b ∉ xs.map Window.branch) : applyAll s xs b = s b := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map,List.mem_cons,not_or] at miss
    simpa [applyAll,Ne.symm miss.1] using ih miss.2

theorem atom (ok : commit s es = some t) (inside : e ∈ es)
    (tag : LogSchemas.inspect e = some 17) :
    ∃ w, unpack e = some w ∧ s w.branch = w.prior ∧ t w.branch = some w.post ∧
    ∃ i ∈ w.rows, i.last = true ∧ i.revision = w.post.revision := by
  obtain ⟨xs,parsed,bounded,seen,rfl⟩ := all ok
  have eligible : e ∈ selected es := List.mem_filter.mpr ⟨inside,decide_eq_true tag⟩
  obtain ⟨w,m,hit⟩ := EvidenceClosure.allInputs parsed eligible
  exact ⟨w,hit,seen _ m,installed bounded m,(slot hit).2.2.2⟩

theorem anyStale (inside : e ∈ es) (hit : unpack e = some w)
    (stale : s w.branch ≠ w.prior) : commit s es = none := by
  cases h : commit s es with
  | none => rfl
  | some t =>
    obtain ⟨v,p,matchTip,_⟩ := atom h inside (slot hit).1
    rw [hit] at p
    cases p
    exact False.elim (stale matchTip)

theorem oneGroup (ok : shape xs = true) (m : w ∈ xs) :
    1 ≤ (group xs w.groupId).length ∧ (group xs w.groupId).length ≤ 16 ∧
    (xs.map Window.branch).Nodup ∧
    ((group xs w.groupId).map (fun x => x.branch.1)).Nodup := by
  obtain ⟨limits,each⟩ := Bool.and_eq_true_iff.mp ok
  have here : w ∈ group xs w.groupId := by simp [group,m]
  obtain ⟨bound,distinct⟩ := of_decide_eq_true (List.all_eq_true.mp each _ m)
  exact ⟨List.length_pos_of_mem here,bound,(of_decide_eq_true limits).2.2,distinct⟩

theorem revisionOf (valid : previous rev policy = some p) :
    p.map Tip.revision = rev ∧ p.map Tip.policy = policy := by
  unfold previous at valid
  split at valid <;> cases valid <;> exact ⟨rfl,rfl⟩

theorem firstBase (ok : unpack e = some w) :
    ∃ row rest, w.rows = row :: rest ∧ row.base = w.basis.map Tip.revision ∧
      (w.prior = none ∨ w.prior = w.basis) := by
  simp [unpack,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,rest⟩ := ok
  split at rest
  · simp [Option.bind_eq_some_iff] at rest
    obtain ⟨expected,_,rows,_,r,first,_,_,_,prior,_,chainOK,_,_,rfl⟩ := rest
    cases rows with
    | nil => contradiction
    | cons x xs =>
      exact ⟨x,xs,rfl,(succession chainOK).1.trans (revisionOf prior).1.symm,
        by simp only; split <;> simp⟩
  · contradiction

-- A fork can point to an interior item of an earlier atomic batch. Every
-- multi-item batch has one effective policy under PS-MUT-LAND-01.
def supports (history : List Data) (repository : String) (base : Tip) :=
  history.any fun e => (unpack e).any fun w =>
    decide (w.branch.1 = repository ∧ w.post.policy = base.policy) &&
      w.rows.any (fun x => decide (x.revision = base.revision))

theorem support (ok : supports history repo b = true) :
    ∃ e ∈ history, ∃ w, unpack e = some w ∧ w.branch.1 = repo ∧ w.post.policy = b.policy ∧
      ∃ x ∈ w.rows, x.revision = b.revision := by
  simp only [supports,List.any_eq_true,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨e,mem,w,hit,⟨r,p⟩,x,row,rev⟩ := ok
  exact ⟨e,mem,w,hit,r,p,x,row,rev⟩

#print axioms implicitFork
#print axioms livePolicy
#print axioms explicitPolicy
#print axioms fork
#print axioms occupied
#print axioms approved
#print axioms succession
#print axioms lastItem
#print axioms slot
#print axioms all
#print axioms installed
#print axioms outside
#print axioms atom
#print axioms anyStale
#print axioms oneGroup
#print axioms revisionOf
#print axioms firstBase
#print axioms support

end Wvn.LandingGroup
