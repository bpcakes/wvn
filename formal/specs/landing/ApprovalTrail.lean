import LandingPolicy

/- PS-WIRE-POL-01 and PS-MUT-LAND-01. Construct ancestry and cumulative
   exclusions from the prefix of this Repository and this Change.
   A base_revision in another Change is not a parent in this graph.
   All historical headers are authenticated kind 6 members. The caller
   has already checked each slot at its own admission point. -/
namespace Wvn.ApprovalTrail
open EvidenceClosure (Reader opened)
open WireCbor (Data)
open SequenceWire (Digest)
open CheckHistory (History Block)
open ApprovalAuthority (Record)
open LandingGroup (Row)

structure Author where
  actor : String
  sponsor : String
  thread : String
  deriving DecidableEq

inductive Fact
  | publish (rev : Digest) (parents : List Digest) (credit : Option Author)
  | land (rev : Digest)
  deriving DecidableEq

def read (r : Reader) (repo change : String) : Data → Option (List Fact)
  | .array [.text scope,.nat 10,.array [.text c,id,_,_,_,_,_,_,.text actor,.text sponsor,_,_,auth]] => do
    if scope ≠ repo ∨ c ≠ change then return []
    let rev ← Digest.read id
    let bytes ← opened r rev 6
    let hdr ← RevisionBasis.fetch r.hash rev bytes
    guard (hdr.repo = repo ∧ hdr.change = change ∧ hdr.actor = actor ∧ hdr.sponsor = sponsor)
    let .array (_::_::_::_::.array parents::_) ← RecordCbor.decode bytes | none
    let writer := RecordEquality.same 8 auth (.array [.nat 2,.array []])
    return [.publish rev (← parents.mapM Digest.read)
      (if writer then none else some ⟨actor,sponsor,hdr.thread⟩)]
  | d@(.array [.text scope,.nat 17,_]) => do
    if scope ≠ repo then return []
    let w ← LandingGroup.unpack d
    return (w.rows.filter fun x => x.change == change).map fun x => .land x.revision
  | .array [_,.nat tag,_] => if tag = 10 ∨ tag = 17 then none else some []
  | _ => none

def facts (r : Reader) (a : Record) (h : History) : Option (List Fact) :=
  ((h.flatMap Block.slots).mapM (read r a.repo a.change)).map List.flatten

def advance (root : Digest) (seen : List Digest) : Fact → List Digest
  | .publish d ps _ =>
    if d = root ∨ ps.any (fun p => decide (p ∈ seen)) then d::seen else seen
  | .land _ => seen

def reaches (xs : List Fact) (root : Digest) := xs.foldl (advance root) []

inductive Route (xs : List Fact) (root : Digest) : Digest → Prop
  | start (existsRoot : Fact.publish root ps credit ∈ xs) : Route xs root root
  | extend (prev : Route xs root p) (published : Fact.publish d ps credit ∈ xs)
      (parent : p ∈ ps) : Route xs root d

theorem walk (subset : ys ⊆ xs) (prior : ∀ d ∈ seen, Route xs root d) :
    ∀ d ∈ List.foldl (advance root) seen ys, Route xs root d := by
  induction ys generalizing seen with
  | nil => exact prior
  | cons y ys ih =>
    rw [List.foldl_cons]
    apply ih (List.Subset.trans (by intro a b; exact List.mem_cons_of_mem _ b) subset)
    intro d reached
    have mem : y ∈ xs := subset List.mem_cons_self
    cases y with
    | land _ => exact prior d reached
    | publish k ps auth =>
      simp only [advance] at reached
      split at reached
      · rename_i ok
        rcases List.mem_cons.mp reached with rfl|old
        · rcases ok with rfl|p
          · exact .start mem
          · obtain ⟨a,step,inPath⟩ := List.any_eq_true.mp p
            exact .extend (prior _ (of_decide_eq_true inPath)) mem step
        · exact prior _ old
      · exact prior _ reached

theorem path (hit : d ∈ reaches xs root) : Route xs root d := by
  exact walk (ys:=xs) (seen:=[]) (by exact fun _ h => h) (by simp) _ hit

def excludes (a : Record) : Fact → Bool
  | .publish _ _ (some q) => decide (q.actor ≠ a.actor ∧ q.thread ≠ a.thread)
  | _ => true

def independent (a : Record) (xs : List Fact) :=
  xs.all fun f => match f with
    | .publish _ _ (some q) => decide (a.sponsor ≠ q.sponsor)
    | _ => true

def validate (a : Record) (approved current : List Fact) (head : Digest) :=
  decide (a.rev ∈ reaches approved a.rev ∧ head ∈ reaches current a.rev ∧
    Fact.land a.rev ∉ current ∧ Fact.land head ∉ current) &&
    current.all (excludes a)

theorem ancestor (ok : validate a approved current head = true) :
    Route approved a.rev a.rev ∧ Route current a.rev head ∧
    Fact.land a.rev ∉ current ∧ Fact.land head ∉ current := by
  obtain ⟨past,live,fresh⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  exact ⟨path past,path live,fresh⟩

theorem authors (ok : validate a approved current head = true)
    (credit : Fact.publish d ps (some q) ∈ current) :
    q.actor ≠ a.actor ∧ q.thread ≠ a.thread := by
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ credit
  exact of_decide_eq_true one

theorem sponsors (ok : independent a xs = true)
    (credit : Fact.publish d ps (some q) ∈ xs) : a.sponsor ≠ q.sponsor := by
  exact of_decide_eq_true (List.all_eq_true.mp ok _ credit)

theorem internal (s : List Fact) :
    independent a (Fact.publish d ps none :: s) = independent a s ∧
    excludes a (Fact.publish d ps none) = true := by simp [independent,excludes]

def check (r : Reader) (h : History) (n : Nat) (x : Row) : Option Bool := do
  guard (n ≤ h.length)
  let a := x.approval
  let old ← facts r a (h.take n)
  let live ← facts r a h
  guard (validate a old live x.revision)
  return independent a live

theorem atBothCuts (ok : check r h n x = some b) :
    n ≤ h.length ∧ ∃ old live,
      facts r x.approval (h.take n) = some old ∧ facts r x.approval h = some live ∧
      validate x.approval old live x.revision = true ∧ independent x.approval live = b := by
  simp [check,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨t,a,old,c,live,passed,rfl⟩ := ok
  exact ⟨t,a,c,old,live,passed,rfl⟩

#print axioms walk
#print axioms path
#print axioms ancestor
#print axioms authors
#print axioms sponsors
#print axioms internal
#print axioms atBothCuts

end Wvn.ApprovalTrail
