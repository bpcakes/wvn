import JobAccess
import QueueAllocation

/- PS-MUT-PUB-01, PS-MUT-QUE-01, PS-MUT-LAND-01. RepoQueueSeq reserves
   the Repository-wide allocator, including across Branches. -/
namespace Wvn.WorkAccess
open SlotAuthority FrameIndependence
open WireCbor (Data)
open SequenceWire (readString)
open JobAccess (packs evidence)

def edited (_ : Index) (r c : String) (extra : List Key) (mutates := true) : Step :=
  plain (if mutates then [.repoQueueSeq r] else []) (.repoChange r c :: extra)

def approve (s : Index) (r idem : String) (msg : Data) : Option Step := do
  let (a,ks) ← approval s r 12 msg
  return plain (.repoChange r a.change :: ks)
    [.repoApproval r a.change,.idem (some r) a.actor idem]

def failure (s : Index) (r : String) : Data → Option (List Key)
  | .array [.nat 0,_] => some []
  | .array [.nat 1,.array [_,_,_,_,.array ids]] => return Key.allReceipts r :: JobAccess.scan s r ++ (← JobAccess.lookup s r ids true)
  | _ => none

def enqueue (r br c : String) (parent : Option String) : Step :=
  plain (.repoApproval r c :: parent.toList.map (Key.repoChange r))
    [.repoQueue r br,.repoChange r c,.repoQueueSeq r]

def queue (s : Index) (r : String) : Data → Option Step
  | .array [.nat 0,.array [_,.text br,.text c,_,parent,_]] => return enqueue r br c (← readString parent)
  | .array [.nat 1,.array [.text br,.text c]] =>
    some (plain [.repoQueue r br,.repoQueueSeq r] [.repoChange r c])
  | .array [.nat 2,.array [.text br,.text c,_,why]] => do
    let rs ← failure s r why
    return plain (.repoQueueSeq r :: .repoBranchTip r br :: .repoTaint r none :: rs)
      [.repoQueue r br,.repoChange r c]
  | _ => none

def retract (r : String) : Data → Option (List Key)
  | .null => some []
  | .array [_,_,.array xs,.flag _] => do
    let ds ← xs.mapM hexId
    return Key.repoTaint r none :: ds.map (fun d => Key.repoTaint r (some d))
  | _ => none

def votes (r : String) : Data → Option Step
  | .null => some (plain [] [])
  | .array [_,_,.array xs,_] => do
    let seen ← xs.mapM fun v => (command (some r) 17 v).map Prod.fst
    return seen.foldl add (plain [] [])
  | _ => none

def item (s : Index) (r : String) : Data → Option (String × List Key)
  | .array (.text c::msg::_) => do
    let (a,ks) ← approval s r 0 msg
    guard (a.change = c)
    return (c,.repoApproval r c :: ks)
  | _ => none

def coLanded (r b : String) : Data → Bool
  | .array pairs => pairs.any fun x => match x with
    | .array [.text a,.text t] => a == r && t == b
    | _ => false
  | _ => false

def other (s : Index) (paired : Data) : Data → Option (List Key)
  | .array [.text r,.text b,d,_nonce] => do
    let keys := evidence s r (← hexId d) ++ JobAccess.active s r
    return if coLanded r b paired then keys else .repoBranchTip r b :: keys
  | _ => none

def projected : Data → Bool
  | .array (_::_::_::_::_::pr::_) => !LogSchemas.notPresent pr
  | _ => false

def tierReads (r : String) (xs : List Data) : List Key :=
  if xs.any projected then [.tierThree r] else []

theorem projectedScan (inWindow : x ∈ xs) (reuse : projected x = true) :
    Key.tierThree r ∈ tierReads r xs := by
  have found : xs.any projected = true := List.any_eq_true.mpr ⟨x,inWindow,reuse⟩
  simp [tierReads,found]

-- PS-WIRE-LOG-05 consults the set of occupied Branches and their active
-- policies when creating a Branch. A candidate predicate read protects
-- both an existing policy and an insertion into an initially empty set.
def tipReads (r : String) : Data → List Key
  | .null => [.allBranchTips r]
  | _ => []

def landing (s : Index) (r : String) : Data → Option Step
  | .array [_,.text b,expected,_,_,.array xs,.array refs,.array ys,paired,.array pins,ex,undo] => do
    let selected ← xs.mapM (item s r)
    let changes := selected.map Prod.fst
    let uses := selected.flatMap Prod.snd
    let pre ← JobAccess.lookup s r refs
    let consumers ← ys.mapM (other s paired)
    let scores ← votes r ex
    let rs := Key.repoQueueSeq r :: tipReads r expected ++ tierReads r xs ++ uses ++ pre ++ consumers.flatten ++ (← packs (some r) pins)
    let ws := Key.repoBranchTip r b :: Key.repoQueue r b :: changes.map (Key.repoChange r) ++
      (← retract r undo)
    return add (plain rs ws) scores
  | _ => none

theorem newBranchReads
    (land : landing s r (.array [owner,.text branch,.null,prior,current,.array items,
      .array refs,.array otherRefs,paired,.array pins,ex,undo]) = some a) :
    Key.allBranchTips r ∈ a.uses.reads := by
  simp [landing,Option.bind_eq_some_iff] at land
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := land
  simp [add,tipReads,plain]

theorem newBranchCut
    (land : landing s r (.array [owner,.text branch,.null,prior,current,.array items,
      .array refs,.array otherRefs,paired,.array pins,ex,undo]) = some a)
    (sibling : Key.repoBranchTip r br ∈ b.writes) :
    independent a.uses b = false ∧ independent b a.uses = false := by
  have bad : independent b a.uses ≠ true := fun good =>
    branchScan (Bool.and_eq_true_iff.mp good).1 sibling (newBranchReads land)
  exact ⟨Bool.eq_false_iff.mpr (fun good => bad (FrameIndependence.symm good)), Bool.eq_false_iff.mpr bad⟩

-- An empty affected-scope list changes eligibility without advancing
-- any scope counter. The Repository predicate also protects
-- that change. Writers reserve it for a retract, never for a plain advance.
theorem lineage (ok : retract r undo = some writes) (present : undo ≠ .null) :
    Key.repoTaint r none ∈ writes := by
  unfold retract at ok
  split at ok
  · contradiction
  · simp [Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact .head _
  · contradiction

theorem retracting
    (land : landing s r (.array [owner,.text branch,old,prior,current,.array items,
      .array refs,.array otherRefs,paired,.array pins,ex,undo]) = some a)
    (present : undo ≠ .null) : Key.repoTaint r none ∈ a.uses.writes := by
  simp [landing,Option.bind_eq_some_iff] at land
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rw,rfl⟩ := land
  simp [add,plain,lineage rw present]

theorem readsLineage (pub : JobAccess.publish s r args = some a) :
    Key.repoTaint r none ∈ a.uses.reads := by
  unfold JobAccess.publish at pub
  split at pub
  · simp [JobAccess.lookup,Option.bind_eq_some_iff] at pub
    obtain ⟨_,⟨_,⟨_,_,rfl⟩,rfl⟩,_,_,rfl⟩ := pub
    simp [evidence]
  · contradiction

theorem releaseCut
    (land : landing s r (.array [owner,.text branch,old,prior,current,.array items,
      .array refs,.array otherRefs,paired,.array pins,ex,undo]) = some a)
    (present : undo ≠ .null) (pub : JobAccess.publish s r args = some b) :
    independent a.uses b.uses = false ∧ independent b.uses a.uses = false := by
  have bad : independent a.uses b.uses ≠ true := fun good =>
    exclude (Bool.and_eq_true_iff.mp good).1 (retracting land present)
      (Or.inl (readsLineage pub))
  exact ⟨Bool.eq_false_iff.mpr bad, Bool.eq_false_iff.mpr (fun good => bad (FrameIndependence.symm good))⟩

def sequenceKeys (r : String) (tag : Nat) (args : List Data) : Option Step :=
  match tag,args with
  | 0,.text k::_ => some (plain [] [.repoSeq r k])
  | 1,.array [.text id,toRepo,.nat dom,.text k]::_::release::_ => do
    let x ← readString release
    return plain (x.toList.map (Key.repoRelease r)) [.repoIrreversible id (← readString toRepo) dom k]
  | _,_ => none

-- Module replay and admission use the same actor-or-node cell.
def moduleKeys (scope : Option String) (ns eventName actor token : String) : List Key :=
  [.repoModule scope ns eventName,.idem scope actor token]

theorem moduleActor : Key.idem r actor token ∈ moduleKeys r ns eventName actor token := by
  simp [moduleKeys]

theorem onlyActor (distinct : sponsor ≠ actor) :
    Key.idem r sponsor token ∉ moduleKeys r ns eventName actor token := by
  simp [moduleKeys,distinct]

def extensions (s : Index) (r : Option String) : List Data → Option Step
  | [.text ns,ver,.text eventName,data,.array xs,.array ys,.text token,auth] => do
    let pin ← packs r xs
    let drop ← ys.mapM fun row => do
      let .array [_ ,.text k,_,_,_] := row | none
      return Key.repoPack (← r) k
    let (keys,ids) ← match auth with
      | .null => do
        let .nat 1 := ver | none
        let .bytes raw := data | none
        guard (ns = "sys.packs" ∧ raw.size = 0)
        let w ← s.writer
        pure ([],moduleKeys r ns eventName w token)
      | .array [.array rows,_,_] => do
        guard (ns ≠ "sys.packs")
        let gs ← rows.mapM grant
        let leaf ← gs.getLast?
        pure (RoleMatrix.reads (← r) leaf.sponsor 21 ++ (← chain s rows),
              moduleKeys r ns eventName leaf.actor token)
      | _ => none
    return plain keys (ids ++ drop ++ pin)
  | _ => none

theorem queuedWithdrawal :
    queue s r (.array [.nat 1,.array [.text b,.text c]]) =
      some (plain [.repoQueue r b,.repoQueueSeq r] [.repoChange r c]) := rfl

theorem parentRead (parent : String) :
    Key.repoChange r parent ∈ (enqueue r b c (some parent)).uses.reads := by
  simp [enqueue,plain]

theorem allocation : admit [(enqueue r b c p).uses,(enqueue r b' c' p').uses] = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  exact pairConflict (k := Key.repoQueueSeq r) allowed
    (by simp [enqueue,plain]) (Or.inr (by simp [enqueue,plain]))

theorem evictionWrites
    (accepted : queue s r (.array [.nat 2,.array [.text b,.text c,q,why]]) = some a) :
    a.uses.writes = [.repoQueue r b,.repoChange r c] := by
  simp [queue,Option.bind_eq_some_iff] at accepted
  obtain ⟨_,_,rfl⟩ := accepted
  rfl

theorem downstream (solo : coLanded r b paired = false)
    (parsed : other s paired (.array [.text r,.text b,d,_nonce]) = some xs) :
    Key.repoBranchTip r b ∈ xs := by
  simp [other,solo,Option.bind_eq_some_iff] at parsed
  obtain ⟨_,_,rfl⟩ := parsed
  exact .head _

#print axioms projectedScan
#print axioms newBranchReads
#print axioms newBranchCut
#print axioms lineage
#print axioms retracting
#print axioms readsLineage
#print axioms releaseCut
#print axioms moduleActor
#print axioms onlyActor
#print axioms queuedWithdrawal
#print axioms allocation
#print axioms parentRead
#print axioms evictionWrites
#print axioms downstream

end Wvn.WorkAccess
