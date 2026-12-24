import WorkAccess
import ControlAccess
import QueueKeys

/- PS-MUT-00, PS-PROJ-01. Executable FootprintKey
   selection across the 22 tags. Validate all slots against the same
   identity, queue and evidence indices. Project a frame only after
   all read/write comparisons. A match does not establish that each
   operation's transitive semantic dependencies have been declared. -/
namespace Wvn.FrameSelectors
open FrameIndependence SlotAuthority
open FootprintWire (Sample)
open WireCbor (Data)
open SequenceWire (readDigest readString)

def clientStep (s : Index) (r : String) (op : Nat) (fs : List Data) (st : Step) : Option Step :=
  return add (← client s r op fs) st

def change (s : Index) (r : String) (t : Nat) (fs : List Data) : Option Step := do
  let .text c::_ := fs | none
  let keys ← if t = 10 then do
      let .array ps ← fs[7]? | none
      JobAccess.packs (some r) ps
    else match fs with
      | _::.nat 2::_ => some [Key.repoApproval r c]
      | _ => some []
  let roleTag := match t,fs with
    | 11,_::.nat 2::_ => 12
    | _,_ => t
  let mutates := match t,fs with
    | 11,_::.nat 0::_ => false
    | _,_ => true
  clientStep s r roleTag fs (WorkAccess.edited s r c keys mutates)

def repo (s : Index) (r : String) (t : Nat) (fs : List Data) : Option Step := do
  match t,fs with
  | 10,_ | 11,_ => change s r t fs
  | 12,[msg,.text idem,_] => WorkAccess.approve s r idem msg
  | 13,[origin,inputs] =>
    return add (← JobAccess.dispatch r origin)
      (← JobAccess.reservation s r origin (some inputs))
  | 14,[sid,origin,_,receipt,_,.array added] =>
    return add (JobAccess.settle r (← JobAccess.job r origin) (← hexId sid)
      ((← readDigest receipt).map CheckedFrame.key) (← JobAccess.packs (some r) added))
      (← JobAccess.reservation s r origin none)
  | 15,_ => clientStep s r t fs (← JobAccess.qualify s r fs)
  | 16,op::_ => clientStep s r t fs (← WorkAccess.queue s r op)
  | 17,_::win::_ => clientStep s r t fs (← WorkAccess.landing s r win)
  | 18,[.nat 0,.array args] => clientStep s r t args (← JobAccess.publish s r args)
  | 18,[.nat 1,.array [.text id,.nat status,.array ds]] => JobAccess.promote s r id status ds
  | 19,[.nat k,.array args] => clientStep s r t args (← WorkAccess.sequenceKeys r k args)
  | _,_ => none

def body (s : Index) (r : Option String) (t : Nat) (fs : List Data) : Option Step := do
  if t ≤ 8 then
    let [row] := fs | none
    ControlAccess.operator r t row
  else if t = 9 then
    let .nat n::_ := fs | none
    return plain [] [.checkpoint n]
  else if t = 21 then WorkAccess.extensions s r fs
  else repo s (← r) t fs

def consumes (t : Nat) (fs : List Data) : Bool :=
  if t = 16 then match fs with
    | .array [.nat 2,_]::_ => true
    | _ => false
  else decide (t ∈ [15,17,18])

def core (s : Index) (x : Data) : Option Step := do
  let t ← LogSchemas.inspect x
  let .array [scope,_,.array fs] := x | none
  if t = 0 then ControlAccess.genesis (.array fs)
  else if t = 1 then
    let [_,.text w,_] := fs | none
    return {ControlAccess.singleton with effect := fun x => {x with writer := some w}}
  else if t = 20 ∨ LogSchemas.overrideClock x = true then return ControlAccess.singleton
  else
    let r ← readString scope
    let rs := if t = 2 then [] else r.toList.map Key.repoRoster
    let used := if consumes t fs then r.toList.flatMap (fun name => .repoTaint name none :: JobAccess.active s name) else []
    return add (plain (.globalAdminSet::rs ++ used) []) (← body s r t fs)

def select (s : Index) (x : Data) : Option Step := do
  QueueKeys.project s x (← core s x)

/- Independent cross-check of the wildcard against the proposed inserts.
   The new digest need not exist at the beginning of the frame. -/
def scanRepo : Data → Option String
  | .array [.text r,.nat 16,.array (.array [.nat 2,
      .array [_,_,_,.array [.nat 1,_]]]::_)] => some r
  | _ => none

def inserted : Data → Option String
  | .array [.text r,.nat 14,.array [_,_,.nat 0,_,_,_]] => some r
  | _ => none

def stable (es : List Data) : Bool :=
  (es.filterMap scanRepo).all fun r => decide (r ∉ es.filterMap inserted)

theorem noSiblingPass : stable es = true ↔
    ∀ x ∈ es, ∀ y ∈ es, ∀ r, scanRepo x = some r → inserted y ≠ some r := by
  simp only [stable,List.all_eq_true,decide_eq_true_eq,List.mem_filterMap]
  constructor
  · intro a x h y k r i j
    exact a r ⟨_,h,i⟩ ⟨_,k,j⟩
  · rintro a r ⟨x,h,i⟩ ⟨y,k,j⟩
    exact a x h y k r i j

-- PS-WIRE-LOG-04 keys the replacement decision by Repository and
-- external_op_id. RepoJob alone is indexed by the attempt.
def externalOp : Data → Option (String × List UInt8)
  | .array [.text repo,.nat 13,.array [.array (_::.nat 3::_),
      .array [_,_,_,_,_,_,_,_,op,_]]] => return (repo,← hexId op)
  | _ => none

def effectFence (es : List Data) : Bool := decide (es.filterMap externalOp).Nodup

theorem distinctEffects (ok : effectFence (x :: y :: es) = true)
    (left : externalOp x = some key) (right : externalOp y = some key) : False := by
  simp [effectFence,left,right] at ok

def batch (s : Index) (es : List Data) : Option (List Step) := do
  let xs ← es.mapM (select s)
  guard (admit (xs.map Step.uses))
  guard (stable es)
  guard (effectFence es)
  guard (QueueKeys.disjoint s.admissions es)
  return xs

theorem insertFenced (ok : batch s es = some steps) (x : e ∈ es) (y : f ∈ es)
    (scan : scanRepo e = some r) (put : inserted f = some r) : False := by
  simp [batch,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,tested,_,_,_⟩ := ok
  exact noSiblingPass.mp tested _ x _ y _ scan put

def compare (steps : List Step) (claims : List Sample) : Bool :=
  decide (steps.length = claims.length) && (steps.zip claims).all
    (fun z => FootprintWire.same z.1.uses z.2)

def next (s : Index) (es : List Data) (claims : List Sample) : Option Index := do
  let xs ← batch s es
  guard (compare xs claims)
  return xs.foldl (fun t entry => entry.effect t) s

abbrev Tape := List (List Data × List Sample)

def replay (s : Index) (xs : Tape) := xs.foldlM (fun t x => next t x.1 x.2) s

theorem independentAtCut (ok : batch s es = some steps) :
    es.mapM (select s) = some steps ∧
    (0 < steps.length ∧ steps.length ≤ 64) ∧
    (steps.map Step.uses).Pairwise (fun a b => independent a b = true) := by
  simp [batch,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,names,passed,_,_,_,rfl⟩ := ok
  exact ⟨names,by simpa using admission.mp passed⟩

theorem oneExternalDispatch (ok : batch s es = some steps) :
    (es.filterMap externalOp).Nodup := by
  simp [batch,effectFence,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,distinct,_,_⟩ := ok
  exact distinct

theorem groupFence (ok : batch s es = some steps) :
    QueueKeys.disjoint s.admissions es = true := by
  simp [batch,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,groups,_⟩ := ok
  exact groups

theorem noConflict (ok : batch s [e,f] = some steps)
    (left : select s e = some a) (right : select s f = some b)
    (write : k ∈ a.uses.writes) (other : k ∈ b.uses.reads ∨ k ∈ b.uses.writes) : False := by
  simp [batch,left,right,guard,Option.bind_eq_some_iff] at ok
  exact pairConflict ok.1 write other

theorem complete (ok : next s es claims = some t) :
    ∃ steps, batch s es = some steps ∧ claims.length = steps.length ∧
    (∀ pair ∈ steps.zip claims, FootprintWire.same pair.1.uses pair.2 = true) ∧
    t = steps.foldl (fun t entry => entry.effect t) s := by
  simp only [next,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨steps,bs,_,v,exactValue⟩ := ok
  have matched : compare steps claims = true := by split at v <;> first | assumption | contradiction
  obtain ⟨eq,each⟩ := Bool.and_eq_true_iff.mp matched
  exact ⟨steps,bs,(of_decide_eq_true eq).symm,List.all_eq_true.mp each,(Option.some.inj exactValue).symm⟩

theorem appendCut (xs ys : Tape) :
    replay s (xs ++ ys) = (replay s xs).bind (fun t => replay t ys) := by
  simp [replay,List.foldlM_append]

#print axioms noSiblingPass
#print axioms distinctEffects
#print axioms insertFenced
#print axioms independentAtCut
#print axioms oneExternalDispatch
#print axioms groupFence
#print axioms noConflict
#print axioms complete
#print axioms appendCut

end Wvn.FrameSelectors
