import SlotAuthority

/- PS-WIRE-LOG-04..06. A qualifying, landing or release reference
   depends on recorded evidence and the Runner's live keys and grant.
   More detailed CheckSatisfied dependencies need explicit policy and
   taint selectors, outside these direct origin and catalog selectors. -/
namespace Wvn.JobAccess
open SlotAuthority FrameIndependence
open WireCbor (Data)
open FootprintWire (Compact)

def packs (scope : Option String) (rows : List Data) : Option (List Key) :=
  rows.mapM fun row => do
    let r ← scope
    let .array (.text k::_) := row | none
    return .repoPack r k

def runner (r p : String) (d : Compact) : List Key :=
  [.runner p,.keyOwner 2 p,.runnerRepo r p,.globalKey d]

def job (r : String) : Data → Option Access
  | .array [.text repo,.nat kind,.text k,.nat attempt,.text who,kid,_,_] => do
    guard (r = repo)
    return ⟨runner r who (← hexId kid),[.repoJob r kind k attempt]⟩
  | _ => none

def dispatch (r : String) (origin : Data) : Option Step :=
  return {uses := ← job r origin}

-- Settlement takes its external_op_id from an authenticated earlier
-- dispatch. A sibling offer cannot supply the lookup on its own cut.
def offer (r k : String) (n : Nat) (op : Compact) : Step :=
  ⟨⟨[],[.repoExternalOp r op]⟩,fun s => {s with
    external := ((r,k,n),op) :: s.external}⟩

def close (s : Index) (r k : String) (n : Nat) : Option Step := do
  let op ← s.external.lookup (r,k,n)
  return plain [] [.repoExternalOp r op]

def reservation (s : Index) (r : String) (origin : Data) (inputs : Option Data) : Option Step := do
  let .array (_::.nat kind::.text k::.nat n::_) := origin | none
  if kind ≠ 3 then return plain [] []
  match inputs with
  | none => close s r k n
  | some (.array [_,_,_,_,_,_,_,_,d,_]) => return offer r k n (← hexId d)
  | _ => none

theorem offerRecorded :
    (offer r k n op |>.effect s).external.lookup (r,k,n) = some op := by
  simp [offer]

theorem closeCut : close s r k n = some a ↔
    ∃ op, s.external.lookup (r,k,n) = some op ∧ a = plain [] [.repoExternalOp r op] := by
  cases h : s.external.lookup (r,k,n) <;> simp [close,h,eq_comm]

theorem settleConflict (ok : close s r k n = some a)
    (prior : s.external.lookup (r,k,n) = some op) (left right : Step) :
    independent (add left (offer r other m op)).uses (add right a).uses = false := by
  obtain ⟨id,h,rfl⟩ := closeCut.mp ok
  rw [prior] at h
  cases h
  apply Bool.eq_false_iff.mpr
  intro ok
  simp only [independent,Bool.and_eq_true] at ok
  exact exclude ok.1
    (k:=.repoExternalOp r op) (by simp [add,offer]) (.inr (by simp [add,plain]))

def settle (r : String) (j : Access) (sid : Compact) (rid : Option Compact) (added : List Key) : Step :=
  let keys := .repoSettlement r sid :: rid.toList.map (Key.repoReceipt r)
  let pairs := (sid::rid.toList).map (fun d => ((r,d),j.reads))
  ⟨⟨j.reads,j.writes ++ keys ++ added⟩, fun s => {s with
    origins := pairs ++ s.origins
    receipts := (rid.toList.map (fun d => ((r,d),j.reads))) ++ s.receipts}⟩


-- An eviction for a deterministic failure scans the whole Repository
-- receipt index. Preserve the observed Runner grants even for a receipt
-- that was not cited by any failure or qualification.
def scan (s : Index) (r : String) : List Key :=
  s.receipts.flatMap fun ((scope,d),ks) =>
    if scope = r then .repoReceipt r d :: ks else []

theorem observedPass :
    ((r,rid),j.reads) ∈ ((settle r j sid (some rid) extra).effect s).receipts := by
  simp [settle]

theorem scanAtCut (prior : ((r,d),ks) ∈ s.receipts) :
    Key.repoReceipt r d ∈ scan s r ∧ ∀ x ∈ ks, x ∈ scan s r := by
  exact ⟨List.mem_flatMap.mpr ⟨_,prior,by simp⟩,
    fun x m => List.mem_flatMap.mpr ⟨_,prior,by simp [m]⟩⟩

theorem protectedScan (prior : ((r,d),runner r who kid) ∈ s.receipts)
    (read : ∀ k ∈ scan s r, k ∈ x.reads)
    (write : Key.runnerRepo r who ∈ y.writes) : admit [y,x] = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  exact pairConflict valid write (Or.inl (read _ ((scanAtCut prior).2 _ (by simp [runner]))))

def evidence (s : Index) (r : String) (d : Compact) (failure := false) : List Key :=
  .repoTaint r none ::
    (if failure then .repoSettlement r d else .repoReceipt r d) ::
    ((s.origins.lookup (r,d)).getD [])

def lookup (s : Index) (r : String) (ds : List Data) (failed := false) :
    Option (List Key) := do
  let values ← ds.mapM hexId
  return values.flatMap fun d => evidence s r d failed

def active (s : Index) (r : String) :=
  s.qualifications.flatMap fun ((repo,k),ks) => if r = repo then k :: ks else []

def remember (r : String) (k : Key) (used : List Key) (s : Index) :=
  {s with qualifications := ((r,k),used) :: s.qualifications.filter fun x => x.1 != (r,k)}

theorem latest :
    (remember r k ks s).qualifications.lookup (r,k) = some ks := by
  simp [remember]

theorem onUse (prior : ((r,k),ks) ∈ s.qualifications) (seen : key ∈ ks) :
    key ∈ active s r := by
  exact List.mem_flatMap.mpr ⟨_,prior,by simp [seen]⟩

theorem qualificationConflict (prior : ((r,k),ks) ∈ s.qualifications) (seen : key ∈ ks) :
    admit [⟨[],[key]⟩,⟨active s r ++ extra,w⟩] = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  exact pairConflict (k := key) allowed List.mem_cons_self
    (Or.inl (List.mem_append_left _ (onUse prior seen)))

def qualify (s : Index) (r : String) : List Data → Option Step
  | .text id::spec::.text platform::.nat assurance::_::_::a::b::n::_::_::.array refs::_ => do
    let pre ← lookup s r [a,b]
    let neg ← lookup s r [n] true
    let pinned ← packs (some r) refs
    let qual := Key.repoScopeQual r id (← hexId spec) platform assurance
    return ⟨⟨pre ++ neg ++ pinned,[qual]⟩,remember r qual (pre ++ neg)⟩
  | _ => none

def publish (s : Index) (r : String) : List Data → Option Step
  | .array [_,_,.text id,.text track,_,_,_,rid,_,_,_,_,_]::.array pins::_ => do
    let pre ← lookup s r [rid]
    let pinned ← packs (some r) pins
    return ⟨⟨pre ++ pinned,[.repoRelease r id]⟩,
      fun t => {t with tracks := ((r,id),track)::t.tracks}⟩
  | _ => none

def promote (s : Index) (r id : String) (status : Nat) (ids : List Data) : Option Step := do
  let reads ← lookup s r ids (status == 2)
  let track := (s.tracks.lookup (r,id)).toList
  return plain reads (.repoRelease r id :: if status = 1 then track.map (Key.repoTrackVerified r) else [])

theorem origin (prior : s.origins.lookup (r,d) = some ks) (needed : k ∈ ks) :
    k ∈ evidence s r d f := by
  simp [evidence,prior,needed]

theorem recordedSettlement :
    ((settle r j sid rid extra).effect s).origins.lookup (r,sid) = some j.reads := by
  simp [settle]

theorem recordedReceipt :
    ((settle r j sid (some rid) extra).effect s).origins.lookup (r,rid) = some j.reads := by
  simp [settle,List.lookup]
  split <;> rfl

theorem dependency (h : job r raw = some j) :
    ∃ p d, j.reads = runner r p d := by
  unfold job at h
  split at h
  · simp [guard,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,rfl⟩ := h
    exact ⟨_,_,rfl⟩
  · contradiction

theorem noCoRevoke (originAtCut : s.origins.lookup (r,d) = some (runner r p kid))
    (seen : ∀ k ∈ evidence s r d f, k ∈ x.reads)
    (changed : Key.runnerRepo r p ∈ y.writes) : admit [y,x] = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  exact pairConflict valid changed (Or.inl (seen _ (origin originAtCut (by simp [runner]))))

theorem sameAttempt (issued : job r raw = some j) :
    admit [j,(settle r j sid rid ps).uses] = false := by
  unfold job at issued
  split at issued
  · simp [guard,Option.bind_eq_some_iff] at issued
    obtain ⟨_,_,_,rfl⟩ := issued
    apply Bool.eq_false_iff.mpr
    intro ok
    exact pairConflict ok (.head _) (Or.inr (.head _))
  · contradiction

#print axioms offerRecorded
#print axioms closeCut
#print axioms settleConflict
#print axioms observedPass
#print axioms scanAtCut
#print axioms protectedScan
#print axioms latest
#print axioms onUse
#print axioms qualificationConflict
#print axioms origin
#print axioms recordedSettlement
#print axioms recordedReceipt
#print axioms dependency
#print axioms noCoRevoke
#print axioms sameAttempt

end Wvn.JobAccess
