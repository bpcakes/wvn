import LiveAttempt

/- The decision uses the whole eligible set. A filter on the historical
   queue target is retained as a negative control for veto completeness.
   PS-MUT-QUE-01 also binds every reported target to JobLeaseInputs. -/
namespace Wvn.QueueRoute
open WireCbor (Data)
open QueueEvidence (Key Target)
open ReceiptBytes (Claim)
open ReceiptCut (Entry)
open LiveAttempt (Proposal)
open SignatureBinding (Verify)
open EvidenceClosure (Reader)

def consistent (c : Claim) (i : Nat) (t : Target) :=
  decide (t.key.repo = c.repo ∧ t.attempt = i ∧ t.merged = c.root ∧
    t.key.checkId = c.checkId ∧ t.key.spec = c.spec ∧ t.key.scope = c.scope ∧
    t.key.base = c.base)

def belongs (k : Key) (c : Claim) (i : Nat) : Data → Option Bool
  | .null => some false
  | q => do
    let t ← QueueEvidence.parse q
    guard (consistent c i t)
    return decide (t.key = k)

def route (k : Key) (c : Claim) : Data → Option Bool
  | .array [_,.nat 14,.array [_,.array [_,.nat 0,_,.nat i,_,_,_,_],.nat 0,_,q,_]] =>
    belongs k c i q
  | _ => none

def select (r : Reader) (v : Verify) (k : Key) (e : Entry) : Option (Option Entry) := do
  let (_,c) ← ReceiptCut.checked r v e
  let keep ← route k c (← RecordCbor.decode e.raw)
  return if keep then some e else none

def routed (r : Reader) (v : Verify) (k : Key) (es : List Entry) :=
  (es.mapM (select r v k)).map (List.filterMap id)

def evict (r : Reader) (v : Verify) (d : ConfiguredCheck.Decision) (a : Proposal) := do
  let ps ← routed r v a.live.key a.passes
  LiveAttempt.evict r v d {a with passes := ps}

variable {v : Verify}

theorem selected (h : belongs k c i q = some true) :
    ∃ t, QueueEvidence.parse q = some t ∧ consistent c i t = true ∧ t.key = k := by
  unfold belongs at h
  split at h
  · contradiction
  · simpa [guard,Option.bind_eq_some_iff] using h

theorem absent :
    route k c (.array [r,.nat 14,.array [s,.array [repo,.nat 0,x,.nat i,a,b,g,y],
        .nat 0,rid,.null,ps]]) = some false := rfl

theorem omitted (checked : ReceiptCut.checked r v e = some (s,c))
    (bytes : RecordCbor.decode e.raw = some slot)
    (miss : route k c slot = some false) :
    routed r v k [e] = some [] := by
  simp [routed,select,checked,bytes,miss]

theorem sameAdmission (checked : ReceiptCut.checked r v e = some (s,c))
    (bytes : RecordCbor.decode e.raw = some slot)
    (yes : route k c slot = some true) :
    routed r v k [e] = some [e] := by
  simp [routed,select,checked,bytes,yes]

theorem divergence (ps : a.passes = [e]) (h : ConfiguredCheck.claims r v d e = some (s,c))
    (other : routed r v a.live.key [e] = some [])
    (allowed : LiveAttempt.evict r v d {a with passes := []} = some t) :
    LiveAttempt.evict r v d a = none ∧ evict r v d a = some t := by
  exact ⟨LiveAttempt.livePass (by simp [ps]) h,by simpa [evict,ps,other] using allowed⟩

-- The target in RecordSettlement is fixed by the signed inputs even
-- when two admissions have the same head, scope and attempt number.
theorem authenticatedTarget {h : EntryMerkle.Hash}
    (ok : ColdJob.authorized h o q k m = some req) :
    q = req.target := (ColdJob.verified ok).2.1

theorem singleAdmission {h : EntryMerkle.Hash}
    (one : ColdJob.authorized h o (.array [r,b,c,.nat x,e,t,n,s,a,z,i]) k m = some req)
    (two : ColdJob.authorized h o (.array [r',b',c',.nat y,e',t',n',s',a',z',i']) k m = some req) :
    x = y := by
  have eq := (authenticatedTarget one).trans (authenticatedTarget two).symm
  simp at eq
  exact eq.2.2.2.1

-- The exclusion of a bad historical slot must be justified by the
-- checked cut. It cannot be inferred merely from a different target.
theorem unreadable (mem : e ∈ a.passes) (lost : ReceiptCut.checked r v e = none) :
    LiveAttempt.evict r v d a = none := by
  have neg : LiveAttempt.ready r v d a = false := by
    have deny : ¬ a.passes.all (fun e => decide (e.recorded ≤ d.snapshot.now) &&
        (ReceiptCut.checked r v e).isSome) = true := by
      intro yes
      have := List.all_eq_true.mp yes e mem
      simp [lost] at this
    simp [LiveAttempt.ready, Bool.eq_false_iff.mpr deny]
  simp [LiveAttempt.evict,neg,guard]

#print axioms selected
#print axioms absent
#print axioms omitted
#print axioms sameAdmission
#print axioms divergence
#print axioms authenticatedTarget
#print axioms singleAdmission
#print axioms unreadable

end Wvn.QueueRoute
