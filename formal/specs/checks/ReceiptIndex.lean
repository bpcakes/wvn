import LiveAttempt
import CheckedFrame

/- PS-MUT-QUE-01, PS-PROJ-05..06. Scan the supplied authenticated
   prefix without guessing the job kind, the historical queue target or
   the current signer. The prior catalog and verifying key in each
   opening are witnesses, so a failed opening cannot remove an index
   element. A duplicate occurrence is checked at its own clock. -/
namespace Wvn.ReceiptIndex
open WireCbor (Data)
open CheckedFrame (Verified Fields)
open EvidenceClosure (Reader opened)
open SignatureBinding (Verify)
open ReceiptCut (Entry)
open ConfiguredCheck (Decision claims)
open LiveAttempt (Proposal veto)
open QueueBinding (Attempt)

structure Frame where
  header : Fields
  entries : List Data

def project (u : Verified) : Frame := ⟨u.fields,u.data.entries⟩

def frame (raw : ByteArray) : Option Frame := do
  let p ← LogSchemas.parts raw
  return ⟨← CheckedFrame.extract p.head,p.entries⟩

def selected (repo : String) : Data → Bool
  | .array [.text name,.nat 14,.array [_,_,.nat 0,_,_,_]] => decide (name = repo)
  | _ => false

abbrev Point := Option ByteArray × Nat × Nat

def point (f : Frame) (x : Data) : Point :=
  (JournalCbor.encodeAt 32 x,f.header.epoch,f.header.clock)

def key (e : Entry) : Point := (some e.raw,e.epoch,e.recorded)

def receipts (log : List Frame) (repo : String) : List Point :=
  log.flatMap fun f => (f.entries.filter (selected repo)).map (point f)

def bound (log : List Frame) (repo : String) (es : List Entry) :=
  decide (receipts log repo = es.map key)

def historical (log : List Frame) (x : Attempt) :=
  log[x.report.ordinal]?.any fun f =>
    f.entries.any fun row => decide (point f row = key x.report.entry)

def inspect (r : Reader) (v : Verify) (d : Decision) (log : List Frame)
    (es : List Entry) : Option Bool := do
  guard (bound log d.repo es)
  guard (es.all fun e => decide (e.recorded ≤ d.snapshot.now) && (ReceiptCut.checked r v e).isSome)
  return veto r v d es

def evaluate (r : Reader) (v : Verify) (d : Decision) (log : List Frame) (p : Proposal) := do
  guard (d.repo = p.live.key.repo ∧ p.cut = log.length ∧ p.attempts.all (historical log) = true)
  guard (inspect r v d log p.passes = some false)
  LiveAttempt.evict r v d p

variable {v : Verify}

theorem projection {hash : EntryMerkle.Hash} (good : CheckedFrame.read hash s = some u) :
    frame s.raw = some (project u) := by
  obtain ⟨parts,head,_⟩ := CheckedFrame.checked good
  simp [frame,parts,head,project]

theorem complete (ok : bound log repo es = true) (atFrame : f ∈ log) (slot : x ∈ f.entries)
    (issued : selected repo x = true) : ∃ e ∈ es, key e = point f x := by
  have yes : point f x ∈ receipts log repo :=
    List.mem_flatMap.mpr ⟨f,atFrame,List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨slot,issued⟩,rfl⟩⟩
  rw [of_decide_eq_true ok] at yes
  exact List.mem_map.mp yes

theorem sound (ok : bound log repo es = true) (m : e ∈ es) :
    ∃ f ∈ log, ∃ x ∈ f.entries, selected repo x = true ∧ key e = point f x := by
  have yes : key e ∈ receipts log repo := by
    rw [of_decide_eq_true ok]
    exact List.mem_map_of_mem m
  obtain ⟨f,atFrame,step⟩ := List.mem_flatMap.mp yes
  obtain ⟨row,mem,hit⟩ := List.mem_map.mp step
  exact ⟨f,atFrame,row,(List.mem_filter.mp mem).1,(List.mem_filter.mp mem).2,hit.symm⟩

theorem inspected (ok : inspect r v d log es = some result) :
    bound log d.repo es = true ∧
    (∀ e ∈ es, e.recorded ≤ d.snapshot.now ∧ (ReceiptCut.checked r v e).isSome = true) ∧
    veto r v d es = result := by
  simpa [inspect,guard,Option.bind_eq_some_iff,List.all_eq_true,← Option.ne_none_iff_isSome] using ok

theorem readable (ok : inspect r v d log es = some result)
    (atFrame : f ∈ log) (slot : x ∈ f.entries) (issued : selected d.repo x = true) :
    ∃ e ∈ es, key e = point f x ∧ ∃ s c b,
      ReceiptCut.checked r v e = some (s,c) ∧ opened r s.receipt 9 = some b := by
  obtain ⟨yes,all,_⟩ := inspected ok
  obtain ⟨e,m,k⟩ := complete yes atFrame slot issued
  obtain ⟨⟨s,c⟩,checked⟩ := Option.isSome_iff_exists.mp (all e m).2
  obtain ⟨_,_,_,_,_,_,_,b,_,_,_,active⟩ := ReceiptCut.verified checked
  exact ⟨e,m,k,s,c,b,checked,(ReceiptCut.threeRoles active).2.1⟩

theorem blocked (ok : inspect r v d log es = some result)
    (m : e ∈ es) (live : claims r v d e = some value) : result = true := by
  rw [← (inspected ok).2.2]
  exact List.any_eq_true.mpr ⟨e,m,by simp [live]⟩

theorem decisions (ok : evaluate r v d log p = some post) :
    p.cut = log.length ∧ p.attempts.all (historical log) = true ∧
    inspect r v d log p.passes = some false ∧ LiveAttempt.evict r v d p = some post := by
  simp [evaluate,guard,Option.bind_eq_some_iff] at ok
  exact ⟨ok.1.2.1,List.all_eq_true.mpr ok.1.2.2,ok.2⟩

theorem allEligible (ok : evaluate r v d log p = some post)
    (atFrame : f ∈ log) (slot : x ∈ f.entries) (issued : selected d.repo x = true) :
    ∃ e ∈ p.passes, key e = point f x ∧ claims r v d e = none := by
  have h := (decisions ok).2.2.1
  obtain ⟨e,m,k⟩ := complete (inspected h).1 atFrame slot issued
  refine ⟨e,m,k,?_⟩
  cases h' : claims r v d e with
  | none => rfl
  | some value => exact False.elim (Bool.false_ne_true (blocked h m h'))

theorem prior (ok : evaluate r v d log p = some post) (m : a ∈ p.attempts) :
    ∃ f, log[a.report.ordinal]? = some f ∧
      ∃ slot ∈ f.entries, point f slot = key a.report.entry := by
  simpa [historical,Option.any_eq_true,List.any_eq_true] using
    List.all_eq_true.mp (decisions ok).2.1 a m

#print axioms projection
#print axioms complete
#print axioms sound
#print axioms inspected
#print axioms readable
#print axioms blocked
#print axioms decisions
#print axioms allEligible
#print axioms prior

end Wvn.ReceiptIndex
