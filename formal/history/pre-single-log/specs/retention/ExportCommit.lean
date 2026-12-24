import PrivateRead
import ExportNames
/- sharded MUT-S07-01. The decision observes the final group view, even
   when a sibling SAVEPOINT changed authority after the UPDATE. -/
namespace Wvn.ExportCommit
open ReaderPins PrivateRead Copy Store Graph JournalFrame

structure View where
  pins : Table
  ceiling : Nat
  expiry : Nat
  renewedRows : Nat
  groupCommitted : Bool
  sponsor : Bool
  token : Bool
  cancelled : Bool
  ioOK : Bool
  permitted : Bool
  issuer : Bool
  bytes : Nat

-- Permission is supplied by the operation. For a restricted read it
-- comes from the current path projection below, never the pre-read view.
abbrev Fresh (v : View) := v.pins.now ≤ v.ceiling ∧ v.ceiling < maxSQL ∧ v.expiry < maxSQL
abbrev Current (v : View) := v.sponsor = true ∧ v.token = true ∧ v.permitted = true ∧
  v.cancelled = false ∧ v.ioOK = true ∧ v.issuer = true ∧ v.bytes ≤ 16777216
abbrev Committed (v : View) := v.renewedRows = 1 ∧ v.groupCommitted = true

def release (i : Nat) (v : View) : Option Table :=
  if Fresh v ∧ Current v ∧ Committed v then renew v.pins i v.expiry else none

theorem exact : release i v = some u ↔ Fresh v ∧ Current v ∧ Committed v ∧
    renew v.pins i v.expiry = some u := by
  unfold release
  split <;> simp_all [and_assoc] <;> grind

theorem rejects (bad : ¬Fresh v ∨ ¬Current v ∨ ¬Committed v ∨ renew v.pins i v.expiry = none) :
    release i v = none := by
  cases h : release i v with
  | none => rfl
  | some t =>
    have all := exact.mp h
    grind

theorem interval {v : View} (start : live s i epoch) (prior : Trace s v.pins)
    (ok : release i v = some u) : Interval i epoch s v.pins u v.expiry v.ceiling := by
  obtain ⟨⟨low,high,bound⟩,_,_,yes⟩ := exact.mp ok
  exact ⟨start,prior,⟨low,high⟩,bound,yes⟩

def restricted (v : View) (a : FetchDecision.Use) (t : Fetch.BlobReadTicket) (minted : Bool) :=
  {v with
    sponsor := a.activeSponsor
    token := a.activeToken
    permitted := decide (a.now = v.pins.now) && FetchDecision.allow a t minted}

theorem currentPath (ok : release i (restricted v a t minted) = some u) :
    a.now = v.pins.now ∧ a.activeSponsor = true ∧ a.activeToken = true ∧
    Fetch.effective (FetchDecision.client a) a.path ∧ a.found = some a.blob ∧
    a.root = t.publishedRootRev ∧ a.now < t.expiresAt := by
  have auth := (exact.mp ok).2.1
  simp only [Current,restricted,Bool.and_eq_true,decide_eq_true_eq,FetchDecision.exact] at auth
  grind

theorem cap (ok : release i v = some u) : v.issuer = true ∧ v.bytes ≤ 16777216 :=
  (exact.mp ok).2.1.2.2.2.2.2

structure Flush where
  db : Bool
  allFiles : Bool
  finalRenewal : Bool
  renamed : Bool
  stageDirectory : Bool
  stagingParent : Bool
  completeParent : Bool

def done (f : Flush) := f.db && f.allFiles && f.finalRenewal && f.stageDirectory && f.renamed &&
  f.stagingParent && f.completeParent

-- The snapshot, enumerated active keys and reachability proof come from
-- one Store history. Storage provider reads are indexed by immutable key.
variable {M P B : Type} {s : World M P} {child : M → M → Prop} {inside : P → M → Prop}
variable {source : P → B}

inductive Staged (i epoch : Nat) (s : World M P) (source : P → B) :
    Table → Progress P B → Prop where
  | takeCut {t : Table} (fresh : t.rows i = .unused) (alive : t.now < e) (bounded : e < maxSQL) :
      Staged i epoch s source (put t i (.issued ⟨epoch,e⟩)) (initial t.now e)
  | copy {v : View} (prev : Staged i epoch s source a p) (interleaved : Trace a v.pins)
      (certified : release i v = some u) (key : P) (listed : s.idx.active key) :
      Staged i epoch s source u (add p key (source key) v.pins.now v.expiry)

theorem privateCopy (h : Staged i epoch s source t p) :
    Run i epoch (snapshot s) (fun k b => b = source k) t p := by
  induction h with
  | takeCut _ alive bound => exact .beginRead (by simp [put]) alive bound
  | copy _ steps ok key listed ih =>
    obtain ⟨_,_,row,active,_⟩ := linked ih
    exact .copy ih (interval ⟨_,row,active⟩ steps ok) key listed (source key) rfl

-- The final renewal runs even for the empty active set.
structure Published (i epoch : Nat) (s : World M P) (source : P → B) (t : Table)
    (p : Progress P B) (v : View) (u : Table) (f : Flush) : Prop where
  staged : Staged i epoch s source t p
  listed : Final (snapshot s) p
  interleaved : Trace t v.pins
  committed : release i v = some u
  sealed : done f = true

theorem complete (history : Store.History child inside s)
    (h : Published i epoch s source t p v u f) :
    (∀ k, s.idx.active k ↔ p.copied k = some (source k)) ∧
    (∀ m, From child s.idx.roots m → ∃ k, inside k m ∧ p.copied k = some (source k)) ∧
    (∀ mid, Trace t mid → Trace mid v.pins → live mid i epoch) ∧ Current v ∧ Committed v ∧
    f.db = true ∧ f.allFiles = true ∧ f.finalRenewal = true ∧
    f.stageDirectory = true ∧ f.renamed = true ∧ f.stagingParent = true ∧ f.completeParent = true := by
  have pr := privateCopy h.staged
  have cut : Complete child inside (snapshot s) := (allHistories history).index.live
  obtain ⟨eq,reach⟩ := exactExport pr h.listed source (fun _ _ proof => proof) cut
  obtain ⟨_,_,row,active,_⟩ := linked pr
  have paid := interval ⟨_,row,active⟩ h.interleaved h.committed
  obtain ⟨_,current,group,_⟩ := exact.mp h.committed
  refine ⟨eq,reach,fun _ l r => (PrivateRead.continuous paid l r).1,current,group,?_⟩
  simpa [done,and_assoc] using h.sealed

inductive Terminal where
  | error | reset
  deriving DecidableEq

def terminate (socketOK : Bool) := if socketOK then Terminal.error else .reset

def abandon (pins : Table) (i : Nat) := put pins i .spent

theorem terminalOnly (socketOK : Bool) (p : Table) :
    (terminate socketOK = .error ↔ socketOK = true) ∧
    (terminate socketOK = .reset ↔ socketOK = false) ∧
    renew (abandon p i) i next = none := by
  cases socketOK <;> simp [terminate,renew,abandon,put]

-- A failed removal leaves the private directory in quarantine. Repeating
-- the sweep after any number of restarts cannot expose it as a valid copy.
def residue (dirs : List String) (removed : String → Bool) :=
  dirs.filter (fun b => !removed b)

def serve (dirs : List String) (removed : String → Bool) := (residue dirs removed).isEmpty

def reopened (dirs : List String) (removed : String → Bool) (flushed : Bool) :=
  serve dirs removed && flushed

theorem quarantine : serve dirs removed = true ↔ ∀ b ∈ dirs, removed b = true := by
  simp [serve,residue,List.filter_eq_nil_iff]

theorem durableSweep : reopened dirs removed flushed = true ↔
    (∀ b ∈ dirs, removed b = true) ∧ flushed = true := by simp [reopened,quarantine]

theorem stranded (existing : b ∈ dirs) (failure : removed b = false) :
    b ∈ residue dirs removed ∧ serve dirs removed = false := by
  exact ⟨by simp [residue,existing,failure],Bool.eq_false_iff.mpr fun ok =>
    Bool.false_ne_true (failure.symm.trans (quarantine.mp ok b existing))⟩

#print axioms exact
#print axioms rejects
#print axioms interval
#print axioms currentPath
#print axioms cap
#print axioms privateCopy
#print axioms complete
#print axioms terminalOnly
#print axioms quarantine
#print axioms durableSweep
#print axioms stranded
end Wvn.ExportCommit
