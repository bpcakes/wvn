import PublicationBinding
import HeadTransition

/- PS-WIRE-CHK-04, PS-WIRE-LOG-03 and PS-MUT-PUB-01. Use the Change's
   current heads and the Repository's set of known revisions. The ID order uses algorithm then bytes,
   the encoded ordering of valid algorithm-tagged digests. -/
namespace Wvn.PublicationState
open WireCbor (Data)
open SequenceWire (Digest)

structure Cut where
  heads : List Digest
  known : List Digest

structure Offer where
  revision : Digest
  expected : List Digest
  parents : List Digest
  reconcile : Bool
  next : List Digest
  status : Nat

def read : Data → Data → Option Offer
  | .array [_,.nat 10,.array [_,d,_,_,.array expected,.array post,.nat status,_,_,_,_,_,_]],
    .array [_,_,_,_,.array ps,_,_,_,_,.nat origin,_,_,_] =>
    return ⟨← Digest.read d,← expected.mapM Digest.read,← ps.mapM Digest.read,
      decide (origin = 4),← post.mapM Digest.read,status⟩
  | _,_ => none

def le (a b : Digest) : Bool :=
  decide (a.alg < b.alg ∨ a.alg = b.alg ∧ a.bytes.toList ≤ b.bytes.toList)

def compute (v : Cut) (q : Offer) :=
  (q.revision :: v.heads.filter (fun d => decide (d ∉ q.parents))).mergeSort le

def overlap (v : Cut) (q : Offer) :=
  v.heads.filter (fun d => decide (d ∈ q.parents))

def status (q : Offer) := if 1 < q.next.length then 2 else q.status

def admit (v : Cut) (q : Offer) :=
  decide (q.expected = v.heads ∧ v.heads.Nodup ∧ v.heads.length ≤ 16 ∧
    q.parents.length ≤ 64 ∧ q.revision ∉ v.known ∧
    (∀ p ∈ q.parents, p ∈ v.known) ∧ (∀ p ∈ v.heads, p ∈ v.known) ∧
    q.next = compute v q ∧ q.next.length ≤ 16 ∧ (q.status ≤ 2 ∧ (q.status = 2 → 1 < q.next.length)) ∧
    (q.reconcile = true → 2 ≤ v.heads.length ∧ (∀ p ∈ v.heads, p ∈ q.parents)) ∧
    (q.reconcile = false → (overlap v q).length ≤ 1))

def matchesSlot (v : Cut) (entry : ByteArray) (header : Data) :=
  (RecordCbor.decode entry).any fun e => (read e header).any (admit v)

theorem compareSet (ok : admit v q = true) :
    q.expected = v.heads ∧ q.revision ∉ v.known ∧
    (∀ p ∈ q.parents, p ∈ v.known) ∧ q.parents.length ≤ 64 := by
  simp only [admit,decide_eq_true_eq] at ok
  exact ⟨ok.1,ok.2.2.2.2.1,ok.2.2.2.2.2.1,ok.2.2.2.1⟩

theorem computed (ok : admit v q = true) :
    q.next = compute v q ∧ q.next.length ≤ 16 ∧ (q.status ≤ 2 ∧ (q.status = 2 → 1 < q.next.length)) ∧
    (q.reconcile = true → 2 ≤ v.heads.length ∧ (∀ p ∈ v.heads, p ∈ q.parents)) ∧
    (q.reconcile = false → (overlap v q).length ≤ 1) := by
  simp only [admit,decide_eq_true_eq] at ok
  exact ok.2.2.2.2.2.2.2

theorem heads (ok : admit v q = true) :
    p ∈ q.next ↔ p = q.revision ∨ p ∈ v.heads ∧ p ∉ q.parents := by
  simp [(computed ok).1,compute]

theorem consumed (ok : admit v q = true) :
    q.next = [q.revision] ↔ ∀ d ∈ v.heads, d ∈ q.parents := by
  constructor
  · intro eq d mem
    by_cases h : d ∈ q.parents
    · exact h
    · have kept := (heads ok).mpr (Or.inr ⟨mem,h⟩)
      simp [eq] at kept
      simp only [admit,decide_eq_true_eq] at ok
      exact False.elim (ok.2.2.2.2.1 (kept ▸ ok.2.2.2.2.2.2.1 _ mem))
  · intro prior
    have gone : v.heads.filter (fun d => decide (d ∉ q.parents)) = [] :=
      List.filter_eq_nil_iff.mpr (by intro d mem; simp [prior d mem])
    rw [(computed ok).1,compute,gone]
    simp

theorem reconcile (ok : admit v q = true) (fixes : q.reconcile = true) :
    (∀ d ∈ q.expected, d ∈ q.parents) ∧ q.next = [q.revision] ∧ q.status ≠ 2 := by
  obtain ⟨_,_,⟨_,flag⟩,guard',_⟩ := computed ok
  have ps := (guard' fixes).2
  have one := (consumed ok).mpr ps
  exact ⟨(compareSet ok).1.symm ▸ ps,one,by simp [one] at flag; exact flag⟩

theorem retained (ok : admit v q = true) (before : p ∈ v.heads)
    (miss : p ∉ q.parents) : p ∈ q.next := (heads ok).mpr (.inr ⟨before,miss⟩)

theorem ordinary (ok : admit v q = true) (simple : q.reconcile = false) :
    (overlap v q).length ≤ 1 := (computed ok).2.2.2.2 simple

theorem collapse (ok : admit v q = true) (many : 2 ≤ v.heads.length)
    (one : q.next = [q.revision]) : q.reconcile = true := by
  suffices q.reconcile ≠ false by simpa using this
  intro simple
  have parents := (consumed ok).mp one
  have eq : overlap v q = v.heads :=
    List.filter_eq_self.mpr fun d hit => decide_eq_true (parents d hit)
  have bound := ordinary ok simple
  rw [eq] at bound
  omega

theorem statusDerived (ok : admit v q = true) :
    q.status ≤ 2 ∧ (status q = 2 ↔ 1 < q.next.length) ∧
    (q.next.length = 1 → status q = q.status ∧ q.status < 2) := by
  obtain ⟨le,flag⟩ := (computed ok).2.2.1
  unfold status
  split <;> omega

structure Replay where
  repo : String
  actor : String
  idem : String
  hash : Digest
  reply : ByteArray

-- Resolve a stored request before evaluating the ephemeral custody test.
def choose (rows : List Replay) (repo actor idem : String) (hash : Digest)
    (fresh : Unit → Option ByteArray) : Option ByteArray :=
  match rows.find? (fun x => x.repo == repo && x.actor == actor && x.idem == idem) with
  | some e => if hash = e.hash then some e.reply else none
  | none => fresh ()

variable {hash : Digest}

theorem replayFirst (hit : rows.find? (fun x : Replay =>
    x.repo == repo && x.actor == actor && x.idem == idem) = some e) :
    choose rows repo actor idem hash fresh = if hash = e.hash then some e.reply else none := by
  simp only [choose,hit]

theorem independent (hit : rows.find? (fun x : Replay =>
    x.repo == repo && x.actor == actor && x.idem == idem) = some e) :
    choose rows repo actor idem hash a = choose rows repo actor idem hash b := by
  rw [replayFirst hit,replayFirst hit]

#print axioms compareSet
#print axioms computed
#print axioms heads
#print axioms consumed
#print axioms reconcile
#print axioms retained
#print axioms ordinary
#print axioms collapse
#print axioms statusDerived
#print axioms replayFirst
#print axioms independent

end Wvn.PublicationState
