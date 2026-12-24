import Sponsor

/- PS-WIRE-TOK-01 and PS-WIRE-LOG-03. Authorship belongs to the Change.
   Resolving a Revision first checks the real header, pre-frame heads,
   session, packs and edit projection. Internal work has no client grant
   and never replaces an actor, Sponsor or thread in the review history. -/
namespace Wvn.WriterRevision
open SubmitJoin
open CallerGrant (canAdvance)
open SignatureBinding (Verify)

structure Credit where
  actors : List String
  sponsors : List String
  threads : List String
  deriving DecidableEq

def remember (x : String) (xs : List String) : List String :=
  if x ∈ xs then xs else x :: xs

theorem remembered : n ∈ remember x xs ↔ n = x ∨ n ∈ xs := by
  unfold remember
  split
  · rename_i h
    exact ⟨Or.inr,fun a => a.elim (fun eq => eq ▸ h) id⟩
  · simp

def extend (a : Credit) (h : SubmitGrant.Header) : Credit :=
  ⟨remember h.actor a.actors,remember h.sponsor a.sponsors,remember h.thread a.threads⟩

def automatic (c : Context) (e : Edit) : Bool :=
  let w := c.authority.writer
  canAdvance (caller c e).active &&
    decide (e.header.actor = w ∧ e.header.sponsor = w ∧ e.header.kind = 1 ∧
      e.header.thread = w ∧ e.header.anonymousFields = true) &&
    BonsaiProjection.valid ⟨[[]],[]⟩ e.before e.after e.header.edits

def record (c : Context) (e : Edit) (a : Credit) : CallerGrant.Proof → Option Credit
  | .autonomous => if automatic c e then some a else none
  | p => do
    let _ ← access c e p
    return extend a e.header

def apply (i : SubmitCatalog.Inputs) (c : Context) (v : Verify)
    (req raw : ByteArray) (a : Credit) : Option Credit := do
  let e ← resolve i c req raw
  let (q,p) ← CallerGrant.check (caller c e) v raw
  guard (q.actor = e.header.actor ∧ q.sponsor = e.header.sponsor ∧ q.repo = e.header.repo)
  record c e a p

variable {v : Verify}

theorem checked (ok : apply i c v req raw a = some b) :
    ∃ e q p, resolve i c req raw = some e ∧
      CallerGrant.check (caller c e) v raw = some (q,p) ∧
      q.actor = e.header.actor ∧ q.sponsor = e.header.sponsor ∧ q.repo = e.header.repo ∧
      record c e a p = some b := by
  simp [apply,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨e,found,q,p,read,⟨actor,sponsor,repo⟩,yes⟩ := ok
  exact ⟨e,q,p,found,read,actor,sponsor,repo,yes⟩

theorem internal (ok : record c e a .autonomous = some b) :
    b = a ∧ (e.header.origin = 3 ∨ e.header.origin = 5) ∧
    c.session.heads.length = 1 ∧
    (∃ n, c.authority.active.prior = some n ∧ n < 7 ∧ n ≠ 5) ∧
    e.header.actor = c.authority.writer ∧ e.header.sponsor = c.authority.writer ∧
    e.header.kind = 1 ∧ e.header.thread = c.authority.writer ∧
    e.header.anonymousFields = true ∧
    (∀ x, x ∈ e.after ↔ x ∈ BonsaiProjection.splice e.before e.header.edits) := by
  simp only [record,automatic,caller,canAdvance,Bool.and_eq_true,beq_iff_eq,
    Option.any_eq_true,decide_eq_true_eq] at ok
  split at ok
  · rename_i h
    obtain ⟨⟨⟨⟨o,n⟩,status⟩,actor,sponsor,kind,thread,empty⟩,projection⟩ := h
    exact ⟨(Option.some.inj ok).symm,o,n,status,actor,sponsor,kind,thread,empty,BonsaiProjection.exactPost projection⟩
  · contradiction

theorem adds (ok : record c e a p = some b) (client : p ≠ .autonomous) :
    b = extend a e.header ∧ e.header.actor ∈ b.actors ∧
      e.header.sponsor ∈ b.sponsors ∧ e.header.thread ∈ b.threads := by
  have eq : b = extend a e.header := by
    cases p <;> first | contradiction | simp [record,Option.bind_eq_some_iff] at ok; exact ok.2.symm
  simp [eq,extend,remembered]

theorem preserved (ok : apply i c v req raw a = some b) :
    a.actors ⊆ b.actors ∧ a.sponsors ⊆ b.sponsors ∧ a.threads ⊆ b.threads := by
  obtain ⟨e,_,p,_,_,_,_,_,rec⟩ := checked ok
  by_cases writer : p = .autonomous
  · subst p
    simp [(internal rec).1]
  · rw [(adds rec writer).1]
    simp [extend,List.subset_def,remembered] <;> grind

#print axioms remembered
#print axioms checked
#print axioms internal
#print axioms adds
#print axioms preserved

end Wvn.WriterRevision
