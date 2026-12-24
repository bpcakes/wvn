import SequenceReplies
/- PS-MUT-00. A retry resolves at the stored (Repository, actor, key)
   tuple before a new proposal exists. A matching request hash returns
   the original result, including the originally allocated number. -/
namespace Wvn.RetryLookup
open SequenceWire SequenceFold SequenceOrder SequenceBridge SequenceReplies

inductive Outcome where
  | unseen
  | conflict
  | committed (original : Event)
  deriving DecidableEq

def query (s : View) (key : Idem) (digest : Digest) :=
  match s.idem key with
  | none => Outcome.unseen
  | some e => if (request e).hash = digest then .committed e else .conflict

theorem retry (ok : history empty frames = some s)
    (confirmed : Seen frames i key (some orig)) (cut : i ≤ frames.length) :
    query s key (request orig).hash = .committed orig := by
  simp [query,durableLookup ok confirmed cut]

theorem different (ok : history empty frames = some s)
    (confirmed : Seen frames i key (some orig)) (cut : i ≤ frames.length)
    (mismatch : (request orig).hash ≠ digest) :
    query s key digest = .conflict := by
  simp [query,durableLookup ok confirmed cut,mismatch]

theorem replay {hash : EntryMerkle.Hash} (ok : run hash anchor log = some result)
    (m : e ∈ ledger result) (same : identity draft = identity e) :
    query result.view (identity draft) (request draft).hash =
      (if (request e).hash = (request draft).hash then .committed e else .conflict) ∧
    apply result.view draft = none := by
  have hist := (runs ok).2.2.2
  rw [flatten] at hist
  have saved := idemRetained hist m
  exact ⟨by simp [query,same,saved],noRetry ok m same⟩

theorem otherScope (neq : (request a).repo ≠ (request b).repo) (s : View) :
    (publish s a).idem (identity b) = s.idem (identity b) := by
  have other := Ne.symm (anotherRepo neq)
  cases a <;> simp only [publish,if_neg other]

theorem original {hash : EntryMerkle.Hash} (ok : run hash anchor log = some r)
    (answer : query r.view key dig = .committed e) :
    e ∈ ledger r ∧ identity e = key ∧ (request e).hash = dig := by
  have hist := (runs ok).2.2.2
  rw [flatten] at hist
  unfold query at answer
  split at answer
  · contradiction
  · rename_i stored
    split at answer
    · cases answer
      obtain ⟨row,which⟩ := recordSource hist stored rfl
      exact ⟨row,which,by assumption⟩
    · contradiction

#print axioms retry
#print axioms different
#print axioms replay
#print axioms otherScope
#print axioms original

end Wvn.RetryLookup
