import ReceiptIndex
import FrameSelectors

/- PS-MUT-QUE-01, PS-MUT-00. Relate the range predicate on the
   actual slot to the exact receipt index in the admission decision.
   No live slots or optional witnesses are supplied by the proof. -/
namespace Wvn.EvictionCut
open FrameSelectors ReceiptIndex
variable {repo : String}

theorem recognizes (ok : selected repo e = true) : inserted e = some repo := by
  unfold selected at ok
  split at ok
  · simp only [decide_eq_true_eq] at ok
    rw [← ok]
    rfl
  · contradiction

theorem reason (ok : QueueOracle.evict k ids raw = true)
    (bytes : RecordCbor.decode raw = some x) : scanRepo x = some k.repo := by
  obtain ⟨e,byteEq,_,matchKey⟩ := QueueOracle.committed ok
  cases Option.some.inj (bytes.symm.trans byteEq)
  unfold QueueOracle.reason at matchKey
  split at matchKey
  · rw [← (of_decide_eq_true matchKey).1]
    rfl
  · contradiction

theorem triggered (ok : evaluate r v d log a = some post)
    (bytes : RecordCbor.decode a.event = some x) : scanRepo x = some d.repo := by
  have paired : d.repo = a.live.key.repo := by
    simp [evaluate,guard,Option.bind_eq_some_iff] at ok
    exact ok.1.1
  obtain ⟨_,_,_,_,_,_,_,hit,_⟩ := LiveAttempt.periodProof (decisions ok).2.2.2
  rw [paired]
  exact reason hit bytes

theorem addsNothing (ok : batch s (f : Frame).entries = some steps) (member : x ∈ f.entries)
    (trigger : scanRepo x = some repo) :
    f.entries.filter (selected repo) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro e mem yes
  exact insertFenced ok member mem trigger (recognizes yes)

theorem unchanged (ok : evaluate r v d log a = some post)
    (bytes : RecordCbor.decode a.event = some x)
    (applied : batch s (f : Frame).entries = some steps) (member : x ∈ f.entries) :
    receipts (log ++ [f]) d.repo = receipts log d.repo := by
  simp only [receipts,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    addsNothing applied member (triggered ok bytes),List.map_nil,List.append_nil]

theorem noLivePass (ok : evaluate r v d log a = some post)
    (bytes : RecordCbor.decode a.event = some x)
    (applied : batch s (f : Frame).entries = some steps) (member : x ∈ f.entries)
    (atFrame : z ∈ log ++ [f]) (slot : y ∈ z.entries) (pass : selected d.repo y = true) :
    ∃ e ∈ a.passes, key e = point z y ∧ ConfiguredCheck.claims r v d e = none := by
  rcases List.mem_append.mp atFrame with pre|extra
  · exact allEligible ok pre slot pass
  · have eq := List.mem_singleton.mp extra
    subst z
    exact False.elim (insertFenced applied member slot (triggered ok bytes) (recognizes pass))

#print axioms recognizes
#print axioms reason
#print axioms triggered
#print axioms addsNothing
#print axioms unchanged
#print axioms noLivePass

end Wvn.EvictionCut
