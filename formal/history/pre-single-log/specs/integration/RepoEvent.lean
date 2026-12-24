import PrefixExample
/- Decode one tagged singleton on a chosen Repository shard. -/
namespace Wvn.RepoEvent
open WireCbor

structure Event where
  ordinal : Nat
  time : Nat
  payload : Data

def singleton (repo : String) (tag : Nat) (wire : ByteArray) : Option Event := do
  let .array [_,.array [.nat 1,.text r],.nat n,_,_,.nat t,.array [.array [.nat k,p]]]
    ← PrefixExample.narrow wire | none
  guard (r = repo ∧ k = tag)
  return ⟨n,t,p⟩

theorem decoded (ok : singleton r tag raw = some e) :
    ∃ d, ProtocolCbor.Canonical raw d ∧ FrameWire.frame d = true ∧
      ∃ v h g, d = .array [v,.array [.nat 1,.text r],.nat e.ordinal,h,g,.nat e.time,
        .array [.array [.nat tag,e.payload]]] := by
  simp [singleton,Option.bind_eq_some_iff] at ok
  obtain ⟨d,h,more⟩ := ok
  split at more
  · simp [guard,Option.bind_eq_some_iff] at more
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := more
    exact ⟨_,(PrefixExample.structural h).1,(PrefixExample.structural h).2,_,_,_,rfl⟩
  · contradiction

#print axioms decoded
end Wvn.RepoEvent
