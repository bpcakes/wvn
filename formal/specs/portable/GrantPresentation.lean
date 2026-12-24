import CallerGrant
import GrantOrder
import EvidenceClosure

/- PS-WIRE-TOK-01 and PS-WIRE-REL-01. Array lengths are observable
   directly in a disclosed SignedTokenChain. Model commitments as opaque
   Digests. This is a property of the public record shape, independent
   of how any Digest is computed or what Repository it names. -/
namespace Wvn.GrantPresentation
open WireCbor (Data)
open DelegatedGrant (Grant extract)
open SequenceWire (Digest)
open CallerGrant (tokens)

def columns (bs : ByteArray) : Option Nat := do
  let .array xs ← RecordCbor.decode bs | none
  let .array entries ← xs[10]? | none
  return entries.length

theorem lengthOf {xs : List Data} {ys : List Digest} {f : Data → Option Digest}
    (ok : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp at ok; simp [ok]
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,tail,rfl⟩ := ok
    simp [ih tail]

theorem reported (ok : extract raw = some g) : columns raw = some g.repos.length := by
  simp [extract,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨data,decoded,_,hit⟩ := ok
  unfold DelegatedGrant.parse at hit
  split at hit
  · simp [Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,_,_,_,_,_,_,_,names,rfl⟩ := hit
    simp [columns,decoded,lengthOf names]
  · contradiction

theorem presented (ok : tokens c v rows rules = some gs) (m : g ∈ gs) :
    ∃ raw sig, Data.array [.bytes raw,sig] ∈ rows ∧
      columns raw = some g.repos.length := by
  simp [tokens,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨claims,auth,grants,_⟩ := ok
  obtain ⟨recovered,member,d,_,hit⟩ := (DelegatedGrant.aligned grants).2.2 g m
  have eq := congrArg Grant.repos (DelegatedGrant.opening hit).1
  change recovered.repos = g.repos at eq
  obtain ⟨row,mem,hit⟩ := EvidenceClosure.allOutputs auth member
  unfold ApprovalAuthority.token at hit
  split at hit
  · simp [DelegatedGrant.read,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,_,_,parsed,_⟩ := hit
    exact ⟨_,_,mem,by rw [reported parsed,eq]⟩
  · contradiction

theorem changedShape (left : extract a = some p) (right : extract b = some g)
    (diff : p.repos.length ≠ g.repos.length) : columns a ≠ columns b := by
  rw [reported left,reported right]
  exact fun eq => diff (Option.some.inj eq)

theorem exposedByCaller (ok : CallerGrant.check c v raw = some (q,.delegated gs)) (m : g ∈ gs) :
    ∃ rows rules sig bs s, q.auth = .array [.nat 1,.array [.array rows,.array rules,sig]] ∧
      Data.array [.bytes bs,s] ∈ rows ∧ columns bs = some g.repos.length := by
  obtain ⟨_,_,xs,rules,sig,parsed,proof⟩ := CallerGrant.signedReads ok m
  obtain ⟨bytes,sg,mem,shape⟩ := presented proof m
  exact ⟨xs,rules,sig,bytes,sg,parsed,mem,shape⟩

#print axioms lengthOf
#print axioms reported
#print axioms presented
#print axioms changedShape
#print axioms exposedByCaller

end Wvn.GrantPresentation
