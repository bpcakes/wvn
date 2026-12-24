import GrantBinding
import RpcWire
import WireAtoms
/- sharded WIRE-REP-03 and sharded MUT-LAND-01/02. A sampled cut is ordered by
   (Repository, branch). Tip absence is independent of cursor zero.
   On collision the sampled cut and receipt checks must be fresh. -/
namespace Wvn.ConsumerCut
open CommitWire Window WireCbor WireAtoms

def liftCut (s : Snapshot) : ConsumerView :=
  ⟨name s.repo,name s.branch,s.tip.map octets,s.position⟩

theorem tip {a b : Option ByteArray} (eq : a.map octets = b.map octets) : a = b := by
  cases a <;> cases b <;> simp at eq ⊢
  exact bytes _ _ eq

theorem lossless (a b : Snapshot) (same : liftCut a = liftCut b) : a = b := by
  cases a; cases b
  simp only [liftCut,ConsumerView.mk.injEq] at same
  obtain ⟨repo,branch,rev,here⟩ := same
  rw [names _ _ repo,names _ _ branch,tip rev,here]

def key (s : ConsumerView) : ConsumerKey := (s.repo,s.branch)

theorem orderedKeys {rows : List Snapshot} (h : rows.Pairwise (fun a b : Snapshot =>
    a.repo < b.repo ∨ a.repo = b.repo ∧ a.branch < b.branch)) :
    ((rows.map liftCut).map key).Nodup := by
  rw [List.map_map,List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply h.imp
  intro a b lt same
  simp only [Function.comp_apply,liftCut,key,Prod.mk.injEq] at same
  have repo := names _ _ same.1
  have branch := names _ _ same.2
  rcases lt with first | second
  · rw [repo] at first; simp at first
  · have h := second.2; rw [branch] at h; simp at h

def readList (xs : List Data) : Option (List ConsumerView) := do
  guard (consumersOK (.array xs))
  return (← xs.mapM snapshot).map liftCut

theorem unique (h : readList xs = some ys) : (ys.map key).Nodup := by
  simp [readList,guard,Option.bind_eq_some_iff] at h
  obtain ⟨ok,rows,same,rfl⟩ := h
  obtain ⟨_,ys,hit,sorted⟩ := consumerBoundary ok
  cases Option.some.inj (hit.symm.trans same)
  exact orderedKeys sorted

def sampleMatches (captured observed : List ConsumerView) :=
  decide (captured = observed)

theorem mismatch (ok : sampleMatches xs ys = true) (mem : r ∈ xs) :
    r ∈ ys := by
  simp [sampleMatches] at ok
  exact ok ▸ mem

theorem stale (retry : Admitted state v w)
    (needs : w.requiredConsumers (key (liftCut old)))
    (fresh : liftCut now = w.checkedTip w.context.now (key (liftCut old)))
    (changed : old ≠ now) :
    w.observed (key (liftCut old)) ≠ liftCut old :=
  mustResample retry needs (fun eq => changed (lossless _ _ (eq.trans fresh.symm)))

-- Authorization of an already authenticated grant body. The signature
-- result stays attached to the exact L1 claims and issuer through L2.
def current (s : TokenWire.Live) (now : Nat) (b : ByteArray) : Option TokenWire.Claims := do
  let c ← TokenWire.body b
  guard (s.issuer c.issuer = true ∧ s.registry (s.ids c.sponsor) = some c.kind ∧
    s.sponsored c.actor c.sponsor = true ∧ s.active c.token = true ∧ c.issued ≤ now ∧ now < c.expires)
  return c

theorem sameDecision (authenticated : TokenWire.accept verify s atMs token = some c)
    (stored : TokenWire.decodeToken token = some (c,b,sig)) :
    current view time b = TokenWire.accept verify view time token := by
  obtain ⟨body,signature,original,signed⟩ := (TokenWire.grants authenticated).1
  rw [stored,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at original
  obtain ⟨_,rfl,rfl⟩ := original
  simp [current,TokenWire.accept,stored,(TokenWire.decoded stored).2.2,signed]

#print axioms tip
#print axioms lossless
#print axioms orderedKeys
#print axioms unique
#print axioms mismatch
#print axioms stale
#print axioms sameDecision
end Wvn.ConsumerCut
