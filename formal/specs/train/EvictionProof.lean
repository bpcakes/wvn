import MergeConflict
import DependencyCut
import QueueProjection

/- PS-WIRE-LOG-05, PS-MUT-QUE-01, PS-PROJ-06. Reconstruct MergeConflict
   from the live QueueEntry and the pre-frame BranchTip. A Pack omission
   cannot substitute for an authenticated RedactContent event. Unlike a
   Shape 2 byte-comparison exemption, a tombstone at either cut suffices
   to establish an unavailable input for this eviction. -/
namespace Wvn.EvictionProof
open SequenceWire (Digest)
open WireCbor (Data)
open QueueProjection (Row)
open TreeSplice (Leaves)
open EvidenceClosure (Reader)
open RevertEvidence (Cut times)
open DependencyCut (Opening Openings)
open MergeConflict (divergent regular path)
open TextLines (Raw)

def authorized (c : Cut) (r : Reader) (d : Digest) (data : Option Raw) :=
  decide ((d ∈ r.removed ∧ times c d ≠ [] ∧ data = none) ∨
    (d ∉ r.removed ∧ times c d = [] ∧ data ≠ none))

def observe (c : Cut) (r : Reader) (v : Option Data) : Option (Option Raw) := do
  let some (.array [.nat 0,.array [b,t,.flag false,.flag _,.nat n]]) := v | none
  let d ← Digest.read b
  guard (Digest.read t = some d ∧ n ≤ 262144)
  let data := (RestackTrees.content r v).map Prod.snd
  guard (authorized c r d data)
  return data

theorem erased (ok : observe c r v = some none) :
    ∃ d ∈ r.removed, ∃ i, (d,i) ∈ c.erasures := by
  unfold observe at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨d,_,_,proof,empty⟩ := ok
    unfold authorized at proof
    rcases of_decide_eq_true proof with ⟨mem,ne,_⟩ | ⟨_,_,ne⟩
    · obtain ⟨i,hit⟩ := List.exists_mem_of_ne_nil _ ne
      exact ⟨d,mem,i,RevertEvidence.onLog.mp hit⟩
    · exact False.elim (ne (by simp [empty]))
  · contradiction

theorem witnessed (ok : observe c r v = some (some bytes)) :
    ∃ m, RestackTrees.content r v = some (m,bytes) := by
  unfold observe at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,eq⟩ := ok
    rcases eq with got|got
    · exact ⟨false,got⟩
    · exact ⟨true,got⟩
  · contradiction

def check (c : Cut) (r : Reader) (b a t : Option Data) : Bool :=
  if regular b a t then
    (observe c r b).any fun x => (observe c r a).any fun y =>
      (observe c r t).any fun z => path b a t x y z
  else divergent b a t

theorem reason (ok : check c r b a t = true) :
    divergent b a t = true ∧ (regular b a t = false ∨
      ∃ x y z, observe c r b = some x ∧ observe c r a = some y ∧
        observe c r t = some z ∧ path b a t x y z = true) := by
  unfold check at ok
  split at ok
  · simp only [Option.any_eq_true] at ok
    obtain ⟨x,one,y,two,z,three,hit⟩ := ok
    exact ⟨(Bool.and_eq_true_iff.mp hit).1,.inr ⟨x,y,z,one,two,three,hit⟩⟩
  · rename_i no
    exact ⟨ok,.inl (Bool.eq_false_iff.mpr no)⟩

theorem inventory (cut : RevertEvidence.atCut repo n blocks = some c)
    (missing : observe c r v = some none) :
    ∃ d ∈ r.removed, ∃ i, ∃ b ∈ blocks, ∃ delta raw,
      InventoryFold.delta b.head.ordinal b.slots = some delta ∧
      Data.array [.text repo,raw,.nat i] ∈ delta.tombs ∧ Digest.read raw = some d := by
  obtain ⟨d,mem,i,hit⟩ := erased missing
  exact ⟨d,mem,i,(RevertEvidence.fromInventory cut (RevertEvidence.onLog.mpr hit)).2⟩

-- Structural conflicts need no payload opening. For three same-mode
-- regular files, a missing proof fails the path check. A proven erasure
-- is represented by some none and invokes the unavailable-input rule.
theorem structural (ordinary : regular b a t = false) :
    check c r b a t = divergent b a t := by simp [check,ordinary]

theorem complete (ordinary : regular b a t = true) :
    check c r b a t = true ↔
      ∃ x y z, observe c r b = some x ∧ observe c r a = some y ∧
        observe c r t = some z ∧ path b a t x y z = true := by
  refine ⟨fun ok => (reason ok).2.resolve_left (by simp [ordinary]),?_⟩
  rintro ⟨x,y,z,one,two,three,hit⟩
  simp [check,ordinary,one,two,three,hit]

theorem replay (ok : check c r b a t = true)
    (bound : ∀ v ∈ [b,a,t], ∀ x, observe c r v = some x →
      ∃ y, observe c' r' v = some y ∧ MergeConflict.loses x y) :
    check c' r' b a t = true := by
  obtain ⟨dirty,rule⟩ := reason ok
  rcases rule with structural | ⟨x,y,z,one,two,three,hit⟩
  · simp [check,structural,dirty]
  obtain ⟨_,a1,p⟩ := bound b (by simp) _ one
  obtain ⟨_,a2,q⟩ := bound a (by simp) _ two
  obtain ⟨_,a3,s⟩ := bound t (by simp) _ three
  simp [check,a1,a2,a3,MergeConflict.persistent hit p q s,dirty]

def conflict (c : Cut) (r : Reader) (b a t : Leaves) :=
  ((b ++ a ++ t).map Prod.fst).any fun p => check c r (b.lookup p) (a.lookup p) (t.lookup p)

theorem realPath (ok : conflict c r b a t = true) :
    ∃ p ∈ (b ++ a ++ t).map Prod.fst, check c r (b.lookup p) (a.lookup p) (t.lookup p) = true ∧
      divergent (b.lookup p) (a.lookup p) (t.lookup p) = true := by
  obtain ⟨p,mem,hit⟩ := List.any_eq_true.mp ok
  exact ⟨p,mem,hit,(reason hit).1⟩

theorem stable (ok : conflict c r b a t = true)
    (bound : ∀ p, ∀ v ∈ [b.lookup p,a.lookup p,t.lookup p], ∀ x, observe c r v = some x →
      ∃ y, observe c' r' v = some y ∧ MergeConflict.loses x y) :
    conflict c' r' b a t = true := by
  obtain ⟨p,mem,hit⟩ := List.any_eq_true.mp ok
  exact List.any_eq_true.mpr ⟨p,mem,replay hit (bound p)⟩

def resolve (o : Opening) (n : Nat) (prior : List Data) (q : Row) (tip : Digest) :
    Option Bool := do
  let s ← LogReplay.replay (ReleaseLineage.advance (q.repo,q.branch)) ReleaseLineage.empty prior
  guard (s.sequence.getLast? = some tip)
  let cut ← RevertEvidence.atCut q.repo n o.history
  let ts ← SubmitCatalog.trees o.reader o.nodes
  let h ← RevertPoint.header o.reader q.repo q.expected
  guard (h.change = q.change)
  let b ← RevertPoint.base o.reader ts q.repo q.expected
  let a ← ts.lookup h.root
  let t ← RevertPoint.snapshot o.reader ts q.repo tip
  return conflict cut o.reader b a t

theorem snapshots (ok : resolve o n prior q tip = some true) :
    ∃ s cut ts h b a t, LogReplay.replay (ReleaseLineage.advance (q.repo,q.branch))
      ReleaseLineage.empty prior = some s ∧ s.sequence.getLast? = some tip ∧
      RevertEvidence.atCut q.repo n o.history = some cut ∧ SubmitCatalog.trees o.reader o.nodes = some ts ∧
      RevertPoint.header o.reader q.repo q.expected = some h ∧ h.change = q.change ∧
      RevertPoint.base o.reader ts q.repo q.expected = some b ∧ ts.lookup h.root = some a ∧
      RevertPoint.snapshot o.reader ts q.repo tip = some t ∧ conflict cut o.reader b a t = true := by
  simp [resolve,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨s,u,v,c,w,ts,i,h,j,k,b,l,a,m,t,x,hit⟩ := ok
  exact ⟨s,c,ts,h,b,a,t,u,v,w,i,j,k,l,m,x,hit⟩

def decision (n : Nat) (os : Openings) (prior : List Data) (live : List Row)
    (repo br change : String) (number : Nat) (d : Data) : Option Bool := do
  let tip ← Digest.read d
  let q ← live.find? fun x => decide (x.repo = repo ∧ x.branch = br ∧ x.change = change)
  guard (q.number = number)
  let o ← os.lookup (repo,br)
  resolve o n prior q tip

theorem current (ok : decision n os prior live repo br change number d = some true) :
    ∃ tip q o, Digest.read d = some tip ∧ q ∈ live ∧
      q.repo = repo ∧ q.branch = br ∧ q.change = change ∧ q.number = number ∧
      os.lookup (repo,br) = some o ∧ resolve o n prior q tip = some true := by
  simp [decision,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨tip,raw,q,hit,key,o,opened,proof⟩ := ok
  have facts := List.find?_some hit
  simp at facts
  obtain ⟨r,b,ch⟩ := facts
  exact ⟨tip,q,o,raw,List.mem_of_find?_eq_some hit,r,b,ch,key,opened,proof⟩

-- The CheckFailed settlement predicate is evaluated by QueueRoute.
def allow (n : Nat) (os : Openings) (prior : List Data) (live : List Row) : Data → Bool
  | .array [.text repo,.nat 16,.array (.array [.nat 2,.array [.text br,.text ch,.nat k,why]]::_)] =>
    match why with
    | .array [.nat 0,.array [d]] => (decision n os prior live repo br ch k d).getD false
    | .array [.nat 1,.array [_,_,_,_,_]] => true
    | _ => false
  | _ => true

theorem accepted (ok : allow n os prior live
    (.array [.text repo,.nat 16,.array (.array [.nat 2,.array [.text br,.text ch,.nat k,
       .array [.nat 0,.array [d]]]]::xs)]) = true) :
    decision n os prior live repo br ch k d = some true := by
  change (decision _ _ _ _ _ _ _ _ _).getD false = true at ok
  cases h : decision n os prior live repo br ch k d <;> simp [h] at ok ⊢
  exact ok

#print axioms erased
#print axioms witnessed
#print axioms reason
#print axioms inventory
#print axioms structural
#print axioms complete
#print axioms replay
#print axioms realPath
#print axioms stable
#print axioms snapshots
#print axioms current
#print axioms accepted

end Wvn.EvictionProof
