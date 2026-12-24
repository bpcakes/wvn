import ReceiptRule
import LogReplay
/- PS-WIRE-LOG-05, PS-MUT-CHK-01 and the Glossary Taint entry.
   Project a single (Repository, ScopeDigest) coordinate. The
   projection uses either an exact distinct list of affected
   scopes or an epoch bump. Keep the externally recomputed affected set
   explicit because the record alone contains only the result. -/
namespace Wvn.RetractEpoch
open WireCbor (Data)
open SequenceWire (Digest)
open LogBounds (M counterSum increment)

structure Counts where
  epoch : Nat
  localGen : Nat
  deriving DecidableEq

structure Change where
  all : Bool
  scopes : List Digest

def parse : Data → Option Change
  | .array [_,.array _,.array ids,.flag bump] => return ⟨bump,← ids.mapM Digest.read⟩
  | _ => none

def read (raw : ByteArray) : Option Change := do
  let value ← RecordCbor.decode raw
  guard (LogSchemas.retract value)
  parse value

def covers (c : Change) (affected : List Digest) :=
  if c.all then c.scopes.isEmpty
  else decide (c.scopes.Nodup ∧ c.scopes.length ≤ 4096) &&
    affected.all (fun d => decide (d ∈ c.scopes)) &&
    c.scopes.all (fun d => decide (d ∈ affected))

def total (s : Counts) := s.epoch + s.localGen

def update (s : Counts) (c : Change) (k : Digest) : Option Counts := do
  let next ← if c.all then do pure (Counts.mk (← increment s.epoch) s.localGen)
    else if k ∈ c.scopes then do pure (Counts.mk s.epoch (← increment s.localGen)) else some s
  let _ ← counterSum next.epoch next.localGen
  return next

def step (k : Digest) (s : Counts) (input : ByteArray × List Digest) : Option Counts := do
  let c ← read input.1
  guard (covers c input.2)
  update s c k

theorem hit (ok : covers c affected = true) (m : k ∈ affected) :
    c.all = true ∨ k ∈ c.scopes := by
  by_cases a : c.all
  · exact .inl a
  · simp [covers,a] at ok
    exact .inr (ok.1.2 k m)

theorem exact (ok : update s c k = some t) :
    total t < M ∧ total t = total s + (if c.all = true ∨ k ∈ c.scopes then 1 else 0) := by
  unfold update at ok
  split at ok
  · simp [Option.bind_eq_some_iff,LogBounds.incrementIff,LogBounds.taintExact] at ok
    obtain ⟨_,⟨_,rfl⟩,_,lim,_,rfl⟩ := ok
    simp [total, *] <;> omega
  · split at ok
    · simp [Option.bind_eq_some_iff,LogBounds.incrementIff,LogBounds.taintExact] at ok
      obtain ⟨_,⟨_,rfl⟩,_,lim,_,rfl⟩ := ok
      simp [total, *] <;> omega
    · simp [Option.bind_eq_some_iff,LogBounds.taintExact] at ok
      obtain ⟨_,lim,_,rfl⟩ := ok
      simp [total, *]

theorem progress (ok : step k s op = some t) :
    total s ≤ total t ∧ (k ∈ op.2 → total s < total t) := by
  simp [step,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨c,_,coverage,updated⟩ := ok
  rw [(exact updated).2]
  exact ⟨Nat.le_add_right _ _,fun h => by simp [hit coverage h]⟩

theorem grows (ok : LogReplay.replay (step k) s xs = some t) : total s ≤ total t := by
  induction xs generalizing s with
  | nil => cases ok; exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨mid,h,tail⟩ := LogReplay.committedPrefixes (step k) s t (before := [x]) (after := xs) ok
    exact Nat.le_trans (progress (show step k s x = some mid from h)).1 (ih tail)

theorem forever {reader : EvidenceClosure.Reader} {c : ReceiptBytes.Claim} {snap : ReceiptRule.Snapshot} {op : ByteArray × List Digest}
    (old : c.generation = total s)
    (affected : k ∈ op.2) (change : step k s op = some t)
    (suffix : LogReplay.replay (step k) t xs = some u)
    (epoch : snap.repoGen = u.epoch) (localGen : snap.scopeGen = u.localGen) :
    ¬ ReceiptRule.Eligible reader p snap spec env slot c := by
  intro valid
  have generation := (ReceiptRule.taintBound valid).1
  rw [epoch,localGen,old] at generation
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le ((progress change).2 affected) (grows suffix)) generation

theorem unseen (d : Digest) : covers ⟨false,[]⟩ [] = true ∧
    covers ⟨false,[]⟩ [d] = false := by simp [covers]

#print axioms hit
#print axioms exact
#print axioms progress
#print axioms grows
#print axioms forever
#print axioms unseen

end Wvn.RetractEpoch
