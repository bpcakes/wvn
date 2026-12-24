import FrameAdmission
/- sharded MUT-00, sharded PROJ-01. The single-flight slot belongs to a process.
   A crash clears the slot, never a conditional request already sent to
   the provider. The latter can win only its original ordinal. An ordinal
   counts whole frames, including a co-frame with 32 different entries. -/
namespace Wvn.ShardAppender
open JournalFrame FrameAdmission FrameKeys

abbrev Digest := ByteArray → ByteArray
abbrev Tape := List ByteArray

def tip (digest : Digest) (xs : Tape) :=
  xs.getLast?.map (fun raw => digest (WireCbor.preimage .frame raw))

structure Flight where
  target : Shard
  cut : Tape
  raw : ByteArray
  view : FrameAdmission.View
  entries : List Evidence
  plan : Plan

def ready (digest : Digest) (x : Flight) :=
  x.view.cursor = x.cut.length ∧ x.view.previousDigest = tip digest x.cut ∧
  x.plan.head.shard = x.target ∧ prepare x.view x.entries x.raw = some x.plan ∧
  decideFrame x.view x.entries x.raw = some (true,true)

theorem proposal (ok : ready digest x) :
    FrameWire.accept x.raw = true ∧ x.plan.head.ordinal = x.cut.length ∧
    x.plan.previous = tip digest x.cut ∧ (x.view.history ++ added x.plan.rows).Nodup ∧
    1 ≤ x.plan.rows.length ∧ x.plan.rows.length ≤ 32 := by
  obtain ⟨len,prev,_,read,result⟩ := ok
  obtain ⟨_,syntaxOK,p,h,admit,_,_,fresh⟩ := stronger result
  cases Option.some.inj (h.symm.trans read)
  have valid := (scope admit).2.2.2.1.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,head,_⟩ := source h
  have cursor : x.plan.head.cursor = x.view.cursor := by rw [head]; rfl
  have ordinal : x.plan.head.ordinal = x.plan.head.cursor := valid.contiguous
  have bounds := JournalFrame.limits valid
  refine ⟨syntaxOK,ordinal.trans (cursor.trans len),(prefixAgreement fresh).1.trans prev,
    (prefixAgreement fresh).2.2.1,?_⟩
  simpa [FrameDecision.frame,entries] using bounds

-- Provider outcome for an immutable append-only shard.
def won (checked length : Nat) := decide (checked = length)
def applyAt (t : Tape) (x : Flight) :=
  if won x.cut.length t.length then t ++ [x.raw] else t

variable {x y : Flight} {t : Tape}

theorem noSkip (old : x.cut <+: t) (win : won x.cut.length t.length = true) :
    x.cut = t := old.eq_of_length (of_decide_eq_true win)

theorem collision (prior : x.cut <+: t) (late : x.cut ≠ t) :
    applyAt t x = t := by
  unfold applyAt
  split
  · next win => exact False.elim (late (noSkip prior win))
  · rfl

theorem survives (t : Tape) (x : Flight) : t <+: applyAt t x := by
  unfold applyAt
  split
  · exact List.prefix_append _ _
  · exact List.prefix_rfl

theorem singleWinner (a : x.cut = t) (b : y.cut = t) :
    applyAt (applyAt t x) y = t ++ [x.raw] := by simp [applyAt,won,a,b]

inductive History (digest : Digest) (s : Shard) : Tape → List Extra → Prop where
  | start : History digest s [] []
  | append {x : Flight} (ok : ready digest x) (belongs : x.target = s)
      (before : History digest s x.cut x.view.history) :
      History digest s (x.cut ++ [x.raw]) (x.view.history ++ added x.plan.rows)

theorem authenticated (ok : History digest s t ids) :
    ids.Nodup ∧ ∀ r ∈ t, FrameWire.accept r = true := by
  induction ok with
  | start => simp
  | append ready _ _ ih =>
    refine ⟨(proposal ready).2.2.2.1,?_⟩
    simp only [List.mem_append,List.mem_singleton]
    rintro r (hit | rfl)
    · exact ih.2 r hit
    · exact (proposal ready).1

theorem links (ok : History digest s t ids) (final : t = prior ++ [raw]) :
    ∃ x : Flight, x.raw = raw ∧ x.cut = prior ∧ x.target = s ∧ x.plan.previous = tip digest prior ∧
      x.plan.head.ordinal = prior.length ∧ History digest s prior x.view.history ∧
      ids = x.view.history ++ added x.plan.rows := by
  cases ok with
  | start => simp at final
  | @append f admissible belongs prev =>
    have last := congrArg List.getLast? final
    simp only [List.getLast?_concat,Option.some.injEq] at last
    subst raw
    have same := List.append_cancel_right final
    subst prior
    exact ⟨_,rfl,rfl,belongs,(proposal admissible).2.2.1,(proposal admissible).2.1,prev,rfl⟩

abbrev Active := Shard → Option Flight
def free (busy : Bool) (cursor length : Nat) := !busy && decide (cursor = length)

def start (a : Active) (x : Flight) (length : Nat) : Option Active :=
  if free (a x.target).isSome x.view.cursor length then
    some (fun s => if s = x.target then some x else a s)
  else none

theorem acquired (ok : start a x len = some b) :
    a x.target = none ∧ x.view.cursor = len ∧ b x.target = some x ∧
    ∀ s, s ≠ x.target → b s = a s := by
  unfold start at ok
  split at ok
  · rename_i h
    cases ok
    simp [free] at h
    exact ⟨h.1,h.2,if_pos rfl,fun _ n => if_neg n⟩
  · contradiction

theorem singleFlight (ok : start a x len = some b) (same : y.target = x.target) :
    start b y n = none := by simp [start,free,same,(acquired ok).2.2.1]

theorem parallel (ok : start a x len = some b) (other : y.target ≠ x.target)
    (openSlot : a y.target = none) (synced : y.view.cursor = n) :
    (start b y n).isSome = true := by
  simp [start,free,(acquired ok).2.2.2 _ other,openSlot,synced]

#print axioms proposal
#print axioms noSkip
#print axioms collision
#print axioms survives
#print axioms singleWinner
#print axioms authenticated
#print axioms links
#print axioms acquired
#print axioms singleFlight
#print axioms parallel
end Wvn.ShardAppender
