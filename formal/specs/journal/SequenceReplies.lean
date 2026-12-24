import SequenceBridge

/- T02. Real time is observed via cuts of the immutable frame log.
   A logical call starts with its first invocation. A lost response
   followed by a retry does not create a second logical call.
   A successful reply must be justified by the durable projection.
   The proof extracts its unique linearization point. -/
namespace Wvn.SequenceReplies
open SequenceWire SequenceFold SequenceOrder SequenceBridge
abbrev Frames := List (List Event)

def cut (fs : Frames) (n : Nat) := (fs.take n).flatten

theorem atEnd (fs : Frames) : cut fs fs.length = fs.flatten := by
  simp [cut]

theorem inclusion (fs : Frames) (le : a ≤ b) : cut fs a <+: cut fs b := by
  refine ⟨((fs.take b).drop a).flatten,?_⟩
  have frontEq := congrArg List.flatten (List.take_append_drop a (fs.take b))
  rw [List.flatten_append,List.take_take,Nat.min_eq_left le] at frontEq
  exact frontEq

theorem atPosition {xs ys : List Event} (le : xs <+: ys) (small : i < xs.length) :
    ys[i]? = xs[i]? := by
  obtain ⟨rest,rfl⟩ := le
  exact List.getElem?_append_left small

theorem projection (ok : history empty frames = some t) (n : Nat) :
    ∃ view, replay empty (cut frames n) = some view := by
  obtain ⟨rest,eq⟩ : cut frames n <+: frames.flatten := by
    refine ⟨(frames.drop n).flatten,?_⟩
    rw [cut,← List.flatten_append,List.take_append_drop]
  rw [flatten] at ok
  have full : replay empty (cut frames n ++ rest) = some t := by rw [eq]; exact ok
  obtain ⟨view,snap,_⟩ := LogReplay.committedPrefixes apply empty t full
  exact ⟨view,snap⟩

theorem recordSource (ok : replay s xs = some t) (stored : t.idem k = some e)
    (fresh : s.idem k = none) : e ∈ xs ∧ identity e = k := by
  induction xs generalizing s with
  | nil => simp [replay,LogReplay.replay] at ok; subst t; simp [fresh] at stored
  | cons a xs ih =>
    obtain ⟨m,first,tail⟩ := LogReplay.committedPrefixes apply s t (before := [a]) (after := xs) ok
    have one : apply s a = some m := first
    by_cases hit : k = identity a
    · have value : t.idem k = some a := hit.symm ▸ replayStable tail (retained one).1
      have ea := Option.some.inj (stored.symm.trans value)
      exact ⟨ea.symm ▸ List.mem_cons_self, ea ▸ hit.symm⟩
    · have miss : m.idem k = none := by
        obtain ⟨_,_,_,rfl⟩ := commit.mp one
        cases a <;> simpa [publish,hit] using fresh
      obtain ⟨inside,same⟩ := ih tail miss
      exact ⟨List.mem_cons_of_mem _ inside,same⟩

theorem fromEmptyView (ok : replay empty xs = some t) :
    t.idem (identity a) = some a ↔ a ∈ xs :=
  ⟨fun stored => (recordSource ok stored rfl).1,idemRetained ok⟩

def Seen (fs : Frames) (n : Nat) (key : Idem) (v : Option Event) : Prop :=
  ∃ view, replay empty (cut fs n) = some view ∧ view.idem key = v

def Replied (fs : Frames) (start finish : Nat) (e : Event) :=
  start ≤ finish ∧ finish ≤ fs.length ∧
  Seen fs start (identity e) none ∧ Seen fs finish (identity e) (some e)

def Linearizes (fs : Frames) (start finish : Nat) (e : Event) (i : Nat) :=
  (cut fs start).length ≤ i ∧ i < (cut fs finish).length ∧ fs.flatten[i]? = some e

theorem between (reply : Replied fs start finish e) :
    ∃ i, Linearizes fs start finish e i := by
  obtain ⟨le,len,⟨a,left,prior⟩,b,right,after⟩ := reply
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp ((fromEmptyView right).mp after)
  have ub := (List.getElem?_eq_some_iff.mp pos).choose
  have fin : cut fs finish <+: fs.flatten := by
    simpa [atEnd] using inclusion fs len
  refine ⟨i,?_,ub,(atPosition fin ub).trans pos⟩
  apply Nat.le_of_not_gt
  intro small
  have here := (atPosition (inclusion fs le) small).symm.trans pos
  have old := (fromEmptyView (a := e) left).mpr (List.mem_iff_getElem?.mpr ⟨i,here⟩)
  simp [prior] at old

def Before (a b : Event) :=
  identity a ≠ identity b ∧
    ∀ x y, a = .issue x → b = .issue y → counter x = counter y → x.value < y.value

theorem committedOrder (ok : replay s xs = some t) : xs.Pairwise Before := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨m,first,tail⟩ := LogReplay.committedPrefixes apply s t (before := [a]) (after := xs) ok
    have one : apply s a = some m := first
    refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
    intro b mem
    obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp mem
    obtain ⟨mid,advance,rest⟩ := LogReplay.committedPrefixes apply m t tail
    obtain ⟨last,hb,_⟩ := LogReplay.committedPrefixes apply mid t (before := [b]) (after := post) rest
    have two : apply mid b = some last := hb
    constructor
    · intro same
      have ne := noSecondCommit one advance same.symm
      rw [ne] at two
      contradiction
    · rintro x y rfl rfl same
      exact increasing one advance two same

variable {i j : Nat}

theorem ordered (ok : history empty fs = some t)
    (left : fs.flatten[i]? = some a) (right : fs.flatten[j]? = some b)
    (lt : i < j) : Before a b := by
  rw [flatten] at ok
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp right
  exact List.pairwise_iff_getElem.mp (committedOrder ok) i j hi hj lt

theorem uniquePoint (ok : history empty fs = some t)
    (left : fs.flatten[i]? = some a) (right : fs.flatten[j]? = some b)
    (same : identity a = identity b) : i = j ∧ a = b := by
  rcases Nat.lt_trichotomy i j with x|rfl|x
  · exact False.elim ((ordered ok left right x).1 same)
  · exact ⟨rfl,Option.some.inj (left.symm.trans right)⟩
  · exact False.elim ((ordered ok right left x).1 same.symm)

theorem realTime (ok : history empty fs = some t)
    (left : Replied fs l₀ l₁ (.issue a)) (right : Replied fs r₀ r₁ (.issue b))
    (prior : l₁ ≤ r₀) (same : counter a = counter b) : a.value < b.value := by
  obtain ⟨i,_,hi,member⟩ := between left
  obtain ⟨j,hj,_,other⟩ := between right
  have cross := (inclusion fs prior).length_le
  exact (ordered ok member other (by omega)).2 _ _ rfl rfl same

theorem restoredReply (valid : LogReplay.Valid SequenceOrder.step empty fs cp)
    (ok : LogReplay.restore SequenceOrder.step cp fs = some t)
    (reply : Replied fs start finish e) : t.idem (identity e) = some e := by
  rw [LogReplay.checkpoint valid] at ok
  have complete : history empty fs = some t := ok
  rw [flatten] at complete
  obtain ⟨i,_,_,found⟩ := between reply
  exact (fromEmptyView complete).mpr (List.mem_iff_getElem?.mpr ⟨i,found⟩)

theorem durableLookup (ok : history empty fs = some t)
    (yes : Seen fs n key (some e)) (le : n ≤ fs.length) : t.idem key = some e := by
  obtain ⟨mid,lookup,answer⟩ := yes
  obtain ⟨rest,h⟩ := inclusion fs le
  rw [atEnd] at h
  rw [flatten,← h] at ok
  obtain ⟨view,snap,suffix⟩ := LogReplay.committedPrefixes apply empty t ok
  cases Option.some.inj (snap.symm.trans lookup)
  exact replayStable suffix answer

-- Two successful answers for this request key match on every field,
-- including the original request hash, Repository, counter and value.
theorem repeated (ok : history empty fs = some t)
    (left : Seen fs l key (some a)) (lm : l ≤ fs.length)
    (right : Seen fs r key (some b)) (rm : r ≤ fs.length) : a = b :=
  Option.some.inj ((durableLookup ok left lm).symm.trans (durableLookup ok right rm))

theorem overlap (ok : history empty fs = some t)
    (left : Replied fs l₀ l₁ (.issue a)) (right : Replied fs r₀ r₁ (.issue b))
    (distinct : identity (.issue a) ≠ identity (.issue b)) (same : counter a = counter b) :
    a.value ≠ b.value := by
  obtain ⟨i,_,_,one⟩ := between left
  obtain ⟨j,_,_,two⟩ := between right
  rcases Nat.lt_trichotomy i j with x|rfl|x
  · exact Nat.ne_of_lt ((ordered ok one two x).2 _ _ rfl rfl same)
  · exact False.elim (distinct (congrArg identity (Option.some.inj (one.symm.trans two))))
  · exact Ne.symm (Nat.ne_of_lt ((ordered ok two one x).2 _ _ rfl rfl same.symm))

theorem checkedCalls {hash : EntryMerkle.Hash} (ok : run hash anchor sources = some r)
    (reply : Replied (batches r.frames) start finish e) :
    ∃ i, Linearizes (batches r.frames) start finish e i ∧
      (∀ j : Nat, (ledger r)[j]? = some e → j = i) ∧ r.view.idem (identity e) = some e := by
  have hist := (runs ok).2.2.2
  obtain ⟨i,point⟩ := between reply
  refine ⟨i,point,?_,durableLookup hist reply.2.2.2 reply.2.1⟩
  intro j hit
  exact (uniquePoint hist hit point.2.2 rfl).1

#print axioms atEnd
#print axioms inclusion
#print axioms atPosition
#print axioms projection
#print axioms recordSource
#print axioms fromEmptyView
#print axioms between
#print axioms committedOrder
#print axioms ordered
#print axioms uniquePoint
#print axioms realTime
#print axioms restoredReply
#print axioms durableLookup
#print axioms repeated
#print axioms overlap
#print axioms checkedCalls

end Wvn.SequenceReplies
