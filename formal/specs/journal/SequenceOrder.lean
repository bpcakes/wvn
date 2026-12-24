import SequenceFold
import LogOrder

/- PS-PROJ-07. Project each committed frame to its tag 19 subsequence.
   Unrelated entries stutter on the counter/effect coordinates. Global
   grant and actor-idempotency guards can remove histories. They cannot
   mint a value without an IssueSequence event. -/
namespace Wvn.SequenceOrder
open SequenceWire SequenceFold FrameIndependence
open LogBounds (M)

def separate (a b : Event) := selector a ≠ selector b ∧ identity a ≠ identity b

theorem sufficient (ok : independent (access a r) (access b t) = true) : separate a b := by
  have ab := (Bool.and_eq_true_iff.mp ok).1
  constructor
  · intro eq
    exact exclude (k := selector b) ab (by simp [access,eq]) (.inr (by simp [access]))
  · intro eq
    exact exclude (k := idemKey (identity b)) ab (by simp [access,eq])
      (.inr (by simp [access]))

theorem filtered {xs : List Event} {grants : Event → List Key} (ok : (xs.map (fun x => access x (grants x))).Pairwise
    (fun a b => independent a b = true)) : xs.Pairwise separate := by
  rw [List.pairwise_map] at ok
  exact ok.imp fun h => sufficient h

def allowed (s : View) (e : Event) :=
  valid e = true ∧ s.idem (identity e) = none ∧ ready s e = true

theorem guardIndependent (distinct : separate a b) :
    allowed (publish s a) b ↔ allowed s b := by
  obtain ⟨sel,key⟩ := distinct
  have other : identity b ≠ identity a := Ne.symm key
  cases a with
  | record x =>
    cases b <;> simp only [allowed,publish,if_neg other,ready]
  | issue x =>
    cases b with
    | record _ => simp only [allowed,publish,if_neg other,ready]
    | issue y =>
      have diff : counter y ≠ counter x := by
        intro same
        simp [counter] at same
        exact sel (by simp [selector,same.1,same.2])
      simp only [allowed,publish,if_neg other,ready,if_neg diff]

theorem snapshot (sep : xs.Pairwise separate) :
    (∃ t, replay s xs = some t) ↔ ∀ e ∈ xs, allowed s e := by
  induction xs generalizing s with
  | nil => simp [replay,LogReplay.replay]
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sep
    constructor
    · rintro ⟨t,h⟩
      obtain ⟨m,first,last⟩ := LogReplay.committedPrefixes apply s t (before := [a]) (after := xs) h
      obtain ⟨good,fresh,yes,eq⟩ := commit.mp (show apply s a = some m from first)
      subst m
      intro e mem
      rcases List.mem_cons.mp mem with eq|lt
      · exact eq.symm ▸ (show allowed s a from ⟨good,fresh,yes⟩)
      · exact (guardIndependent (head e lt)).mp ((ih tail).mp ⟨t,last⟩ e lt)
    · intro all
      obtain ⟨good,fresh,yes⟩ := all a List.mem_cons_self
      have hd : LogReplay.replay apply s [a] = some (publish s a) :=
        commit.mpr ⟨good,fresh,yes,rfl⟩
      obtain ⟨t,rest⟩ := (ih (s := publish s a) tail).mpr fun e mem =>
        (guardIndependent (head e mem)).mpr (all e (List.mem_cons_of_mem _ mem))
      refine ⟨t,?_⟩
      show LogReplay.replay apply s ([a] ++ xs) = some t
      rw [LogReplay.append,hd]
      exact rest

abbrev Batch := List Event

def step (s : View) (events : Batch) : Option View := replay s events
def history := LogReplay.replay step

theorem flatten (fs : List Batch) (s : View) :
    history s fs = replay s fs.flatten := by
  induction fs generalizing s with
  | nil => rfl
  | cons a more ih =>
    change LogReplay.replay step s ([a] ++ more) = _
    rw [LogReplay.append,List.flatten_cons]
    unfold replay
    rw [LogReplay.append]
    change (step s a).bind _ = _
    cases h : step s a with
    | none =>
      have first : LogReplay.replay apply s a = none := h
      rw [first]
      rfl
    | some t =>
      have first : LogReplay.replay apply s a = some t := h
      rw [first]
      exact ih t

theorem linearization (ok : history empty frames = some t) (k : Counter) :
    t.seq k = count k frames.flatten := by
  rw [flatten] at ok
  exact fromEmpty ok k

theorem prefixOrdered (h : history empty (pre ++ suffix) = some t)
    (earlier : history empty pre = some s) (k : Counter) :
    s.seq k ≤ t.seq k := by
  unfold history at h earlier
  rw [LogReplay.append,earlier] at h
  have later : history s suffix = some t := h
  rw [flatten] at later
  exact monotone later k

theorem checkpointValue (valid : LogReplay.Valid step empty frames cp)
    (h : LogReplay.restore step cp frames = some t) (k : Counter) :
    t.seq k = count k frames.flatten := by
  rw [LogReplay.checkpoint valid] at h
  exact linearization h k

theorem bounded (ok : replay s xs = some t)
    (initial : ∀ k, s.seq k < M) : ∀ k, t.seq k < M := by
  induction xs generalizing s with
  | nil => simp [replay,LogReplay.replay] at ok; exact ok ▸ initial
  | cons e xs ih =>
    obtain ⟨m,first,tail⟩ := LogReplay.committedPrefixes apply s t (before := [e]) (after := xs) ok
    apply ih tail
    intro k
    have one : apply s e = some m := first
    cases e with
    | record _ => rw [(effectsLogged one).2]; apply initial
    | issue i =>
      obtain ⟨_,le,hit,other⟩ := issued one
      by_cases eq : k = counter i
      · rw [eq,hit]; exact le
      · rw [other k eq]; apply initial

theorem realTimeOrder (p : history empty (pre ++ [[.issue a]]) = some s)
    (q : history s (middle ++ [[.issue b]]) = some t) (same : counter a = counter b) :
    a.value < b.value := by
  rw [flatten,List.flatten_append] at p q
  obtain ⟨m,_,left⟩ := LogReplay.committedPrefixes apply empty s p
  obtain ⟨n,between,right⟩ := LogReplay.committedPrefixes apply s t q
  exact increasing (s := m) (m := s) (n := n) (t := t) left between right same

def pick (k : Counter) : Event → Option Nat
  | .issue x => if k = counter x then some x.value else none
  | .record _ => none

theorem consecutive (ok : replay s xs = some t) (k : Counter) :
    xs.filterMap (pick k) = List.range' (s.seq k+1) (count k xs) := by
  induction xs generalizing s with
  | nil => simp [count]
  | cons e xs ih =>
    obtain ⟨mid,hd,tl⟩ := LogReplay.committedPrefixes apply s t (before := [e]) (after := xs) ok
    have one : apply s e = some mid := hd
    have tail := ih tl
    have deltaCount : count k (e::xs) = bump e k + count k xs := by simp [count]
    rw [List.filterMap_cons,deltaCount,tail]
    cases e with
    | record _ => simp [pick,bump,(effectsLogged one).2]
    | issue x =>
      obtain ⟨inc,_,hit,other⟩ := issued one
      by_cases eq : k = counter x
      · subst k
        simp [pick,bump,hit,inc,Nat.one_add,List.range'_succ]
      · simp [pick,bump,eq,other k eq]

theorem exactHistory (ok : history empty frames = some t) (k : Counter) :
    frames.flatten.filterMap (pick k) = List.range' 1 (t.seq k) ∧ t.seq k < M := by
  have eq := linearization ok k
  rw [flatten] at ok
  exact ⟨by simpa [eq,empty] using consecutive ok k,
    bounded ok (fun _ => show 0 < M by decide) k⟩

theorem noReuse (ok : history empty frames = some t) (k : Counter) :
    (frames.flatten.filterMap (pick k)).Pairwise (· < ·) := by
  rw [(exactHistory ok k).1]
  exact List.pairwise_lt_range' 1

theorem ithValue (ok : history empty frames = some t) (k : Counter) (le : i < t.seq k) :
    (frames.flatten.filterMap (pick k))[i]? = some (i+1) := by
  rw [(exactHistory ok k).1,List.getElem?_range' le]
  simp [Nat.add_comm]

#print axioms sufficient
#print axioms filtered
#print axioms guardIndependent
#print axioms snapshot
#print axioms flatten
#print axioms linearization
#print axioms prefixOrdered
#print axioms checkpointValue
#print axioms bounded
#print axioms realTimeOrder
#print axioms consecutive
#print axioms exactHistory
#print axioms noReuse
#print axioms ithValue

end Wvn.SequenceOrder
