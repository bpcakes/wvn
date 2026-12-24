import Revocation
/- §3.1 Steps 3–5 and §8. One control ordinal denotes a whole
   JournalFrame. Read, authenticate and validate before replay. -/
namespace Wvn.ControlPrefix
open JournalFrame Revocation

abbrev Batch := Frame Control

def facts (f : Batch) : ControlLog :=
  f.entries.map fun e => (f.ordinal,e.payload)

def dedicated : Control → Prop
  | .create _ | .beginRestore _ => True
  | _ => False

-- A suffix can be checked for structure without knowing which revocations
-- began before it. Phase 3a additionally needs the entire prefix and Headroom.
structure FrameShape (v : View) (f : Batch) (allowed : Control → Prop) : Prop where
  valid : Valid v f allowed
  control : f.shard = .control
  single : ∀ e ∈ f.entries, dedicated e.payload → f.entries.length = 1
  separate : ∀ n id op, (n,Control.finalizeRestore id) ∈ facts f →
    (n,Control.finalizeRevoke op) ∉ facts f

theorem exclusive (ok : FrameShape v f q) (hit : (n,x) ∈ facts f) (own : dedicated x) :
    facts f = [(n,x)] := by
  obtain ⟨e,member,h⟩ := List.mem_map.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  have one := ok.single e member own
  obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp one
  rw [eq] at member
  have same := List.mem_singleton.mp member
  simp [facts,eq,same]

theorem createAlone (ok : FrameShape v f q) (hit : (n,Control.create r) ∈ facts f) :
    facts f = [(n,Control.create r)] := exclusive ok hit trivial

-- The old projection contains every frame below the applied length.
-- A verified suffix must advance by one per ordinal, including frames
-- containing facts unrelated to revocation.
inductive Replay : Nat → List Batch → Nat → Prop where
  | done (n : Nat) : Replay n [] n
  | next {n m : Nat} {f : Batch} {rest : List Batch} {v : View} {q : Control → Prop}
      (ok : FrameShape v f q) (atHead : f.ordinal = n) (suffix : Replay (n+1) rest m) :
      Replay n (f :: rest) m

def events (fs : List Batch) := fs.flatMap facts

theorem length (ok : Replay n fs tip) : n + fs.length = tip := by
  induction ok with
  | done => simp
  | next _ _ _ ih => simp only [List.length_cons]; omega

theorem interval (ok : Replay n fs tip) (hit : (i,x) ∈ events fs) :
    n ≤ i ∧ i < tip := by
  induction ok with
  | done => simp [events] at hit
  | @next n m f rest v q _ atHead suffix ih =>
    rw [show events (f :: rest) = facts f ++ events rest from List.flatMap_cons] at hit
    rcases List.mem_append.mp hit with current | later
    · obtain ⟨a,_,same⟩ := List.mem_map.mp current
      have eq := (Prod.mk.inj same).1
      have size := length suffix
      omega
    · have h := ih later
      omega

theorem join (first : Replay i xs n) (second : Replay n ys m) : Replay i (xs ++ ys) m := by
  induction first with
  | done => exact second
  | next ok same _ ih => exact Replay.next ok same (ih second)

-- Two facts at a single verified ordinal must be in the same frame.
theorem oneFrame (ok : Replay n fs tip) (xhit : (i,x) ∈ events fs)
    (yhit : (i,y) ∈ events fs) :
    ∃ f ∈ fs, (∃ v q, FrameShape v f q) ∧ (i,x) ∈ facts f ∧ (i,y) ∈ facts f := by
  induction ok with
  | done => simp [events] at xhit
  | @next n m f rest v q checked atHead suffix ih =>
    rw [show events (f :: rest) = facts f ++ events rest from List.flatMap_cons] at xhit yhit
    rcases List.mem_append.mp xhit with here | after
    · rcases List.mem_append.mp yhit with same | late
      · exact ⟨f,.head _,⟨v,q,checked⟩,here,same⟩
      · obtain ⟨a,_,eq⟩ := List.mem_map.mp here
        have := (Prod.mk.inj eq).1
        have := (interval suffix late).1
        omega
    · rcases List.mem_append.mp yhit with first | last
      · obtain ⟨a,_,eq⟩ := List.mem_map.mp first
        have := (Prod.mk.inj eq).1
        have := (interval suffix after).1
        omega
      · obtain ⟨frame,member,both⟩ := ih after last
        exact ⟨frame,.tail _ member,both⟩

theorem noCoFrame (ok : Replay n fs tip) (create : (i,Control.create r) ∈ events fs)
    (other : (i,x) ∈ events fs) : x = Control.create r := by
  obtain ⟨_,_,⟨_,_,checked⟩,same,hit⟩ := oneFrame ok create other
  rw [createAlone checked same] at hit
  simpa using hit

theorem distinctFinals {id : Nat} (ok : Replay n fs tip)
    (restore : (i,Control.finalizeRestore id) ∈ events fs)
    (revoke : (j,Control.finalizeRevoke op) ∈ events fs) : i ≠ j := by
  intro same
  subst j
  obtain ⟨_,_,⟨_,_,checked⟩,fin,old⟩ := oneFrame ok restore revoke
  exact checked.separate i id op fin old

theorem catchUp (ok : Replay applied rest tip) (past : List Batch) :
    events past ++ events rest = events (past ++ rest) ∧ applied + rest.length = tip := by
  exact ⟨by simp [events],length ok⟩

theorem noGap (gap : f.ordinal ≠ n) : ¬ Replay n (f :: fs) tip := by
  intro valid
  cases valid with
  | next _ same _ => exact gap same

-- Count BeginRevoke entries on the verified prefix, across all frames.
-- A later record closes only its exact operation. One frame can contain
-- several unrelated operations. Truncate before matching either side.
def unfinalized (log : ControlLog) (n : Nat) : List Op :=
  let prefixLog := before log n
  prefixLog.filterMap fun (i, event) =>
    match event with
    | .beginRevoke op =>
        if prefixLog.any (fun f => decide (i < f.1 ∧ f.2 = .finalizeRevoke op))
        then none else some op
    | _ => none

def Headroom (log : ControlLog) (n : Nat) :=
  CanBeginRestore n (unfinalized log n).length

theorem beginAlone {id : Nat} (ok : FrameShape v f q)
    (hit : (n,Control.beginRestore id) ∈ facts f) (space : Headroom log n) :
    facts f = [(n,Control.beginRestore id)] ∧ n + 2 + (unfinalized log n).length < maxSQL :=
  ⟨exclusive ok hit trivial,(beginExact _ _).mp space⟩

theorem openIff (log : ControlLog) (n : Nat) (op : Op) :
    op ∈ unfinalized log n ↔
      ∃ i, (i, Control.beginRevoke op) ∈ log ∧ i < n ∧
        ∀ j, (j, Control.finalizeRevoke op) ∈ log → i < j → n ≤ j := by
  rw [unfinalized,List.mem_filterMap]
  constructor
  · rintro ⟨⟨i,e⟩,mem,hit⟩
    cases e <;> try contradiction
    simp only at hit
    split at hit
    · contradiction
    · rename_i missing
      cases hit
      obtain ⟨yes,lt⟩ := List.mem_filter.mp mem
      refine ⟨i,yes,by simpa using lt,?_⟩
      intro j written later
      apply Nat.le_of_not_gt
      intro early
      apply missing
      exact List.any_eq_true.mpr ⟨(j,.finalizeRevoke op),
        List.mem_filter.mpr ⟨written,by simpa using early⟩,by simp [later]⟩
  · rintro ⟨i,hit,early,missing⟩
    refine ⟨(i,.beginRevoke op),List.mem_filter.mpr ⟨hit,by simpa using early⟩,?_⟩
    have no : ¬ (before log n).any (fun f => decide (i < f.1 ∧ f.2 = .finalizeRevoke op)) = true := by
      intro found
      obtain ⟨⟨j,e⟩,mem,ok⟩ := List.any_eq_true.mp found
      obtain ⟨written,lt⟩ := List.mem_filter.mp mem
      simp only [decide_eq_true_eq] at ok
      obtain ⟨later,rfl⟩ := ok
      exact Nat.not_lt_of_ge (missing j written later) (by simpa using lt)
    exact if_neg no

theorem preciseBudget (ok : Headroom log n) (cost : i ≤ (unfinalized log n).length) :
    CanAppend n ∧ CanAppend (n+1+i) ∧ n+2+i < maxSQL := by
  have h := (beginExact _ _).mp ok
  unfold CanAppend
  omega

-- A restore decision binds the entire authoritative prefix. A collision
-- invalidates that decision even if the numeric budget would still fit.
structure BeginDecision (fs : List Batch) (n : Nat) : Prop where
  contiguous : Replay 0 fs n
  space : Headroom (events fs) n

theorem mustRescan (old : BeginDecision fs n) (more : extra ≠ []) :
    ¬ BeginDecision (fs ++ extra) n := by
  intro next
  have a := length old.contiguous
  have b := length next.contiguous
  rw [List.length_append] at b
  have : 0 < extra.length := List.length_pos_iff.mpr more
  omega

theorem groupedCount :
    let a : Op := ⟨11,.signer 1,0⟩
    let b : Op := ⟨12,.signer 1,0⟩
    let log := [(0,Control.beginRevoke a),(0,Control.beginRevoke b),
      (1,Control.finalizeRevoke a)]
    unfinalized log 1 = [a,b] ∧ unfinalized log 2 = [b] := by decide

#print axioms exclusive
#print axioms createAlone
#print axioms length
#print axioms interval
#print axioms join
#print axioms oneFrame
#print axioms noCoFrame
#print axioms distinctFinals
#print axioms catchUp
#print axioms noGap
#print axioms beginAlone
#print axioms openIff
#print axioms preciseBudget
#print axioms mustRescan
#print axioms groupedCount
end Wvn.ControlPrefix
