import ActorReplay
import FrameKeys
/- sharded WIRE-REP-05, sharded MUT-COORD-01 and sharded PROJ-06. One Repository
   and one frame of SequenceIssue entries. Show when the checked prefix can serve all entries and when the
   per-entry coordinates continue to work after appending a suffix. -/
namespace Wvn.SequenceFrame
open ActorReplay JournalFrame FrameKeys

def selector (x : Issue) := sequence x.request.actor x.name x.request.idem
def retryKey (x : Issue) := actorKey x.request

abbrev Guard (s : Ledger) (x : Issue) :=
  s.replies (retryKey x) = none ∧ s.high x.name < maxSQL-1 ∧ x.value = s.high x.name + 1

structure Ready (s : Ledger) (xs : List Issue) : Prop where
  names : (xs.map Issue.name).Nodup
  replies : (xs.map retryKey).Nodup
  checked : ∀ x ∈ xs, Guard s x

theorem extras (xs : List Issue) :
    added (xs.map selector) = xs.map (fun x => Extra.reply x.request.actor x.request.idem) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [added,List.map_cons,List.flatMap_cons] at ih ⊢
    rw [ih]
    rfl

theorem ready (old : Footprints.isolated (xs.map ActorReplay.keys) = true)
    (fixKeys : supplemental (xs.map selector) = true) (check : ∀ x ∈ xs, Guard s x) :
    Ready s xs := by
  have sep := List.pairwise_map.mp (Footprints.allPairs.mp old)
  have no : (added (xs.map selector)).Nodup := of_decide_eq_true fixKeys
  rw [extras] at no
  refine ⟨List.pairwise_map.mpr (sep.imp ?_),
    List.pairwise_map.mpr ((List.pairwise_map.mp no).imp ?_),check⟩
  · intro a b ok eq
    exact Footprints.sharedWrite (k := .repo (.seqHigh a.name))
      (by simp [ActorReplay.keys]) (by simp [ActorReplay.keys,eq]) ok
  · intro a b ne eq
    simp [retryKey,actorKey] at eq
    exact ne (by simp [eq.1,eq.2])

theorem fromSelectors (ok : Footprints.isolated (pairs (xs.map selector)) = true)
    (check : ∀ x ∈ xs, Guard s x) : Ready s xs := by
  have sep := List.pairwise_map.mp (List.pairwise_map.mp (Footprints.allPairs.mp ok))
  refine ⟨List.pairwise_map.mpr (sep.imp ?_),List.pairwise_map.mpr (sep.imp ?_),check⟩
  · intro a b ind eq
    exact Footprints.sharedWrite (k := .repo (.seqHigh a.name))
      (by simp [selector,sequence,build]) (by simp [selector,sequence,build,eq]) ind
  · intro a b ind eq
    simp [retryKey,actorKey] at eq
    exact Footprints.sharedWrite (k := .repo (.actorIdem a.request.actor a.request.idem))
      (by simp [selector,sequence,build,FrameKeys.selector])
      (by simp [selector,sequence,build,FrameKeys.selector,eq.1,eq.2]) ind

theorem perm (h : Ready s xs) (p : xs.Perm ys) : Ready s ys :=
  ⟨(p.map _).nodup h.names,(p.map _).nodup h.replies,fun x mem => h.checked x (p.mem_iff.mpr mem)⟩

def stage (s : Ledger) (x : Issue) : Ledger :=
  ⟨fun k => if k = x.name then x.value else s.high k,
   fun k => if k = retryKey x then some (x.request.digest,x.value) else s.replies k⟩

theorem tailReady (h : Ready s (x::xs)) : Ready (stage s x) xs := by
  have a := List.nodup_cons.mp h.names
  have b := List.nodup_cons.mp h.replies
  refine ⟨a.2,b.2,?_⟩
  intro y hit
  have name : y.name ≠ x.name := fun eq => a.1 (eq ▸ List.mem_map_of_mem hit)
  have reply : retryKey y ≠ retryKey x := fun eq => b.1 (eq ▸ List.mem_map_of_mem hit)
  simpa [Guard,stage,name,reply] using h.checked y (.tail _ hit)

theorem one (h : Guard s x) : applyIssue s x = some (stage s x) := if_pos h

abbrev Exact (s : Ledger) (xs : List Issue) (t : Ledger) :=
  (∀ x ∈ xs, t.high x.name = x.value ∧
    t.replies (retryKey x) = some (x.request.digest,x.value)) ∧
  (∀ n, n ∉ xs.map Issue.name → t.high n = s.high n) ∧
  (∀ k, k ∉ xs.map retryKey → t.replies k = s.replies k)

theorem commit (ok : Ready s xs) : ∃ t, fold s xs = some t ∧ Exact s xs t := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl,by simp [Exact]⟩
  | cons x xs ih =>
    obtain ⟨t,run,holds,noName,noReply⟩ := ih (tailReady ok)
    refine ⟨t,by rw [fold,one (ok.checked x (.head _))]; exact run,?_,?_,?_⟩
    · intro y hit
      rcases List.mem_cons.mp hit with rfl|later
      · rw [noName _ (List.nodup_cons.mp ok.names).1,noReply _ (List.nodup_cons.mp ok.replies).1]
        simp [stage]
      · exact holds y later
    · intro n outside
      simp only [List.map_cons,List.mem_cons,not_or] at outside
      rw [noName _ outside.2]
      simp [stage,outside.1]
    · intro k outside
      simp only [List.map_cons,List.mem_cons,not_or] at outside
      rw [noReply _ outside.2]
      simp [stage,outside.1]

theorem sameState (a : Exact s xs t) (b : Exact s ys u) (p : xs.Perm ys) : t = u := by
  have high : t.high = u.high := by
    funext k
    by_cases hit : k ∈ xs.map Issue.name
    · obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
      exact (a.1 x mem).1.trans (b.1 x (p.mem_iff.mp mem)).1.symm
    · exact (a.2.1 k hit).trans (b.2.1 k (fun h => hit ((p.map _).mem_iff.mpr h))).symm
  have reply : t.replies = u.replies := by
    funext k
    by_cases hit : k ∈ xs.map retryKey
    · obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
      exact (a.1 x mem).2.trans (b.1 x (p.mem_iff.mp mem)).2.symm
    · exact (a.2.2 k hit).trans (b.2.2 k (fun h => hit ((p.map _).mem_iff.mpr h))).symm
  cases t; cases u; simp_all

theorem serializable (ok : Ready s xs) (p : xs.Perm ys) :
    ∃ t, fold s xs = some t ∧ fold s ys = some t ∧
    ∀ x ∈ xs, lookup t x.request = .replay x.value := by
  obtain ⟨t,a,left⟩ := commit ok
  obtain ⟨u,b,right⟩ := commit (perm ok p)
  rw [← sameState left right p] at b
  exact ⟨t,a,b,fun _ hit => (sameReply a hit).1⟩

-- Use the index in the original frame. Projections may later discard
-- rows, but must never renumber the entries that survive filtering.
abbrev Log := List (List (Option Issue))
def atPosition (log : Log) (n i : Nat) := (log[n]?).bind fun row => (row[i]?).join

theorem append (before after : Log) (row : List (Option Issue)) :
    atPosition (before ++ row :: after) before.length i = (row[i]?).join := by
  simp [atPosition]

theorem distinct (left : atPosition log n i = some x) (right : atPosition log m j = some y)
    (diff : x ≠ y) : (n,i) ≠ (m,j) := by
  intro eq
  cases eq
  exact diff (Option.some.inj (left.symm.trans right))

theorem prefixSurvives (prior : atPosition log n i = some x) :
    atPosition (log ++ suffix) n i = some x := by
  obtain ⟨xs,get,_⟩ := Option.bind_eq_some_iff.mp prior
  obtain ⟨index,_⟩ := List.getElem?_eq_some_iff.mp get
  simpa only [atPosition,List.getElem?_append_left index] using prior

theorem twoOutputs :
    atPosition [[some ActorReplay.first,none,some other]] 0 0 = some ActorReplay.first ∧
    atPosition [[some ActorReplay.first,none,some other]] 0 1 = none ∧
    atPosition [[some ActorReplay.first,none,some other]] 0 2 = some other := by decide

#print axioms extras
#print axioms ready
#print axioms fromSelectors
#print axioms perm
#print axioms tailReady
#print axioms one
#print axioms commit
#print axioms sameState
#print axioms serializable
#print axioms append
#print axioms distinct
#print axioms prefixSurvives
#print axioms twoOutputs
end Wvn.SequenceFrame
