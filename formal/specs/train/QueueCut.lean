import QueueFrame

/- PS-PROJ-06/08. The effect of every accepted frame projects onto
   local admissions, active rows, and local landings including their
   spent group IDs. Full admission additionally needs global facts.
   The pre-frame admission check separates every local edit from a new
   Enqueue and forbids consuming the same group anywhere in that frame. -/
namespace Wvn.QueueCut
open QueueProjection QueueCohort
open QueueLanding (Past mark prior visible)
open EntryMerkle (Hash)
export QueueFrame (Block scope)

structure State where
  seen : List Row
  live : List Row
  past : List Past
  deriving DecidableEq

def view (r : String) (s : State) : State :=
  ⟨localRows r s.seen,localRows r s.live,prior r s.past⟩

def history (r : String) (s : State) :=
  QueueAllocation.high ((localRows r s.seen).map Row.number)

def spent (s : State) := s.past.filterMap Past.spent

def apply (s : State) (b : Block) : State :=
  ⟨s.seen ++ b.fresh, (s.live.filterMap (QueueFrame.advance b)) ++ b.fresh,
    s.past ++ b.landed.map (mark s.live)⟩

def filtered := apply

def entry (s : State) (x : Row) (c : String) :=
  s.live.find? (fun y => same y x.repo x.branch c)

def parentGuard (s : State) (x : Row) :=
  QueueDependencies.ok (fun c => (entry s x c).bind Row.parent)
    (fun c => (entry s x c).isSome || QueueLanding.landed s.past x.repo x.branch c)
    x.change x.parent

def fresh (s : State) (x : Row) :=
  decide (x.number = history x.repo s + 1 ∧ x.number < LogBounds.M) &&
    !s.live.any (fun y => y.repo == x.repo && y.change == x.change) &&
    parentGuard s x && available (spent s) s.live x

def free (b : Block) :=
  let slots := b.fresh.map (fun x => (x.repo,x.change)) ++
    b.exits.map (fun e => (e.repo,e.change)) ++ b.landed.map (fun y => (y.repo,y.change))
  decide ((b.fresh.map Row.repo).Nodup ∧ slots.Nodup)

def vacant (b : Block) (r : String) :=
  b.exits.all (fun e => e.repo != r) && b.landed.all (fun p => p.repo != r)

def fenced (s : State) (b : Block) :=
  let used := (b.landed.map (mark s.live)).filterMap Past.spent
  b.fresh.all fun x => vacant b x.repo && (binding x).all (fun id => !used.contains id)

def guardAt (h : Hash) (s : State) (b : Block) :=
  free b && b.exits.all (QueueAuthority.permits s.live) &&
    b.fresh.all (fresh s) && (QueueLanding.full h s.past s.live b.landed && fenced s b)

def replay (h : Hash) (s : State) : List Block → Option State
  | [] => some s
  | b::bs => do
    guard (guardAt h s b)
    replay h (apply s b) bs

theorem admission (ok : guardAt h s b = true) (m : x ∈ b.fresh) :
    x.number = history x.repo s + 1 ∧ x.number < LogBounds.M ∧
    parentGuard s x = true ∧ available (spent s) s.live x = true ∧
    x ∈ (apply s b).live ∧ x ∈ (apply s b).seen := by
  simp only [guardAt,Bool.and_eq_true] at ok
  have yes := List.all_eq_true.mp ok.1.2 x m
  simp only [fresh,Bool.and_eq_true,decide_eq_true_eq] at yes
  exact ⟨yes.1.1.1.1,yes.1.1.1.2,yes.1.2,yes.2,
    List.mem_append_right _ m,List.mem_append_right _ m⟩

theorem consumption (m : p ∈ b.landed) (found : linked s.live p = some g) :
    g.id ∈ spent (apply s b) := by
  apply List.mem_filterMap.mpr
  exact ⟨mark s.live p,List.mem_append_right _ (List.mem_map_of_mem m),by simp [mark,found]⟩

theorem persistent (m : g ∈ spent s) : g ∈ spent (apply s b) := by
  simp only [spent,apply,List.filterMap_append]
  exact List.mem_append_left _ m

theorem noReuse (m : g ∈ spent s) (again : x ∈ b.fresh) (sameId : binding x = some g) :
    guardAt h s b = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => (unspent (admission ok again).2.2.2.1 sameId).1 m

theorem marked :
    (visible r ps).map (mark (localRows r q)) = prior r (ps.map (mark q)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p.repo = r
    · simp only [visible,prior] at ih
      change ((p::ps).filter _).map _ = _
      rw [List.filter_cons_of_pos (by simp [h]),List.map_cons,QueueLanding.localMark h,ih]
      simp [prior,mark,h]
    · simp only [visible,prior] at ih
      simp [visible,prior,h,mark] at ih ⊢
      exact ih

theorem step :
    filtered (view r s) (scope r b) = view r (apply s b) := by
  simp only [filtered,apply,view,QueueFrame.localResult]
  have append (a b : List Row) :
      localRows r (a ++ b) = localRows r a ++ localRows r b := List.filter_append _ _
  have events (a b : List Past) :
      prior r (a ++ b) = prior r a ++ prior r b := List.filter_append _ _
  simp only [scope,append,events,marked]

theorem prefixes {blocks : List Block} :
    (blocks.map (scope r)).foldl filtered (view r s) = view r (blocks.foldl apply s) := by
  induction blocks generalizing s with
  | nil => rfl
  | cons b bs ih => simp only [List.foldl_cons,List.map_cons,step,ih]

theorem resumed {pre rest : List Block} :
    (rest.map (scope r)).foldl filtered (view r (pre.foldl apply s)) =
      view r ((pre ++ rest).foldl apply s) := by
  rw [List.foldl_append,prefixes]

theorem allocator {bs : List Block} :
    history r ((bs.map (scope r)).foldl filtered (view r s)) =
      history r (bs.foldl apply s) := by
  rw [prefixes]
  simp [history,view,localRows,List.filter_filter]

theorem accepted (ok : replay h s bs = some t) : bs.foldl apply s = t := by
  induction bs generalizing s with
  | nil => exact Option.some.inj ok
  | cons b bs ih =>
    simp [replay,guard,Option.bind_eq_some_iff] at ok
    exact ih ok.2

theorem observation (ok : replay h s bs = some t) :
    (bs.map (scope r)).foldl filtered (view r s) = view r t := by
  rw [prefixes,accepted ok]

#print axioms admission
#print axioms consumption
#print axioms persistent
#print axioms noReuse
#print axioms marked
#print axioms step
#print axioms prefixes
#print axioms resumed
#print axioms allocator
#print axioms accepted
#print axioms observation
end Wvn.QueueCut
