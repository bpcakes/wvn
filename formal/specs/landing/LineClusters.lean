import LineEdits

/- PS-MUT-LAND-01. The two-pointer merge preserves each side's edit
   order. Adjacent spans form one connected component even when a span
   is an empty insertion or an edit on one side bridges several others. -/
namespace Wvn.LineClusters
open LineEdits (Edit replay)
open MatchingBlock (Lines File)

abbrev Item := Bool × Edit

def scan (a b : List Edit) : List Item :=
  (a.map (fun x => (false,x))).merge (b.map (fun y => (true,y)))
    (fun p q => decide (p.2.start ≤ q.2.start))

structure Group where
  start : Nat
  stop : Nat
  rev : List Item

def single (x : Item) : Group := ⟨x.2.start,x.2.stop,[x]⟩
def widen (g : Group) (x : Item) : Group := ⟨g.start,max g.stop x.2.stop,x::g.rev⟩

def collect : Group → List Item → List Group
  | g,[] => [g]
  | g,x::xs =>
    if g.stop < x.2.start then g :: collect (single x) xs
    else collect (widen g x) xs

def clusters : List Item → List Group
  | [] => []
  | x::xs => collect (single x) xs

def entries (g : Group) := g.rev.reverse
def side (g : Group) (s : Bool) :=
  (entries g).filterMap fun (k,e) => if k = s then some e else none

def slice (base : File) (g : Group) (s : Bool) :=
  replay (base.extract g.start g.stop).toList g.start (side g s)

def resolve (base : File) (g : Group) : Option Lines :=
  if (side g false).isEmpty then some (slice base g true)
  else if (side g true).isEmpty then some (slice base g false)
  else if slice base g false = slice base g true then some (slice base g false)
  else none

theorem consumed (g : Group) (xs : List Item) :
    (collect g xs).flatMap entries = entries g ++ xs := by
  induction xs generalizing g with
  | nil => simp [collect]
  | cons x xs ih =>
    rw [collect]; split <;> simp [ih,entries,single,widen,List.append_assoc]

theorem complete (xs : List Item) : (clusters xs).flatMap entries = xs := by
  cases xs with
  | nil => rfl
  | cons x xs => simp only [clusters,consumed]; rfl

theorem editsPresent (a b : List Edit) (s : Bool) (e : Edit) :
    (s,e) ∈ (clusters (scan a b)).flatMap entries ↔ e ∈ (if s then b else a) := by
  cases s <;> simp [complete,scan,List.mem_merge]

theorem first (h : collect g xs = head::rest) :
    head.start = g.start ∧ g.stop ≤ head.stop := by
  induction xs generalizing g with
  | nil => simp [collect] at h; simp [h]
  | cons x xs ih =>
    rw [collect] at h
    split at h
    · obtain ⟨rfl,_⟩ := List.cons.inj h
      simp
    · obtain ⟨start,stop⟩ := ih h
      exact ⟨start,Nat.le_trans (Nat.le_max_left _ _) stop⟩

def Separated : List Group → Prop
  | [] | [_] => True
  | g::h::gs => g.stop < h.start ∧ Separated (h::gs)

theorem separator (g : Group) (xs : List Item) : Separated (collect g xs) := by
  induction xs generalizing g with
  | nil => trivial
  | cons x xs ih =>
    rw [collect]
    split
    · rename_i gap
      have tail := ih (single x)
      cases eq : collect (single x) xs with
      | nil => trivial
      | cons h hs =>
        rw [eq] at tail
        exact ⟨by rw [(first eq).1]; exact gap,tail⟩
    · exact ih _

theorem separated (xs : List Item) : Separated (clusters xs) := by
  cases xs
  · trivial
  · exact separator _ _

theorem agreement (ok : resolve base g = some out) :
    ∀ s, side g s ≠ [] → slice base g s = out := by
  intro s h
  cases s <;> simp [resolve,h] at ok <;> split at ok <;> simp_all

theorem reject (l : side g false ≠ []) (r : side g true ≠ [])
    (diff : slice base g false ≠ slice base g true) : resolve base g = none := by
  simp [resolve,l,r,diff]

#print axioms consumed
#print axioms complete
#print axioms editsPresent
#print axioms first
#print axioms separator
#print axioms separated
#print axioms agreement
#print axioms reject

end Wvn.LineClusters
