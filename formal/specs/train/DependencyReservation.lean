import GroupReservation

/- PS-MUT-00, PS-WIRE-LOG-05. Checking an admission can read an ancestor
   further up the branch than the direct parent. Collect the bounded
   lookup path, including the first absent row. Keep this proposed read
   set separate from the published selectors and the signed examples. -/
namespace Wvn.DependencyReservation
open QueueDependencies QueueProjection QueueAuthority QueueCut
open FrameIndependence
open GroupReservation (afterExit)

def visits (next : Parent) : Nat → Option String → List String
  | _, none | 0, _ => []
  | k+1, some c => c :: visits next k (next c)

theorem bounded : (visits f n p).length ≤ n := by
  induction n generalizing p with
  | zero => cases p <;> simp [visits]
  | succ n ih =>
    cases p with
    | none => simp [visits]
    | some c => simpa [visits] using ih (p := f c)

theorem sameWalk (h : ∀ c ∈ visits f n p, f c = g c) :
    walk f n p = walk g n p := by
  induction n generalizing p with
  | zero => cases p <;> rfl
  | succ n ih =>
    cases p with
    | none => rfl
    | some c =>
      have here := h c (by simp [visits])
      have tail := ih (p := f c) (fun d hd => h d (by simp [visits,hd]))
      simp only [walk]
      rw [tail,here]

def above (s : State) (x : Row) : Parent := fun c => (entry s x c).bind Row.parent
def visible (s : State) (x : Row) (c : String) : Bool :=
  (entry s x c).isSome || QueueLanding.landed s.past x.repo x.branch c

def ancestors (s : State) (x : Row) := visits (above s x) 64 x.parent

def reserve (s : State) (x : Row) : Access :=
  let uses := (WorkAccess.enqueue x.repo x.branch x.change x.parent).uses
  {uses with reads := uses.reads ++ (ancestors s x).map (Key.repoChange x.repo)}

theorem protectedRead (mem : c ∈ ancestors s x) :
    Key.repoChange x.repo c ∈ (reserve s x).reads := by
  exact List.mem_append_right _ (List.mem_map_of_mem mem)

theorem stable (rows : ∀ c ∈ ancestors s x, entry s x c = entry t x c)
    (earlier : s.past = t.past) : parentGuard s x = parentGuard t x := by
  have same := sameWalk (f := above s x) (g := above t x) (n := 64) (p := x.parent)
    (fun c m => by simp [above,rows c m])
  have direct : x.parent.all (visible s x) = x.parent.all (visible t x) := by
    cases arg : x.parent with
    | none => rfl
    | some c =>
      have m : c ∈ ancestors s x := by simp [ancestors,arg,visits]
      simp [visible,rows c m,earlier]
  change ok (above s x) (visible s x) x.change x.parent =
    ok (above t x) (visible t x) x.change x.parent
  simp only [ok,direct,same]

theorem sameEntry {x : Row} {e : Exit} (apart : x.repo ≠ e.repo ∨ c ≠ e.change) :
    (afterExit q e).find? (fun y => same y x.repo x.branch c) =
    q.find? (fun y => same y x.repo x.branch c) := by
  induction q with
  | nil => rfl
  | cons y ys ih =>
    by_cases hit : targets y e = true
    · have off : same y x.repo x.branch c = false := by
        simp [targets] at hit
        apply Bool.eq_false_iff.mpr
        intro h
        simp [same] at h
        exact apart.elim (fun h' => h' (h.1.1.symm.trans hit.1.1))
          (fun h' => h' (h.2.symm.trans hit.1.2))
      cases adv : e.advanced with
      | none =>
        simp [afterExit,List.find?_cons,transform,hit,adv,off] at ih ⊢
        exact ih
      | some rev =>
        have skip : same {y with expected := rev} x.repo x.branch c = false := off
        simp [afterExit,List.find?_cons,transform,hit,adv,off,skip] at ih ⊢
        exact ih
    · simp [afterExit,List.find?_cons,transform,hit] at ih ⊢
      rw [ih]

def changed (s : State) (e : Exit) : State := {s with live := afterExit s.live e}

theorem editStable (w : Key.repoChange e.repo e.change ∈ use.writes)
    (ok : avoids use (reserve s x) = true) :
    parentGuard s x = parentGuard (changed s e) x := by
  refine stable (s := s) (t := changed s e) ?_ rfl
  intro c m
  unfold entry
  symm
  apply sameEntry
  by_cases r : x.repo = e.repo
  · right
    intro he
    have read := protectedRead m
    rw [r,he] at read
    exact exclude ok w (Or.inl read)
  · exact Or.inl r

def exampleRow (c : String) (n : Nat) (parent : String) : Row :=
  ⟨"payroll","main",c,n,GroupReservation.d,some parent,none⟩

def prev : State := ⟨[],[exampleRow "B" 2 "X",exampleRow "C" 3 "B"],[]⟩
def clear : Exit := ⟨"payroll",none,"B",.clear,false,none,none⟩
def x := exampleRow "X" 4 "C"
def proposal := (WorkAccess.enqueue "payroll" "main" "X" (some "C")).uses
def removal := (WorkAccess.edited {} "payroll" "B" [.repoApproval "payroll" "B"]).uses

theorem selectors :
    admit [proposal,removal] = false ∧ admit [removal,proposal] = false := by decide

theorem mismatch :
    ancestors prev x = ["C","B","X"] ∧ parentGuard prev x = false ∧
    ancestors (changed prev clear) x = ["C","B"] ∧
    parentGuard (changed prev clear) x = true := by decide

theorem repaired :
    admit [reserve prev x,removal] = false ∧ admit [removal,reserve prev x] = false := by decide

#print axioms bounded
#print axioms sameWalk
#print axioms protectedRead
#print axioms stable
#print axioms sameEntry
#print axioms editStable
#print axioms selectors
#print axioms mismatch
#print axioms repaired

end Wvn.DependencyReservation
