import DependencyReservation

/- PS-MUT-00. Enqueue writes RepoQueueSeq. Every other queue edit and
   landing reads the same key at the frozen pre-frame cut. Reads share this
   key unless a sibling writes it. The global group-consumption check remains separate. -/
namespace Wvn.QueueAdmissionFence
open QueueProjection QueueCut QueueLanding
open FrameIndependence (Access Key avoids exclude)

def issuer (x : Row) : Access := (WorkAccess.enqueue x.repo x.branch x.change x.parent).uses

-- Collect just the queue sequence keys of the other entries of the frame.
def siblings (b : Block) : Access :=
  ⟨b.exits.map (fun e => Key.repoQueueSeq e.repo) ++
      b.landed.map (fun p => Key.repoQueueSeq p.repo),
    b.fresh.map (fun x => Key.repoQueueSeq x.repo)⟩

def claimed (s : State) (b : Block) :=
  (b.landed.map (mark s.live)).filterMap Past.spent

def compatible (x : Row) (s : State) (b : Block) :=
  avoids (issuer x) (siblings b) &&
    (binding x).all (fun id => !(claimed s b).contains id)

theorem reserved (safe : avoids (issuer x) (siblings b) = true) :
    scope x.repo b = ⟨[],[],[]⟩ := by
  have wr : Key.repoQueueSeq x.repo ∈ (issuer x).writes := by
    simp [issuer,WorkAccess.enqueue,SlotAuthority.plain]
  have noExit : b.exits.filter (fun e => e.repo == x.repo) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e mem eq
    apply exclude safe wr
    left
    simp only [siblings,← beq_iff_eq.mp eq]
    exact List.mem_append_left _ (List.mem_map_of_mem mem)
  have noJoin : localRows x.repo b.fresh = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y mem eq
    apply exclude safe wr
    right
    simp only [siblings,← beq_iff_eq.mp eq]
    exact List.mem_map_of_mem mem
  have noLand : visible x.repo b.landed = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p mem eq
    apply exclude safe wr
    left
    simp only [siblings,← beq_iff_eq.mp eq]
    exact List.mem_append_right _ (List.mem_map_of_mem mem)
  simp [scope,noExit,noJoin,noLand]

theorem sameView (safe : avoids (issuer x) (siblings b) = true) :
    view x.repo (apply s b) = view x.repo s := by
  rw [← step,reserved safe]
  have same : QueueFrame.advance ⟨[],[],[]⟩ = some := rfl
  simp [QueueCut.filtered,apply,same]

theorem localEntry : entry (view x.repo s) x c = entry s x c := by
  simp only [entry,view,localRows,List.find?_filter]
  congr 1
  funext y
  apply Bool.eq_iff_iff.mpr
  simp [same, and_assoc]

theorem localParents : parentGuard (view x.repo s) x = parentGuard s x := by
  simp only [parentGuard,localEntry]
  simp [QueueLanding.landed,view,prior,List.any_filter,Bool.and_assoc]

def test (s : State) (x : Row) (global : List String) : Bool :=
  decide (x.number = history x.repo s + 1 ∧ x.number < LogBounds.M) &&
    !s.live.any (fun y => y.repo == x.repo && y.change == x.change) &&
    parentGuard s x && available global s.live x

theorem localTest : test (view x.repo s) x (spent s) = fresh s x := by
  have seen : history x.repo (view x.repo s) = history x.repo s := by
    simp [history,view,localRows,List.filter_filter]
  have active : available (spent s) (view x.repo s).live x = available (spent s) s.live x := by
    simp [view,available,QueueProjection.localTest]
  simp only [test,seen,active,localParents,fresh]
  simp [view,localRows,List.any_filter]

theorem sameSpent (ok : compatible x s b = true) (group : binding x = some g) :
    (spent (apply s b)).contains g = (spent s).contains g := by
  have h : (claimed s b).contains g = false := by simpa [group] using (Bool.and_eq_true_iff.mp ok).2
  unfold claimed at h
  simp only [spent,apply,List.filterMap_append,List.contains_append,h,Bool.or_false]

-- Admission sees identical allocation, occupancy, parent eligibility,
-- cycle/depth checks and group availability, even if the answer is no.
theorem stable (ok : compatible x s b = true) :
    fresh (apply s b) x = fresh s x := by
  rw [← localTest,← localTest (s := s),sameView (Bool.and_eq_true_iff.mp ok).1]
  cases h : binding x with
  | none => simp [test,available,h]
  | some g => simp only [test,available,h,Option.all_some,sameSpent ok h]

-- Shared reads do not serialize unrelated edits. The existing epoch
-- fence still applies in either direction.
def watch (r : String) (a : Access) : Access := {a with reads := Key.repoQueueSeq r :: a.reads}

theorem conflicts :
    FrameIndependence.independent (issuer x) (watch x.repo a) = false ∧
    FrameIndependence.independent (watch x.repo a) (issuer x) = false := by
  have locked : FrameIndependence.independent (issuer x) (watch x.repo a) = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    apply exclude (Bool.and_eq_true_iff.mp ok).1
      (k := Key.repoQueueSeq x.repo) (by simp [issuer,WorkAccess.enqueue,SlotAuthority.plain])
    exact Or.inl (by simp [watch])
  exact ⟨locked,Bool.eq_false_iff.mpr fun ok =>
    Bool.false_ne_true (locked.symm.trans (FrameIndependence.symm ok))⟩

theorem additionalRead (safe : avoids a b = true)
    (epoch : Key.epochFenceAll ∉ a.writes)
    (seq : Key.repoQueueSeq r ∉ a.writes) :
    avoids (watch s a) (watch r b) = true := by
  apply FrameIndependence.avoidsIff.mpr
  intro key w y m
  have write : key ∈ a.writes := w
  simp only [watch,List.cons_append,List.mem_cons] at m
  rcases m with h|m
  · subst y
    have ne : key ≠ Key.epochFenceAll := by rintro rfl; exact epoch write
    have nd : key ≠ Key.repoQueueSeq r := by rintro rfl; exact seq write
    exact ⟨ne,by simp,nd,by cases key <;> simp [FrameIndependence.scanOverlap]⟩
  · exact FrameIndependence.avoidsIff.mp safe key write y m

theorem shared (safe : FrameIndependence.independent a b = true)
    (leftEpoch : Key.epochFenceAll ∉ a.writes)
    (rightEpoch : Key.epochFenceAll ∉ b.writes)
    (leftSeq : Key.repoQueueSeq r ∉ a.writes)
    (rightSeq : Key.repoQueueSeq s ∉ b.writes) :
    FrameIndependence.independent (watch s a) (watch r b) = true := by
  have pair := Bool.and_eq_true_iff.mp safe
  exact Bool.and_eq_true_iff.mpr ⟨additionalRead pair.1 leftEpoch leftSeq,
    additionalRead pair.2 rightEpoch rightSeq⟩

theorem separate (e : QueueAuthority.Exit) (other : x.repo ≠ e.repo) :
    compatible x s ⟨[e],[],[]⟩ = true := by
  cases h : binding x <;>
    simp [compatible,h,claimed,FrameIndependence.avoids,FrameIndependence.overlaps,
      FrameIndependence.scanOverlap,issuer,siblings,WorkAccess.enqueue,SlotAuthority.plain,other]

theorem consumed (incoming : binding x = some g) (land : g ∈ claimed s b) :
    compatible x s b = false := by simp [compatible,incoming,land]

-- Frame projection preserves the preflight across a sequence of
-- consecutive blocks. Each block is checked against its own cut.
def clearPath (x : Row) (s : State) : List Block → Bool
  | [] => true
  | b::bs => compatible x s b && clearPath x (apply s b) bs

theorem path (safe : clearPath x s bs = true) :
    fresh (bs.foldl apply s) x = fresh s x := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    have ok := Bool.and_eq_true_iff.mp safe
    exact (ih ok.2).trans (stable ok.1)

theorem oneRepo {rows : List Row} (unique : (rows.map Row.repo).Nodup)
    (a : y ∈ rows) (b : x ∈ rows) (id : y.repo = x.repo) : y = x := by
  induction rows with
  | nil => simp at a
  | cons z zs ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp a with rfl|aa
    · rcases List.mem_cons.mp b with rfl|b
      · rfl
      · exact False.elim (unique.1 (id.symm ▸ List.mem_map_of_mem b))
    · rcases List.mem_cons.mp b with rfl|b
      · exact False.elim (unique.1 (id ▸ List.mem_map_of_mem aa))
      · exact ih unique.2 aa b

-- Project any subcollection of siblings, in any slot order. No
-- assumption about the stability of the dependency walk is needed.
theorem projected (ok : guardAt h s b = true) (m : x ∈ b.fresh)
    (earlier : Block) (ex : ∀ e ∈ earlier.exits, e ∈ b.exits)
    (ad : ∀ y ∈ earlier.fresh, y ∈ b.fresh ∧ y ≠ x)
    (win : ∀ p ∈ earlier.landed, p ∈ b.landed) :
    compatible x s earlier = true := by
  simp only [guardAt,Bool.and_eq_true,free,decide_eq_true_eq] at ok
  have uniq := ok.1.1.1.1
  obtain ⟨room,unused⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp ok.2.2 x m)
  simp [vacant] at room
  have a : ∀ y ∈ earlier.fresh, y.repo ≠ x.repo := by
    intro y mem eq
    obtain ⟨n,diff⟩ := ad y mem
    exact diff (oneRepo uniq n m eq)
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · have no : ∀ y ∈ (siblings earlier).reads ++ (siblings earlier).writes,
        ∃ r, y = Key.repoQueueSeq r ∧ r ≠ x.repo := by
      simp only [siblings,List.mem_append,List.mem_map]
      rintro _ ((⟨e,em,rfl⟩|⟨p,pm,rfl⟩)|⟨y,ym,rfl⟩)
      · exact ⟨_,rfl,room.1 _ (ex _ em)⟩
      · exact ⟨_,rfl,room.2 _ (win _ pm)⟩
      · exact ⟨_,rfl,a _ ym⟩
    apply FrameIndependence.avoidsIff.mpr
    intro k ks y ys
    obtain ⟨r,rfl,ne⟩ := no _ ys
    simp [issuer,WorkAccess.enqueue,SlotAuthority.plain] at ks
    rcases ks with rfl|rfl|rfl <;> simp [FrameIndependence.scanOverlap,Ne.symm ne]
  · cases hg : binding x with
    | none => rfl
    | some g =>
      simp [claimed,hg] at unused ⊢
      intro p pm
      exact unused p (win p pm)

theorem anyOrder (ok : guardAt h s b = true) (m : x ∈ b.fresh)
    (earlier : Block) (ex : ∀ e ∈ earlier.exits, e ∈ b.exits)
    (ad : ∀ y ∈ earlier.fresh, y ∈ b.fresh ∧ y ≠ x)
    (win : ∀ p ∈ earlier.landed, p ∈ b.landed) :
    fresh (apply s earlier) x = true := by
  rw [stable (projected ok m earlier ex ad win)]
  simp only [guardAt,Bool.and_eq_true] at ok
  exact List.all_eq_true.mp ok.1.2 x m

#print axioms oneRepo
#print axioms projected
#print axioms anyOrder

theorem membership :
    compatible GroupReservation.incoming ⟨[],[],[]⟩ ⟨[GroupReservation.leave],[],[]⟩ = false := by decide

theorem dependency :
    compatible DependencyReservation.x DependencyReservation.prev
      ⟨[DependencyReservation.clear],[],[]⟩ = false := by decide

#print axioms reserved
#print axioms sameView
#print axioms localEntry
#print axioms localParents
#print axioms localTest
#print axioms sameSpent
#print axioms stable
#print axioms conflicts
#print axioms additionalRead
#print axioms shared
#print axioms separate
#print axioms consumed
#print axioms path
#print axioms membership
#print axioms dependency
end Wvn.QueueAdmissionFence
