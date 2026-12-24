import RetentionSafety
/- §3.1. Zero-copy cut. A booked Pack list does not determine the contents
   of a database. The body identity stands for the verified full SQLite
   snapshot, including metadata outside the storage projection. -/
namespace Wvn.Snapshot
open Store Retention

variable {M P : Type} {edge : M → M → Prop} {inside : P → M → Prop}
variable {s u : World M P} {l m : List (Entry M P)} {e : Entry M P}
variable {t v : Nat}

def book (s : World M P) :=
  {s with protectedKey := fun p => s.protectedKey p ∨ s.idx.active p}

theorem reservation (s : World M P) : Step edge inside s (book s) := by
  refine .normal (.hold _) ?_ (fun _ h => .inl h)
  intro p
  by_cases active : s.idx.active p
  · simpa [book,key,active] using (Physical.Move.pin (c := key s p) active)
  · simpa [book,key,active] using (Physical.Move.hold (key s p))

-- Booking lasts at least through the active-only cut. Successful
-- validation requires extensional equality with the reserved Pack list.
inductive BeforeCut (edge : M → M → Prop) (inside : P → M → Prop)
    (source : World M P) : World M P → Prop where
  | start : BeforeCut edge inside source (book source)
  | step {a b : World M P} (prior : BeforeCut edge inside source a)
      (move : Step edge inside a b) (keep : ∀ p, source.idx.active p → b.protectedKey p) :
      BeforeCut edge inside source b

theorem protectedCut (h : History edge inside s) (delay : BeforeCut edge inside s u) :
    History edge inside u ∧ ∀ p, s.idx.active p → u.protectedKey p ∧ u.bytes p ∧ ¬ u.deleting p := by
  have inv : History edge inside u ∧ ∀ p, s.idx.active p → u.protectedKey p := by
    induction delay with
    | start => exact ⟨.next h (reservation _),fun _ h => .inr h⟩
    | step _ move keep ih => exact ⟨.next ih.1 move,keep⟩
  refine ⟨inv.1,?_⟩
  intro p active
  have ok := (allHistories inv.1).physical p
  have entitled : Physical.entitled (key u p) := .inr (.inl (.inl (inv.2 p active)))
  exact ⟨inv.2 p active,ok.durable entitled,ok.excluded entitled⟩

-- Convert protection of the reserved list into provisional retention
-- of the actual cut. This step grants no authority to acknowledge it.
def enroll (u : World M P) (l : List (Entry M P)) (e : Entry M P) (t : Nat) :=
  {u with retained := protects (e :: l) t}

structure Matching (s u : World M P) (e : Entry M P) : Prop where
  packs : u.idx.active = s.idx.active
  actual : e.image = snapshot u

theorem register (prior : History edge inside s) (delay : BeforeCut edge inside s u)
    (matchCut : Matching s u e) (registry : u.retained = protects l t)
    (future : t < e.deadline) (fresh : ∀ a, a ∈ l → a.id ≠ e.id) :
    History edge inside (enroll u l e t) ∧ LiveEntry (e :: l) t e ∧
    Edit l t (e :: l) t := by
  obtain ⟨cut,protectedList⟩ := protectedCut prior delay
  have classify : ∀ i, protects (e :: l) t i → u.retained i ∨ i = snapshot u := by
    rintro i ⟨a,member,eq,valid⟩
    rcases List.mem_cons.mp member with rfl | old
    · exact .inr (eq.symm.trans matchCut.actual)
    · rw [registry]
      exact .inl ⟨a,old,eq,valid⟩
  refine ⟨.next cut (.normal (.hold _) ?_ classify),⟨.head _,future,?_⟩,.append _ _ _ fresh future⟩
  · intro p
    have same : (key (enroll u l e t) p).held = (key u p).held := by
      apply propext
      constructor
      · rintro (other | ⟨i,kept,listed⟩)
        · exact .inl other
        rcases classify i kept with old | eq
        · exact .inr ⟨i,old,listed⟩
        · subst i
          have active : u.idx.active p := listed
          rw [matchCut.packs] at active
          exact .inl (protectedList _ active).1
      · rintro (other | ⟨i,kept,listed⟩)
        · exact .inl other
        rw [registry] at kept
        obtain ⟨a,mem,eq,valid⟩ := kept
        exact .inr ⟨i,⟨a,.tail _ mem,eq,valid⟩,listed⟩
    have eq : key (enroll u l e t) p = key u p := by
      simp only [key,enroll] at same ⊢
      rw [same]
    rw [eq]
    exact .hold _
  · intro a mem same
    exact (List.mem_cons.mp mem).resolve_right (fun old => fresh _ old same)

-- Verified database and manifest records from the two immutable uploads.
-- The exact cut and its verified body identity are bound on both sides.
structure Uploads (M P : Type) where
  database : Nat → Option (Nat × Image M P)
  manifest : Nat → Option (Nat × Entry M P)

structure Sealed (objects : Uploads M P) (l : List (Entry M P)) (t : Nat)
    (e : Entry M P) (body : Nat) : Prop where
  live : LiveEntry l t e
  db : objects.database e.id = some (body,e.image)
  manifest : objects.manifest e.id = some (body,e)

variable {objects : Uploads M P} {body : Nat}

theorem both (ack : Sealed objects l t e body) :
    objects.database e.id ≠ none ∧ objects.manifest e.id ≠ none ∧ t < e.deadline := by
  simp [ack.db,ack.manifest,ack.live.timely]

theorem exactBinding (ack : Sealed objects l t e body) {other : Entry M P} {b : Nat}
    (found : objects.manifest e.id = some (b,other)) :
    b = body ∧ other = e ∧ objects.database e.id = some (b,other.image) := by
  have eq := Option.some.inj (found.symm.trans ack.manifest)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨rfl,rfl,ack.db⟩

theorem retainIdentity (start : LiveEntry l t e)
    (trace : Future edge inside s l t u m v) (alive : v < e.deadline) :
    LiveEntry m v e := by
  induction trace with
  | initial => exact start
  | next _ edit _ _ ih =>
    obtain ⟨monotone,persist⟩ := keepValid edit
    have old := ih (Nat.lt_of_le_of_lt monotone alive)
    refine ⟨persist e old.recorded alive,alive,?_⟩
    cases edit with
    | keep => exact old.unique
    | append item unused _ =>
      intro a hit same
      rcases List.mem_cons.mp hit with rfl | prev
      · exact False.elim (unused e old.recorded same.symm)
      · exact old.unique a prev same
    | sweep => exact fun a hit => old.unique a (List.mem_filter.mp hit).1

-- Any number of catalog steps, sweeps and other backup enrollments can
-- interleave with these uploads. Test time again when acknowledging.
theorem acknowledge (prior : History edge inside s) (delay : BeforeCut edge inside s u)
    (matchCut : Matching s u e) (registry : u.retained = protects l t)
    (future : t < e.deadline) (fresh : ∀ a, a ∈ l → a.id ≠ e.id)
    {w : World M P} (changes : Future edge inside (enroll u l e t) (e :: l) t w m v)
    (timely : v < e.deadline)
    (db : objects.database e.id = some (body,e.image))
    (manifest : objects.manifest e.id = some (body,e)) :
    Sealed objects m v e body ∧ History edge inside w ∧
    (∀ p, e.image.packs p → w.bytes p ∧ ¬ w.deleting p) := by
  obtain ⟨history,recorded,_⟩ := register prior delay matchCut registry future fresh
  obtain ⟨current,existsNow,kept⟩ := untilDeadline recorded history rfl changes timely
  have unique := (retainIdentity recorded changes timely).unique
  exact ⟨⟨⟨existsNow,timely,unique⟩,db,manifest⟩,current,fun _ listed =>
    manifestDurable current kept listed⟩

#print axioms reservation
#print axioms protectedCut
#print axioms register
#print axioms both
#print axioms exactBinding
#print axioms retainIdentity
#print axioms acknowledge
end Wvn.Snapshot
