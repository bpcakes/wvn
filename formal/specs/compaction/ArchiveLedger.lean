import RetiredIndex
import HistoricalLookup

/- PS-CORE-05, PS-MUT-GC-01. Use the actual directory entries checked
   against each retired object. Physical keys are single-use across
   the entire history. Projecting the survivor directory plus authenticated
   RetiredWidx entries onto an older isolated slot recovers its exact membership. -/
namespace Wvn.ArchiveLedger
open ArchiveDirectory HistoricalLookup
open CatalogFrame (Pack)
open SequenceWire (Digest)
open LogReplay (replay)

structure State where
  current : Image
  retired : List Listing

def directory (s : State) := s.current.live ++ s.retired
abbrev unique (s : State) := ((directory s).map Listing.address).Nodup
def sound (s : State) := unique s ∧ clean s.current = true

structure Delta where
  freshRows : List Listing
  removed : List Listing
  redact : List Digest

def apply (s : State) (d : Delta) : State :=
  let keep := s.current.live.filter (fun row => decide (row ∉ d.removed))
  ⟨⟨keep ++ d.freshRows,s.current.erased ++ d.redact⟩,s.retired ++ d.removed⟩

def step (s : State) (d : Delta) : Option State := do
  guard (d.removed.all (fun x => decide (x ∈ s.current.live)))
  guard (d.redact.all (fun k => decide (k ∉ s.current.erased)))
  let t := apply s d
  guard (unique t)
  guard ((transition s.current t.current).isSome)
  guard (t.retired.all (fun x => contains t.current.live (x.wid,16)))
  return t

theorem commit (ok : step s d = some t) : t = apply s d ∧
    (∀ x ∈ d.removed, x ∈ s.current.live) ∧ (∀ k ∈ d.redact, k ∉ s.current.erased) ∧ sound t ∧
    transition s.current t.current = some t.current := by
  simp [step,guard,Option.bind_eq_some_iff,Option.isSome_iff_exists] at ok
  obtain ⟨pre,first,ids,⟨im,m⟩,_,rfl⟩ := ok
  have exact := monotone m
  rw [exact.1] at m
  exact ⟨rfl,pre,first,⟨ids,(monotone m).2.1⟩,m⟩


-- The directory of every older retirement must still be physically
-- represented after any later rewrite, including consolidation.
def stored (t : State) := ∀ x ∈ t.retired, has t.current.live (x.wid,16)

theorem storedAfter (ok : step s d = some t) : stored t := by
  simp [step,guard,Option.bind_eq_some_iff,Option.isSome_iff_exists] at ok
  obtain ⟨_,_,_,_,live,rfl⟩ := ok
  exact fun _ h => exactMember.mp (live _ h)

theorem allStored (h : stored s) (ok : replay step s ds = some t) : stored t := by
  induction ds generalizing s with
  | nil => cases ok; exact h
  | cons d ds ih =>
    obtain ⟨v,left,right⟩ := LogReplay.committedPrefixes _ s t (before := [d]) (after := ds) ok
    exact ih (storedAfter (d := d) (s := s) (t := v) left) right

theorem inventory (ok : step s d = some t) :
    x ∈ directory t ↔ x ∈ directory s ∨ x ∈ d.freshRows := by
  obtain ⟨rfl,known,_⟩ := commit ok
  specialize known x
  simp only [directory,apply,List.mem_append,List.mem_filter,decide_eq_true_eq]
  grind

theorem arbitrary (h : sound s) (ok : replay step s ds = some t) :
    sound t ∧ (∀ x ∈ directory s, x ∈ directory t) ∧
    (∀ a, supported s.current a = true → supported t.current a = true) ∧
    ∀ x ∈ s.current.erased, x ∈ t.current.erased := by
  induction ds generalizing s with
  | nil => cases ok; exact ⟨h,fun _ m => m,fun _ m => m,fun _ m => m⟩
  | cons d ds ih =>
    obtain ⟨v,left,right⟩ := LogReplay.committedPrefixes _ s t (before := [d]) (after := ds) ok
    have act : step s d = some v := left
    obtain ⟨_,_,_,safe,next⟩ := commit act
    obtain ⟨last,keys,keep,ban⟩ := ih safe right
    exact ⟨last,fun _ m => keys _ ((inventory act).mpr (.inl m)),
      fun _ good => keep _ (carried next good),fun _ m => ban _ ((monotone next).2.2.2.1 _ m)⟩

theorem atAddress {rows : List Listing} (ids : (rows.map Listing.address).Nodup)
    (a : x ∈ rows) (b : y ∈ rows) (eq : x.address = y.address) : x = y := by
  induction rows with
  | nil => contradiction
  | cons head rows ih =>
    obtain ⟨fresh,known⟩ := List.nodup_cons.mp ids
    rcases List.mem_cons.mp a with rfl|later
    · rcases List.mem_cons.mp b with rfl|b
      · rfl
      · exact False.elim (fresh (List.mem_map.mpr ⟨_,b,eq.symm⟩))
    · rcases List.mem_cons.mp b with rfl|b
      · exact False.elim (fresh (List.mem_map.mpr ⟨_,later,eq⟩))
      · exact ih known later b

def issuedAt (s : State) (r : String) (ps : List Pack) :=
  ∀ p ∈ ps, p.repo = r ∧ extract p ∈ s.current.live

theorem anchored (h : sound s) (ok : replay step s ds = some t)
    (issued : issuedAt s r (prior ++ own)) :
    authentic (atSlot r prior own) (directory t) (prior ++ own) := by
  obtain ⟨⟨ids,_⟩,keep,_⟩ := arbitrary h ok
  have live : ∀ p ∈ prior ++ own, extract p ∈ directory t := by
    intro p m
    exact keep _ (List.mem_append_left _ (issued p m).2)
  intro x
  rw [List.mem_filter]
  constructor
  · rintro ⟨hit,allowedKey⟩
    have pool : x.address ∈ (prior ++ own).map Pack.key := by
      simpa only [List.map_append,List.mem_append] using (of_decide_eq_true allowedKey).2
    obtain ⟨p,m,key⟩ := List.mem_map.mp pool
    exact List.mem_map.mpr ⟨p,m,atAddress ids (live _ m) hit key⟩
  · intro mem
    have accepted := (ArchiveDirectory.issued (prior := prior) (own := own) (repo := r)
      (fun p m => (issued p m).1) x).mpr mem
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp mem
    exact ⟨live p m,(List.mem_filter.mp accepted).2⟩

theorem forever (h : sound s) (ok : replay step s ds = some t)
    (earlier : d ∈ s.current.erased) : ¬has t.current.live (d,k) :=
  fun found => absent (arbitrary h ok).1.2 found ((arbitrary h ok).2.2.2 _ earlier)

theorem restore {hash : EntryMerkle.Hash} {codec : PackLookup.Codec}
    (h : sound s) (ok : replay step s ds = some t)
    (origin : issuedAt s r (prior ++ own))
    (start : CatalogAudit.verify hash codec r before = some (prior ++ own))
    (finish : CatalogAudit.verify hash codec r after = some ps)
    (survivors : t.current.live = capture ps) :
    (fetch hash codec (atSlot r prior own) (directory t) ps t.current.erased (d,k)).isSome = true ↔
      (PackLookup.member hash codec (prior ++ own) d k).isSome = true := by
  have auth := anchored h ok origin
  have eq := sameRead (s := atSlot r prior own) (d := d) (k := k) start auth
  constructor
  · intro checked
    obtain ⟨a,found⟩ := Option.isSome_iff_exists.mp checked
    exact eq.mp (provenance found).1
  · intro existsThen
    obtain ⟨x,hit,role⟩ := exactMember.mp ((resolves start).mpr existsThen)
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp hit
    have readAtCut : has s.current.live (d,k) := ⟨_,(origin p m).2,role⟩
    have held : supported s.current (d,k) = true := by
      simpa [supported,absent h.2 readAtCut] using exactMember.mpr readAtCut
    obtain ⟨⟨_,clear⟩,_,keep,_⟩ := arbitrary h ok
    have last := keep _ held
    have img : Image.mk (capture ps) t.current.erased = t.current := by rw [← survivors]
    exact recover finish (img ▸ clear) (eq.mpr existsThen) (img ▸ last)
theorem erasedRole (ok : step s delta = some t) (targeted : d ∈ delta.redact) :
    (∃ k, has s.current.live (d,k)) ∧ ∀ k, has s.current.live (d,k) →
      RedactionAuthority.erasable k = true := by
  obtain ⟨rfl,_,before,_,effect⟩ := commit ok
  exact newErasure effect (List.mem_append_right _ targeted) (before _ targeted)

theorem survives (ok : step s delta = some t) (pre : has s.current.live (d,k))
    (keep : d ∉ t.current.erased) : has t.current.live (d,k) := by
  obtain ⟨_,_,_,_,effect⟩ := commit ok
  have h := (monotone effect).2.2.2.2 _ pre
  exact exactMember.mp (by simpa [supported,keep] using h)

#print axioms commit
#print axioms storedAfter
#print axioms allStored
#print axioms inventory
#print axioms arbitrary
#print axioms atAddress
#print axioms anchored
#print axioms forever
#print axioms restore
#print axioms erasedRole
#print axioms survives

end Wvn.ArchiveLedger
