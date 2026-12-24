import ArchiveDirectory
import LogReplay

/- PS-CORE-05. Preservation of historical membership across any number
   of audited rewrites. A positive result requires both the original
   directory evidence and an authenticated current representation or
   an eligible, durable DataPack tombstone. These checks are per role.
   A file read also checks its manifest, chunks and dictionaries. -/
namespace Wvn.HistoricalLookup
open SequenceWire (Digest)
open ArchiveDirectory (Label Listing Slot capture admits contains has)
open CatalogAudit (verify)
open EntryMerkle (Hash)
open PackLookup (Codec Cut member)
open LogReplay (replay)

structure Image where
  live : List Listing
  erased : List Digest

def clean (i : Image) :=
  i.live.all fun s => s.entries.all fun a => decide (a.1 ∉ i.erased)

def supported (i : Image) (a : Label) :=
  if a.1 ∈ i.erased then RedactionAuthority.erasable a.2 else contains i.live a

def existed (i : Image) (d : Digest) :=
  i.live.any fun s => s.entries.any fun a => decide (a.1 = d)

def legitimate (i t : Image) :=
  t.erased.all fun d => decide (d ∈ i.erased) || existed i d

def transition (i t : Image) : Option Image := do
  guard (clean t)
  guard (legitimate i t)
  guard (i.erased.all fun d => decide (d ∈ t.erased))
  guard (i.live.all fun s => s.entries.all (supported t))
  return t

theorem absent (ok : clean i = true) (m : has i.live (d,k)) : d ∉ i.erased := by
  obtain ⟨_,mem,role⟩ := m
  have yes := List.all_eq_true.mp (List.all_eq_true.mp ok _ mem) _ role
  exact of_decide_eq_true yes

theorem monotone (ok : transition i t = some next) :
    next = t ∧ clean next = true ∧ legitimate i next = true ∧
    (∀ d ∈ i.erased, d ∈ next.erased) ∧ ∀ a, has i.live a → supported next a = true := by
  simp [transition,guard,List.all_eq_true,Option.bind_eq_some_iff] at ok
  obtain ⟨h,ground,old,survive,rfl⟩ := ok
  refine ⟨rfl,h,ground,old,?_⟩
  rintro a ⟨x,hit,role⟩
  exact survive x hit a.1 a.2 role

theorem newErasure (ok : transition i t = some next) (added : d ∈ next.erased)
    (fresh : d ∉ i.erased) :
    (∃ k, has i.live (d,k)) ∧ ∀ k, has i.live (d,k) → RedactionAuthority.erasable k = true := by
  obtain ⟨_,_,known,_,preserved⟩ := monotone ok
  have hit := List.all_eq_true.mp known _ added
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hit
  have prior : existed i d = true := hit.resolve_left fresh
  simp only [existed,List.any_eq_true,decide_eq_true_eq] at prior
  obtain ⟨row,r,⟨a,k⟩,m,same⟩ := prior
  change a = d at same
  subst a
  refine ⟨⟨k,row,r,m⟩,?_⟩
  intro role memberAtCut
  simpa [supported,added] using preserved (d,role) memberAtCut

theorem carried (ok : transition i t = some next) (h : supported i a = true) :
    supported next a = true := by
  obtain ⟨_,_,_,old,live⟩ := monotone ok
  unfold supported at h
  split at h
  · rename_i mem
    simpa [supported,old _ mem] using h
  · exact live _ (ArchiveDirectory.exactMember.mp h)

theorem history (ok : replay transition i changes = some t)
    (h : supported i a = true) : supported t a = true := by
  induction changes generalizing i with
  | nil => cases ok; exact h
  | cons x xs ih =>
    obtain ⟨mid,hd,tl⟩ :=
      LogReplay.committedPrefixes transition i t (before := [x]) (after := xs) ok
    exact ih tl (carried (t := x) hd h)

inductive Status where
  | present (size : Nat)
  | erased
  deriving DecidableEq

variable {hash : Hash} {codec : Codec}

def fetch (hash : Hash) (codec : Codec) (s : Slot) (rows : List Listing)
    (ps : Cut) (deleted : List Digest) (a : Label) : Option Status := do
  guard (admits s rows a)
  guard (clean ⟨capture ps,deleted⟩)
  if a.1 ∈ deleted then
    guard (RedactionAuthority.erasable a.2)
    return .erased
  else
    return .present (← member hash codec ps a.1 a.2).size

theorem provenance (ok : fetch hash codec s rows ps deleted a = some result) :
    admits s rows a = true ∧ clean ⟨capture ps,deleted⟩ = true := by
  by_cases e : a.1 ∈ deleted <;>
    simp [fetch,guard,Option.bind_eq_some_iff,e] at ok <;> exact ⟨ok.1,ok.2.1⟩

theorem erasure (ok : fetch hash codec s rows ps deleted (d,k) = some .erased) :
    d ∈ deleted ∧ RedactionAuthority.erasable k = true ∧
      ¬ AuthenticatedFile.indexed ps d k := by
  have no := (provenance ok).2
  by_cases h : d ∈ deleted
  · have yes : RedactionAuthority.erasable k = true := by
      simp [fetch,h,guard,Option.bind_eq_some_iff] at ok
      exact ok.2.2
    exact ⟨h,yes,fun m => absent no (ArchiveDirectory.observed.mpr m) h⟩
  · simp [fetch,h,guard,Option.bind_eq_some_iff] at ok

theorem present (ok : fetch hash codec s rows ps deleted (d,k) = some (.present n)) :
    d ∉ deleted ∧ ∃ bs, member hash codec ps d k = some bs ∧ bs.size = n ∧
      MemberInput.identify hash d.alg k bs = some d := by
  by_cases h : d ∈ deleted
  · simp [fetch,h,guard,Option.bind_eq_some_iff] at ok
  · simp [fetch,h,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,bs,found,nbytes⟩ := ok
    exact ⟨h,bs,found,nbytes,(PackLookup.readMember found).1⟩

theorem recover (audited : verify hash codec s.repo inputs = some ps)
    (fresh : clean ⟨capture ps,deleted⟩ = true)
    (source : admits s rows (d,k) = true)
    (survives : supported ⟨capture ps,deleted⟩ (d,k) = true) :
    (fetch hash codec s rows ps deleted (d,k)).isSome = true := by
  by_cases e : d ∈ deleted
  · have erasable : RedactionAuthority.erasable k = true := by
      simpa [supported,e] using survives
    simp [fetch,guard,source,fresh,e,erasable]
  · have hit : contains (capture ps) (d,k) = true := by simpa [supported,e] using survives
    have result := (ArchiveDirectory.resolves audited).mp hit
    obtain ⟨bs,found⟩ := Option.isSome_iff_exists.mp result
    simp [fetch,guard,source,fresh,e,found]

-- Current verification consumes only the sealed directory, tombstones
-- and surviving physical representations. The original verified cut
-- supplies the precondition of this theorem.
theorem exact (original : verify hash codec s.repo oldSources = some old)
    (binding : ArchiveDirectory.authentic s rows old)
    (initial : clean ⟨capture old,earlier⟩ = true)
    (moves : replay transition ⟨capture old,earlier⟩ changes = some ⟨capture ps,deleted⟩)
    (current : verify hash codec s.repo inputs = some ps)
    (fresh : clean ⟨capture ps,deleted⟩ = true) :
    (fetch hash codec s rows ps deleted (d,k)).isSome = true ↔
      (member hash codec old d k).isSome = true := by
  constructor
  · intro yes
    obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp yes
    exact (ArchiveDirectory.sameRead original binding).mp (provenance ok).1
  · intro yes
    have start := (ArchiveDirectory.resolves original).mpr yes
    have existsHere := ArchiveDirectory.exactMember.mp start
    have available : supported ⟨capture old,earlier⟩ (d,k) = true := by
      have h : d ∉ earlier := absent initial existsHere
      simpa [supported,h] using start
    exact recover current fresh ((ArchiveDirectory.sameRead original binding).mpr yes)
      (history moves available)

#print axioms absent
#print axioms monotone
#print axioms newErasure
#print axioms carried
#print axioms history
#print axioms provenance
#print axioms erasure
#print axioms present
#print axioms recover
#print axioms exact

end Wvn.HistoricalLookup
