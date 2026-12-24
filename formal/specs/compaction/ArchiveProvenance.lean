import RedactionAuthority

/- PS-CORE-05. Historical eligibility depends on the original pack
   membership relation. The surviving catalog supplies bytes for those
   eligible roles, or a terminal tombstone. An authenticated directory
   retained for each incarnation implements the first relation without
   storing payload bytes in that directory. -/
namespace Wvn.ArchiveProvenance
open RedactionClosure ErasureReplay LogReplay

structure Read where
  prior : List Nat
  own : List Nat
  member : Member

def evidence (r : Read) (directory : Catalog) :=
  directory.any fun x => decide ((x.key ∈ r.prior ∨ x.key ∈ r.own) ∧ x.member = r.member)

theorem origin : evidence r directory = true ↔
    ∃ x ∈ directory, (x.key ∈ r.prior ∨ x.key ∈ r.own) ∧ x.member = r.member := by
  simp [evidence]

def available (s : State) (m : Member) :=
  m.id ∈ s.erased ∨ covered s.catalog s.erased 2 m = true

inductive Edit where
  | rewrite (p : Plan)
  | redact (live votes : List Nat) (p : Plan)

def advance (s : State) : Edit → Option State
  | .rewrite p => do
    guard (p.targets = [] ∧ acceptable s.catalog s.erased p = true)
    return {s with catalog := after s.catalog p}
  | .redact live votes p => RedactionAuthority.change live votes s p

theorem modifies (h : advance s action = some t) :
    ∃ p, acceptable s.catalog s.erased p = true ∧
      t.catalog = after s.catalog p ∧ t.erased = p.targets ++ s.erased := by
  cases action with
  | rewrite p =>
    simp [advance,guard,Option.bind_eq_some_iff] at h
    obtain ⟨⟨empty,ok⟩,rfl⟩ := h
    exact ⟨p,ok,rfl,by rw [empty,List.nil_append]⟩
  | redact l v p =>
    obtain ⟨ok,c,e,_⟩ := RedactionAuthority.afterCommit h
    exact ⟨p,ok,c,e⟩

theorem retained (h : advance s action = some t) (read : available s m) : available t m := by
  obtain ⟨p,ok,eq,er⟩ := modifies h
  unfold available
  rw [eq,er,List.mem_append]
  rcases read with erased|present
  · exact Or.inl (Or.inr erased)
  obtain ⟨fresh,x,mem,rfl⟩ := authenticated present
  by_cases hit : x.member.id ∈ p.targets
  · exact Or.inl (Or.inl hit)
  · exact Or.inr (survivor ok x mem hit fresh)

theorem history (h : replay advance s xs = some t) (read : available s m) : available t m := by
  induction xs generalizing s with
  | nil => simp [replay] at h; exact h ▸ read
  | cons a xs ih =>
    obtain ⟨_,first,rest⟩ := committedPrefixes advance s t (before := [a]) (after := xs) h
    exact ih rest (retained (action := a) first read)

def verify (r : Read) (directory : Catalog) (t : State) : Option Lookup :=
  if evidence r directory then
    match lookup t.catalog t.erased r.member with
    | .missing => none
    | result => some result
  else none

theorem verified (h : replay advance s xs = some t)
    (read : covered s.catalog s.erased 2 r.member = true)
    (binding : evidence r directory = evidence r s.catalog) :
    verify r directory t =
      if evidence r s.catalog then
        some (if r.member.id ∈ t.erased then .contentRedacted else .present)
      else none := by
  have status := history h (Or.inr read)
  unfold verify
  rw [binding]
  by_cases hit : r.member.id ∈ t.erased
  · simp [lookup,hit]
  · have ok := Or.resolve_left status hit
    simp [lookup,hit,ok]

theorem noSibling (h : verify r directory t = some answer) :
    ∃ x ∈ directory, (x.key ∈ r.prior ∨ x.key ∈ r.own) ∧ x.member = r.member := by
  apply origin.mp
  unfold verify at h
  split at h <;> first | assumption | contradiction

-- One member starts in key 1, is recompressed twice into keys 6
-- and 8, and survives. Checking only the current eligible incarnations
-- rejects that valid historical read. Ignoring origins also admits a
-- request whose only potential supplier belonged to a sibling.
def first : State := ⟨pre,[],0⟩
def second : Plan := ⟨[],[6],[⟨8,⟨1,3⟩,[]⟩]⟩
def finalState : State := ⟨after (after pre replace) second,[2],1⟩
def trusted : Read := ⟨[],[1],⟨1,3⟩⟩
def other : Read := ⟨[],[4],⟨1,3⟩⟩
def directory := pre ++ replace.added ++ second.added

theorem twoRewrites :
    replay advance first [.redact [1] [1] replace,.rewrite second] = some finalState ∧
    verify trusted finalState.catalog finalState = none ∧
    verify trusted directory finalState = some .present ∧
    verify {trusted with member := ⟨2,3⟩} directory finalState = some .contentRedacted ∧
    verify other directory finalState = none ∧
    lookup finalState.catalog finalState.erased other.member = .present := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms origin
#print axioms modifies
#print axioms retained
#print axioms history
#print axioms verified
#print axioms noSibling
#print axioms twoRewrites

end Wvn.ArchiveProvenance
