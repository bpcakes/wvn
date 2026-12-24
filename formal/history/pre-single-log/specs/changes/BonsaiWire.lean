import RevisionWire
/- sharded MUT-PUB-03. Expand the actual wire records before checking rights.
   In particular no caller supplies a purported set of affected paths or
   of references from an algebraic Conflict. The base is the authenticated
   flat set of all leaves. Directory replacement removes comparable leaves.
   The final path set, including untouched siblings, must still be safe. -/
namespace Wvn.BonsaiWire
open WireCbor
abbrev Path := List String
abbrev Row := Path × Data

def blob : Data → List ByteArray
  | .bytes b => [b]
  | _ => []

def term : Data → List ByteArray
  | .array [.nat 0,.array (b::_)] => blob b
  | _ => []

def uses : Data → List ByteArray
  | .array [.nat 0,.array [b,_,_,_,_,_,lfs]] => blob b ++ blob lfs
  | .array [.nat 3,.array [base,.array sides]] => term base ++ sides.flatMap (term ∘ TreeWire.sideTerm)
  | _ => []

def origin : Data → Data
  | .array [.nat 0,.array [_,_,_,_,_,src,_]] | .array [.nat 1,.array [_,src]] => src
  | _ => .null

structure Live where
  read : Path → Bool
  write : Path → Bool
  ancestor : ByteArray → Bool
  resolves : ByteArray → Path → Bool
  fresh : ByteArray → Bool
  publishedSource : ByteArray → Bool
  modules : Bool

def both (s : Live) (p : Path) := s.read p && s.write p

def copied (s : Live) : Data → Bool
  | .null => true
  | .array [.bytes rev,p] => (RevisionWire.path p).any fun q =>
    s.ancestor rev && s.resolves rev q && both s q
  | _ => false

def checked (s : Live) (row : Row) :=
  RevisionWire.change row.2 && both s row.1 && copied s (origin row.2) &&
    (uses row.2).all (fun b => s.fresh b || s.publishedSource b) &&
    (s.modules || !(RevisionWire.content row.2).any TreeWire.hasSubmodule)

theorem rights (ok : checked s (p,edit) = true) :
    RevisionWire.change edit = true ∧ (s.read p = true ∧ s.write p = true) ∧
    copied s (origin edit) = true ∧ (∀ b ∈ uses edit, s.fresh b = true ∨ s.publishedSource b = true) ∧
    (s.modules = true ∨ (RevisionWire.content edit).any TreeWire.hasSubmodule = false) := by
  simp only [checked,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',both,List.all_eq_true] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩

theorem fileAndPointer (ok : checked s (p,.array [.nat 0,.array
    [.bytes b,r,c,x,n,src,.bytes ptr]]) = true) :
    (s.fresh b = true ∨ s.publishedSource b = true) ∧
    (s.fresh ptr = true ∨ s.publishedSource ptr = true) :=
  ⟨(rights ok).2.2.2.1 b (by simp [uses,blob]), (rights ok).2.2.2.1 ptr (by simp [uses,blob])⟩

theorem side (ok : checked s (p,.array [.nat 3,.array [base,.array sides]]) = true)
    (present : base = .array [.nat 0,.array (.bytes b::rest)] ∨
      (∃ src, Data.array [.array [.nat 0,.array (.bytes b::rest)],src] ∈ sides)) :
    s.fresh b = true ∨ s.publishedSource b = true := by
  apply (rights ok).2.2.2.1
  simp only [uses,List.mem_append,List.mem_flatMap]
  rcases present with rfl | hit
  · exact .inl (by simp [term,blob])
  · obtain ⟨src,hit⟩ := hit
    exact .inr ⟨_,hit,by simp [TreeWire.sideTerm,term,blob]⟩

theorem source (ok : checked s (p,c) = true)
    (src : origin c = .array [.bytes rev,path]) :
    ∃ q, RevisionWire.path path = some q ∧ s.ancestor rev = true ∧ s.resolves rev q = true ∧
      s.read q = true ∧ s.write q = true := by
  have valid := (rights ok).2.2.1
  rw [src,copied] at valid
  cases h : RevisionWire.path path with
  | none => simp [h] at valid
  | some q =>
    simp [h,both] at valid
    exact ⟨q,rfl,valid.1.1,valid.1.2,valid.2⟩

def touched (edits : List Row) (p : Path) :=
  edits.any fun row => RepoPath.overlaps row.1 p

def splice (base edits : List Row) : List Row :=
  base.filter (fun row => !(touched edits row.1)) ++
    edits.filterMap (fun x => (RevisionWire.content x.2).map fun v => (x.1,v))

def safe (rows : List Row) :=
  RepoPath.separate (rows.map Prod.fst) && RepoPath.spellings (rows.map Prod.fst)

def allow (s : Live) (base edits : List Row) :=
  safe base && safe edits && edits.all (checked s) &&
    base.all (fun r => !(touched edits r.1) || both s r.1) && safe (splice base edits)

theorem safeTree (ok : allow s base edits = true) :
    RepoPath.safeSet ((splice base edits).map Prod.fst) := by
  simpa only [RepoPath.safeSet, safe, Bool.and_eq_true, RepoPath.separateExact,
    RepoPath.spellingExact] using (Bool.and_eq_true _ _ |>.mp ok).2

theorem affected (ok : allow s base edits = true) (prior : (p,e) ∈ base)
    (edit : (q,c) ∈ edits) (linked : RepoPath.overlaps q p = true) :
    s.read p = true ∧ s.write p = true := by
  have hit : touched edits p = true := List.any_eq_true.mpr ⟨_,edit,linked⟩
  simp only [allow,Bool.and_eq_true,List.all_eq_true] at ok
  simpa [hit,both] using ok.1.2 (p,e) prior

theorem hidden (ok : allow s base edits = true) (denied : s.read p = false) :
    (p,e) ∈ splice base edits ↔ (p,e) ∈ base := by
  have noTarget : ∀ c, (p,c) ∉ edits := by
    intro c hit
    simp only [allow,Bool.and_eq_true,List.all_eq_true] at ok
    have read := (rights (ok.1.1.2 (p,c) hit)).2.1.1
    simp [denied] at read
  simp only [splice,List.mem_append,List.mem_filter,List.mem_filterMap,Option.map_eq_some_iff]
  constructor
  · rintro (kept | ⟨⟨q,c⟩,hit,x,_,eq⟩)
    · exact kept.1
    · cases eq
      exact False.elim (noTarget _ hit)
  · intro prior
    refine .inl ⟨prior,?_⟩
    simp only [touched,Bool.not_eq_true',List.any_eq_false]
    rintro ⟨q,c⟩ hit
    cases h : RepoPath.overlaps q p with
    | false => decide
    | true =>
      have read := (affected ok prior hit h).1
      simp [denied] at read

def leaf (v : Data) :=
  TreeWire.entry v && match v with
    | .array [.nat 2,_] => false
    | _ => true

def decode (edits : Bool) (raw : ByteArray) : Option (List Row) := do
  let .map xs ← ProtocolCbor.read raw | none
  guard (if edits then RevisionWire.edits (.map xs) else xs.all (leaf ∘ Prod.snd))
  xs.mapM fun pair => do
    return (← RevisionWire.path pair.1,pair.2)

def publish (s : Live) (before delta : ByteArray) : Option (List Row) := do
  let base ← decode false before
  let edits ← decode true delta
  guard (allow s base edits = true)
  return splice base edits

theorem commit (ok : publish s before delta = some rows) :
    ∃ base edits, decode false before = some base ∧ decode true delta = some edits ∧
    allow s base edits = true ∧ RepoPath.safeSet (rows.map Prod.fst) ∧
    (∀ p c, (p,c) ∈ edits → checked s (p,c) = true) ∧
    (∀ p e, s.read p = false → ((p,e) ∈ rows ↔ (p,e) ∈ base)) := by
  simp [publish,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨base,old,edits,changes,both,rfl⟩ := ok
  refine ⟨base,edits,old,changes,both,safeTree both,?_,fun p e => hidden both⟩
  simp only [allow,Bool.and_eq_true,List.all_eq_true] at both
  exact fun p c => both.1.1.2 (p,c)

#print axioms rights
#print axioms fileAndPointer
#print axioms side
#print axioms source
#print axioms safeTree
#print axioms affected
#print axioms hidden
#print axioms commit
end Wvn.BonsaiWire
