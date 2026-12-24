import PackUnique
import PhysicalKey
/- Relate abstract Pack membership to an actual directory entry in the
   immutable bytes assigned to a physical key. No decoding guarantee is
   inferred from the length of a compressed frame. -/
namespace Wvn.PackCatalog
open PhysicalKey PackFormat PackDirectory PackBytes Store Graph
abbrev Row := IndexBounds.Record
abbrev Digest := Bytes → Block 32
abbrev Objects := Key → Bytes

def kind : PackKind → Kind
  | .tree => .tree
  | .data => .data

def listed (d : Digest) (objects : Objects) (k : Key) (m : Nat) :=
  ∃ (pack : Body) (id : Id), Valid d pack ∧ bytes pack = objects k ∧
    kind pack.footer.kind = k.kind ∧ readLE pack.footer.digest.val = k.digest ∧
    id ∈ pack.ids ∧ readLE id.val = m

def entry (p : Body) (m i : Nat) (r : Row) :=
  (∃ id : Id, p.ids[i]? = some id ∧ readLE id.val = m) ∧ p.rows[i]? = some r

theorem idExact {x y : Id} (same : readLE x.val = readLE y.val) : x = y := by
  apply Subtype.ext
  rw [← canonical x.val,← canonical y.val,x.property,y.property,same]

theorem uniqueEntry {d : Digest} {p : Body} (v : Valid d p)
    {m i j : Nat} {r t : Row} (a : entry p m i r) (b : entry p m j t) : i = j ∧ r = t := by
  obtain ⟨⟨x,xe,xv⟩,xr⟩ := a
  obtain ⟨⟨y,ye,yv⟩,yr⟩ := b
  obtain ⟨hi,left⟩ := List.getElem?_eq_some_iff.mp xe
  obtain ⟨hj,right⟩ := List.getElem?_eq_some_iff.mp ye
  have same := (left.trans (idExact (xv.trans yv.symm))).trans right.symm
  have nodup := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp
    (directoryChecks v).1)
  have ij : i = j := by
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact False.elim (nodup i j hi hj lt same)
    · exact eq
    · exact False.elim (nodup j i hj hi gt same.symm)
  subst j
  exact ⟨rfl,Option.some.inj (xr.symm.trans yr)⟩

theorem column {A : Type} (ls : List A) (f : A → Bytes) (w : Nat)
    (width : ∀ a, (f a).length = w) {i : Nat} {x : A} (item : ls[i]? = some x) :
    Range.get (ls.map f).flatten (w*i) w = f x := by
  induction ls generalizing i with
  | nil => simp at item
  | cons a xs ih =>
    rw [List.map_cons,List.flatten_cons]
    cases i with
    | zero =>
      have : a = x := by simpa using item
      subst x
      rw [Range.get,Nat.mul_zero,List.drop_zero]
      exact (congrArg (fun n => (f a ++ (xs.map f).flatten).take n)
        (width a).symm).trans List.take_left
    | succ i =>
      have rest : xs[i]? = some x := by simpa using item
      have off : w * (i+1) = (f a).length + w*i := by rw [Nat.mul_succ,width,Nat.add_comm]
      rw [Range.get,off,← List.drop_drop,List.drop_left]
      exact ih rest

def rowOffset (p : Body) (i : Nat) := (1024 + 32*p.ids.length) + 17*i

theorem byOffset {p : Body} {i : Nat} {r : Row} (atRow : p.rows[i]? = some r) :
    Range.get (directoryBytes p) (rowOffset p i) 17 = (row r).flatten := by
  have len : ((counts p.ids).flatten ++ (p.ids.map Subtype.val).flatten).length =
      1024 + 32*p.ids.length := by
    rw [List.length_append,fanoutSize,dense _ _ 32 (fun a => a.property)]
  rw [directoryBytes,index,Range.get,rowOffset,← len,← List.drop_drop,List.drop_left]
  exact column p.rows (fun r => (row r).flatten) 17 (by intro a; simp [row,putLength]) atRow

structure Located (d : Digest) (objects : Objects) (k : Key) (m : Nat) (p : Body)
    (i : Nat) (r : Row) : Prop where
  valid : Valid d p
  content : bytes p = objects k
  kindMatches : kind p.footer.kind = k.kind
  digestMatches : readLE p.footer.digest.val = k.digest
  indexed : entry p m i r
  rowBytes : Range.get (directoryBytes p) (rowOffset p i) 17 = (row r).flatten
  decoded : (row r).map readLE = [r.offset,r.packed,r.plain,r.kind]
  frame : Range.get (objects k) r.offset r.packed = Range.get p.data r.offset r.packed
  complete : (Range.get (objects k) r.offset r.packed).length = r.packed
  bounds : 0 < r.packed ∧ r.offset + r.packed ≤ p.data.length
  windows : ∀ x, r.offset ≤ x → x < r.offset + r.packed → x / Windows.width < 8

variable {d : Digest} {objects : Objects} {k : Key} {m i j : Nat} {p q : Body} {r t : Row}

theorem locate (mem : listed d objects k m) : ∃ p i r, Located d objects k m p i r := by
  obtain ⟨p,id,v,eq,pk,hash,present,hitId⟩ := mem
  obtain ⟨i,hi,item⟩ := List.getElem_of_mem present
  have within : i < p.rows.length := by rw [v.parallel]; exact hi
  have hit := List.getElem_mem within
  have numeric := (rowRead (limits v.shape).2.2 (v.records _ hit)).2.2
  obtain ⟨pos,lim,frame,complete,wins⟩ := safeFrame v hit
  rw [eq] at frame complete
  have rowAt := List.getElem?_eq_getElem within
  exact ⟨p,i,p.rows[i],v,eq,pk,hash,
    ⟨⟨id,List.getElem?_eq_some_iff.mpr ⟨_,item⟩,hitId⟩,rowAt⟩,
    byOffset rowAt,numeric,frame,complete,⟨pos,lim⟩,wins⟩

theorem unambiguous (a : Located d objects k m p i r) (b : Located d objects k m q j t) :
    p = q ∧ i = j ∧ r = t := by
  have same := PackUnique.unambiguous a.valid b.valid (a.content.trans b.content.symm)
  subst q
  exact ⟨rfl,uniqueEntry a.valid a.indexed b.indexed⟩

theorem published {edges : Nat → Nat → Nat → Prop} {s : World Member Key}
    (h : History (child edges) (inside (listed d objects)) s)
    {root obj : Member} (current : s.idx.roots root) (dep : Reach (child edges) root obj) :
    ∃ k p i r, k.repo = root.repo ∧ s.idx.active k ∧ s.bytes k ∧ ¬ s.deleting k ∧
      Located d objects k obj.id p i r := by
  obtain ⟨k,repo,active,mem,data,clear⟩ := localRead h current dep
  obtain ⟨p,i,r,valid⟩ := locate mem
  exact ⟨k,p,i,r,repo,active,data,clear,valid⟩

#print axioms idExact
#print axioms uniqueEntry
#print axioms column
#print axioms byOffset
#print axioms locate
#print axioms unambiguous
#print axioms published
end Wvn.PackCatalog
