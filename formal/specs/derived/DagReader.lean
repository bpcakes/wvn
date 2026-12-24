import DagPages

/- PS-WIRE-DER-01. A candidate reader for the proposed adjacent pieces.
   A vertex number is a position, not a truncated RevisionId. The table
   resolves full RevisionIds from the authenticated publication history.
   Join only adjacent pieces with the same two endpoints and the same
   head. Reconstruct the parent list in order, preserving tie breaks. -/
namespace Wvn.DagReader
open DagSlots DagPages
open WireCbor (Data)
open SequenceWire (Digest)
open RecordCbor (digest)

def descending (ss : List Segment) := ss.Pairwise fun s t => t.high < s.high

theorem separate (vs : List Vertex) : descending (compress vs) ∧
    ∀ t ∈ compress vs, t.high < vs.length := by
  induction vs with
  | nil => simp [descending,compress]
  | cons v vs ih =>
    rw [compress,List.length_cons]
    cases q : compress vs with
    | nil =>
      simp [add,descending,one]
    | cons h ts =>
      rw [q] at ih
      obtain ⟨decreasing,bound⟩ := ih
      have tail := (List.pairwise_cons.mp decreasing).2
      have older : ∀ t ∈ ts, t.high < vs.length :=
        fun t mem => bound t (List.mem_cons_of_mem _ mem)
      rw [add]
      split
      · exact ⟨List.pairwise_cons.mpr ⟨older,tail⟩,by
          intro t m
          rcases List.mem_cons.mp m with rfl|a
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (older t a)⟩
      · exact ⟨List.pairwise_cons.mpr ⟨bound,decreasing⟩,by
          intro t m
          rcases List.mem_cons.mp m with rfl|a
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (bound t a)⟩

def join (s : Segment) : List Segment → List Segment
  | [] => [s]
  | t::ts =>
      if s.high = t.high ∧ s.low = t.low ∧ s.head = t.head then
        {s with parents := s.parents ++ t.parents}::ts
      else s::t::ts

theorem newGroup (older : ∀ t ∈ ss, t.high < s.high) : join s ss = s::ss := by
  cases ss with
  | nil => rfl
  | cons t ts =>
    have diff : s.high ≠ t.high := Nat.ne_of_gt (older t List.mem_cons_self)
    simp [join,diff]

theorem rejoin (s : Segment) (older : ∀ t ∈ ss, t.high < s.high) :
    (pieces s).foldr join ss = s::ss := by
  rw [pieces]
  split
  · exact newGroup older
  · simp only [List.foldr_cons,List.foldr_nil]
    rw [newGroup (s := {s with parents := s.parents.drop 64}) older]
    simp [join]

theorem inverse (ok : descending ss) :
    (ss.flatMap pieces).foldr join [] = ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨older,dec⟩ := List.pairwise_cons.mp ok
    rw [List.flatMap_cons,List.foldr_append,ih dec,rejoin s older]

theorem recovered (vs : List Vertex) :
    (wire vs).foldr join [] = compress vs := inverse (separate vs).1

def emit (name : Nat → Digest) (s : Segment) : Data :=
  .array [.nat 1,.nat 0,.nat s.low,.nat s.high,.array (s.parents.map Data.nat),
    (name s.head).wire]

def number : Data → Option Nat
  | .nat x => some x
  | _ => none

def parse (resolve : Digest → Option Nat) (d : Data) : Option Segment := do
  guard (CoreDerived.dag d)
  let .array [_,.nat 0,.nat low,.nat high,.array ps,h] := d | none
  return ⟨low,high,← ps.mapM number,← resolve (← Digest.read h)⟩

theorem legal (ok : ordered vs = true) (capacity : vs.length ≤ LogBounds.M)
    (m : s ∈ wire vs) (known : digest (name s.head).wire = true) :
    CoreDerived.dag (emit name s) = true := by
  obtain ⟨lo,hi,width,lt⟩ := DagPages.layout ok m
  have high : s.high ≤ LogBounds.M-1 := by omega
  simp [CoreDerived.dag, emit, SignedRecords.version, RecordCbor.num,
    RecordCbor.many,RecordCbor.integer,known,lo,high,width,List.all_eq_true]
  intro n mem
  have := lt n mem
  omega

theorem fields (ps : List Nat) : (ps.map Data.nat).mapM number = some ps := by
  induction ps with
  | nil => rfl
  | cons x xs ih => simp [number,ih]

theorem reads (h : CoreDerived.dag (emit name s) = true)
    (known : resolve (name s.head) = some s.head) :
    parse resolve (emit name s) = some s := by
  unfold parse
  rw [h]
  simp [guard,emit,fields,Digest.wire,Digest.read,known,-List.mapM_map]

def recover (vs : List Vertex) (resolve : Digest → Option Nat)
    (rows : List Data) : Option (List Segment) := do
  guard (ordered vs ∧ vs.length ≤ LogBounds.M)
  let pieces ← rows.mapM (parse resolve)
  guard (pieces = wire vs)
  return pieces.foldr join []

theorem readRows {rows : List Segment} {resolve : Digest → Option Nat}
    (valid : ∀ s ∈ rows, CoreDerived.dag (emit name s) = true)
    (known : ∀ s ∈ rows, resolve (name s.head) = some s.head) :
    (rows.map (emit name)).mapM (parse resolve) = some rows := by
  induction rows with
  | nil => rfl
  | cons s ss ih =>
    rw [List.map_cons,List.mapM_cons,reads (valid _ List.mem_cons_self)
      (known _ List.mem_cons_self),
      ih (fun t m => valid _ (List.mem_cons_of_mem _ m))
        (fun t m => known _ (List.mem_cons_of_mem _ m))]
    rfl

theorem roundtrip (ok : ordered vs = true) (capacity : vs.length ≤ LogBounds.M)
    (valid : ∀ s ∈ wire vs, digest (name s.head).wire = true)
    (known : ∀ s ∈ wire vs, resolve (name s.head) = some s.head) :
    recover vs resolve ((wire vs).map (emit name)) = some (compress vs) := by
  have good := readRows (fun s m => legal ok capacity m (valid _ m)) known
  unfold recover
  rw [good]
  simp [guard,ok,capacity,recovered]

theorem exact (ok : recover vs resolve rows = some ss) :
    ss = compress vs ∧ (DagSlots.read ss = parent vs) ∧
    rows.mapM (parse resolve) = some (wire vs) := by
  simp [recover,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,map,eq,rfl⟩ := ok
  rw [eq,recovered]
  exact ⟨rfl,funext fun _ => funext fun _ => propext (DagSlots.exactEdges vs),eq ▸ map⟩

theorem unique (first : recover vs resolve xs = some a)
    (second : recover vs resolve ys = some b) : a = b :=
  (exact first).1.trans (exact second).1.symm


def index (d : Digest) : List Digest → Option Nat
  | [] => none
  | h::ds => if h = d then some 0 else (index d ds).map Nat.succ

def lookup (ds : List Digest) (d : Digest) := index d ds

theorem position (distinct : ds.Nodup) (atIndex : ds[i]? = some d) :
    lookup ds d = some i := by
  unfold lookup
  induction ds generalizing i with
  | nil => simp at atIndex
  | cons h ds ih =>
    cases i with
    | zero =>
      have : h = d := by simpa using atIndex
      simp [index,this]
    | succ i =>
      have hit : ds[i]? = some d := by simpa using atIndex
      obtain ⟨absent,distinct⟩ := List.nodup_cons.mp distinct
      have diff : h ≠ d := by
        rintro rfl
        exact absent (List.mem_of_getElem? hit)
      simp [index,diff,ih distinct hit]

def vertices (ps : List (List Nat)) :=
  (ps.zipIdx.map fun x => Vertex.mk x.2 x.1).reverse

theorem headSlot (s : Segment) (mem : s ∈ compress vs) :
    s.head ∈ vs.map Vertex.revision := by
  induction vs generalizing s with
  | nil => simp [compress] at mem
  | cons v vs ih =>
    rw [compress] at mem
    rw [List.map_cons]
    cases q : compress vs with
    | nil =>
      simp [q,add,one] at mem
      exact mem ▸ List.mem_cons_self
    | cons h ts =>
      have old : ∀ t ∈ h::ts, t.head ∈ vs.map Vertex.revision :=
        fun t m => ih t (by rwa [q])
      rw [q,add] at mem
      split at mem
      · rcases List.mem_cons.mp mem with rfl|a
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (old s (List.mem_cons_of_mem _ a))
      · rcases List.mem_cons.mp mem with rfl|a
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (old s a)

theorem bound (mem : s ∈ wire (vertices ps)) : s.head < ps.length := by
  obtain ⟨t,earlier,inside⟩ := List.mem_flatMap.mp mem
  have eq : s.head = t.head := by
    unfold pieces at inside
    split at inside <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    · exact inside ▸ rfl
    · rcases inside with rfl|rfl <;> rfl
  have h := headSlot t earlier
  simp only [vertices,List.map_reverse,List.mem_reverse,List.mem_map] at h
  obtain ⟨_,⟨⟨xs,i⟩,occ,rfl⟩,atHead⟩ := h
  have small := (List.mem_zipIdx occ).2.1
  change i = t.head at atHead
  omega

def nameAt (ds : List Digest) (n : Nat) : Digest :=
  ds[n]?.getD ⟨0,ByteArray.empty⟩

theorem identified {ps : List (List Nat)} {ds : List Digest}
    (len : ps.length = ds.length) (distinct : ds.Nodup)
    (auth : ∀ d ∈ ds, digest d.wire = true)
    (ok : ordered (vertices ps) = true) (capacity : ds.length ≤ LogBounds.M) :
    recover (vertices ps) (lookup ds)
      ((wire (vertices ps)).map (emit (nameAt ds))) = some (compress (vertices ps)) := by
  have named : ∀ s ∈ wire (vertices ps), ds[s.head]? = some (nameAt ds s.head) := by
    intro s mem
    have low : s.head < ds.length := len ▸ bound mem
    simp [nameAt,low]
  apply roundtrip ok
  · simpa [vertices,len] using capacity
  · exact fun s mem => auth _ (List.mem_of_getElem? (named s mem))
  · exact fun s mem => position distinct (named s mem)

#print axioms separate
#print axioms newGroup
#print axioms rejoin
#print axioms inverse
#print axioms recovered
#print axioms legal
#print axioms fields
#print axioms reads
#print axioms readRows
#print axioms roundtrip
#print axioms exact
#print axioms unique
#print axioms position
#print axioms headSlot
#print axioms bound
#print axioms identified

end Wvn.DagReader
