import VerifiedCut
import CacheEpoch
/- §3.1 item 2. A finite decision procedure for the mathematical
   byte relation in PackFormat. Every comparison uses unbounded
   arithmetic. No file I/O, allocation strategy, compressor or signature
   algorithm is modeled. The digest is an arbitrary function. -/
namespace Wvn.PackRecognition
open PackBytes PackDirectory PackFormat IndexBounds

def fixed (n : Nat) (bs : Bytes) : Option (Block n) :=
  if h : bs.length = n then some ⟨bs,h⟩ else none

def number (n : Nat) (bs : Bytes) : Option (Fin (256^n)) :=
  if h : readLE bs < 256^n then some ⟨readLE bs,h⟩ else none

def kind (tag : Bytes) : Option PackKind :=
  if tag = [1] then some .tree else if tag = [2] then some .data else none

def readFields : List Bytes → Option Footer
  | [m,k,v,n,o,l,d] =>
    if m = magic then
      return ⟨← kind k, ← fixed 3 v, ← number 4 n, ← number 8 o, ← number 8 l, ← fixed 32 d⟩
    else none
  | _ => none

def fromTail (xs : Bytes) := (split footerWidths xs).bind readFields

theorem fixedRound (n : Nat) (v : Block n) : fixed n v.val = some v := by
  simp [fixed,v.property]

theorem numberRound (n : Nat) (v : Fin (256^n)) : number n (putLE n v.val) = some v := by
  simp [number,roundTrip v.isLt,v.isLt]

theorem kindRound (k : PackKind) : kind [byteKind k] = some k := by
  cases k <;> rfl

theorem fromParsed {xs : Bytes} {f : Footer} (parsed : parses xs f) :
    fromTail xs = some f := by
  unfold parses at parsed
  rw [fromTail,parsed]
  simp [fields,readFields,kindRound,fixedRound,numberRound]

def rowOf (xs : Bytes) : Option IndexBounds.Record :=
  match (split rowWidths xs).map (List.map readLE) with
  | some [o,b,u,k] => some ⟨o,b,u,k⟩
  | _ => none

theorem recordRound {b : Bounds} (shape : recognized b)
    {r : IndexBounds.Record} (valid : checked b r) : rowOf (row r).flatten = some r := by
  obtain ⟨_,chunks,values⟩ := rowRead shape valid
  rw [rowOf,chunks,Option.map_some,values]

variable {A : Type}

def vector (width count : Nat) (one : Bytes → Option A) (xs : Bytes) :=
  (split (List.replicate count width) xs).bind (List.mapM one)

theorem entries (encode : A → Bytes) (one : Bytes → Option A) (w : Nat) (items : List A)
    (sizes : ∀ a, a ∈ items → (encode a).length = w)
    (reads : ∀ a, a ∈ items → one (encode a) = some a) :
    (items.map encode).map List.length = List.replicate items.length w ∧
    (items.map encode).mapM one = some items := by
  induction items with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨h,e⟩ := ih (fun x m => sizes _ (.tail a m)) (fun x m => reads _ (.tail a m))
    simp only [List.map_cons,List.length_cons,List.replicate_succ,sizes a (.head _),h,
      List.mapM_cons,reads a (.head _),e]
    exact ⟨True.intro,rfl⟩

theorem vectorRound (encode : A → Bytes) (one : Bytes → Option A) (w : Nat) (items : List A)
    (sizes : ∀ a, a ∈ items → (encode a).length = w)
    (reads : ∀ a, a ∈ items → one (encode a) = some a) :
    vector w items.length one (items.map encode).flatten = some items := by
  obtain ⟨widths,back⟩ := entries encode one w items sizes reads
  rw [vector,(splitExact _ _ _).mpr ⟨widths,rfl⟩]
  exact back

def columns (n : Nat) (xs : Bytes) :=
  let rest := xs.drop 1024
  (vector 32 n (fixed 32) (rest.take (32*n)),
   vector 17 n rowOf (rest.drop (32*n)))

theorem columnsRound {d : Bytes → Block 32} {p : Body} (v : Valid d p) :
    columns p.footer.count.val (directoryBytes p) = (some p.ids,some p.rows) := by
  have table := fanoutSize p.ids
  have ids := dense p.ids Subtype.val 32 (fun a => a.property)
  have readIds := vectorRound Subtype.val (fixed 32) 32 p.ids
    (fun a _ => a.property) (fun a _ => fixedRound _ a)
  have readRows := vectorRound (fun r : IndexBounds.Record => (row r).flatten) rowOf 17 p.rows
    (fun r m => (rowRead (limits v.shape).2.2 (v.records r m)).1)
    (fun r m => recordRound (limits v.shape).2.2 (v.records r m))
  dsimp only [columns,directoryBytes,index]
  rw [List.append_assoc,← table,List.drop_left,v.count,← ids,List.take_left,List.drop_left]
  rw [readIds,← v.parallel]
  exact Prod.ext rfl readRows

local instance (f : Footer) (n : Nat) : Decidable (good f n) := by
  unfold good current
  infer_instance

-- Check the actual length before using a count from the footer. The
-- prefix is accepted only if its canonical directory equals every byte,
-- including the 256 fanout words. The check is specified below.
def reconstruct (raw : Bytes) (f : Footer) : Option Body :=
  if good f raw.length then
    match columns f.count.val (Range.get raw f.offset.val f.indexLen.val) with
    | (some ids,some rs) => some ⟨raw.take f.offset.val,ids,rs,f⟩
    | _ => none
  else none

def candidate (raw : Bytes) : Option Body :=
  (fromTail (Range.get raw (raw.length - 64) 64)).bind (reconstruct raw)

theorem candidateRound {d : Bytes → Block 32} {p : Body} (v : Valid d p) :
    candidate (bytes p) = some p := by
  obtain ⟨tail,idx,_⟩ := inspect v
  have body : (bytes p).take p.footer.offset.val = p.data := by
    rw [bytes,v.atIndex,List.append_assoc,List.take_left]
  rw [candidate,fromParsed tail,Option.bind_some,reconstruct,if_pos v.shape,idx,columnsRound v,body]

theorem withinLength {raw : Bytes} {f : Footer} {p : Body}
    (read : reconstruct raw f = some p) :
    49 * f.count.val + 1088 ≤ raw.length := by
  unfold reconstruct at read
  split at read
  next ok => unfold good at ok; omega
  next => contradiction

local instance (a b : Id) : Decidable (before a b) := by
  unfold before
  infer_instance

local instance (b : Bounds) (r : IndexBounds.Record) : Decidable (checked b r) := by
  unfold checked
  infer_instance

local instance (d : Bytes → Block 32) (p : Body) : Decidable (Valid d p) :=
  decidable_of_iff
    (good p.footer (bytes p).length ∧ p.footer.offset.val = p.data.length ∧
     p.footer.count.val = p.ids.length ∧ p.rows.length = p.ids.length ∧
     p.ids.Pairwise before ∧
     (∀ r, r ∈ p.rows → checked (header p.footer (bytes p).length) r) ∧
     (∀ r ∈ p.rows, compatible p.footer.kind r) ∧ p.rows.Pairwise apart ∧
     p.footer.digest = d (p.data ++ directoryBytes p))
    ⟨fun ⟨a,b,c,e,f,g,t,z,h⟩ => ⟨a,b,c,e,f,g,t,z,h⟩,
     fun v => ⟨v.shape,v.atIndex,v.count,v.parallel,v.sorted,v.records,v.tags,v.separated,v.binds⟩⟩

def recognize (d : Bytes → Block 32) (raw : Bytes) : Option Body :=
  (candidate raw).filter (fun p => decide (Valid d p ∧ bytes p = raw))

variable {d : Bytes → Block 32} {p : Body} {raw : Bytes}

theorem exactInput : recognize d raw = some p ↔ Valid d p ∧ bytes p = raw := by
  rw [recognize,Option.filter_eq_some_iff,decide_eq_true_eq]
  exact ⟨And.right,fun ⟨v,e⟩ => ⟨e ▸ candidateRound v,v,e⟩⟩

theorem failClosed :
    recognize d raw = none ↔ ¬∃ p, Valid d p ∧ bytes p = raw := by
  constructor
  · rintro bad ⟨p,v,same⟩
    rw [exactInput.mpr ⟨v,same⟩] at bad
    contradiction
  · intro impossible
    cases h : recognize d raw with
    | none => rfl
    | some q => exact False.elim (impossible ⟨q,exactInput.mp h⟩)

theorem short (h : raw.length < 1088) : recognize d raw = none := by
  apply failClosed.mpr
  rintro ⟨q,v,rfl⟩
  have shape := v.shape
  unfold good at shape
  omega

theorem badFooter (bad : ¬∃ f, parses (Range.get raw (raw.length - 64) 64) f) :
    recognize d raw = none := by
  apply failClosed.mpr
  rintro ⟨q,v,rfl⟩
  exact bad ⟨_,(inspect v).1⟩

theorem disallowed (candidateFound : candidate raw = some p)
    (bad : ¬ Valid d p ∨ bytes p ≠ raw) : recognize d raw = none := by
  have denied : ¬(Valid d p ∧ bytes p = raw) :=
    fun ok => bad.elim (fun h => h ok.1) (fun h => h ok.2)
  apply failClosed.mpr
  rintro ⟨q,v,rfl⟩
  have eq := Option.some.inj ((candidateRound v).symm.trans candidateFound)
  subst p
  exact denied ⟨v,rfl⟩

theorem inhabited (digest : Bytes → Block 32) :
    recognize digest (bytes (PackUnique.sample digest)) = some (PackUnique.sample digest) :=
  exactInput.mpr ⟨PackUnique.inhabitedFormat _,rfl⟩

-- Translate the window proof on a bare payload to the clipped range on
-- the complete stored object. Index or footer bytes cannot be included
-- in the last payload request, even for an empty or out-of-range slot.
open Windows

def provider (object : Bytes) (payload slot : Nat) :=
  Range.get object (width*slot) (min width (payload - width*slot))

theorem clipped (read : recognize d raw = some p) (slot : Nat) :
    provider raw p.footer.offset.val slot = window p.data slot := by
  obtain ⟨v,rfl⟩ := exactInput.mp read
  rw [provider,Range.get,← List.take_take,← List.drop_take,v.atIndex,bytes,List.append_assoc,
    List.take_left]
  rfl

theorem assembly (read : recognize d raw = some p) {r : IndexBounds.Record}
    (member : r ∈ p.rows) (part : Bytes)
    (received : ∀ i, part[i]? = if i < r.packed then
      (provider raw p.footer.offset.val ((r.offset+i)/width))[(r.offset+i)%width]? else none) :
    part = Range.get raw r.offset r.packed ∧ part.length = r.packed := by
  have eq : part = Range.get p.data r.offset r.packed := by
    apply Windows.frame
    intro i
    rw [received,clipped read]
  obtain ⟨v,rfl⟩ := exactInput.mp read
  obtain ⟨_,_,stored,len,_⟩ := safeFrame v member
  rw [eq,← stored]
  exact ⟨rfl,len⟩

-- The list denotes a mathematical demand for each byte in each row.
-- Normalization and retaining completed entries determine actual calls.
def demand (pack : Nat) (rs : List IndexBounds.Record) : List Need :=
  .index pack :: rs.flatMap fun r =>
    (List.range r.packed).map (fun i => .payload pack (r.offset+i))

theorem oneGeneration (read : recognize d raw = some p) (pack : Nat)
    (seen : List Nat) (rs : List IndexBounds.Record) (selected : ∀ r, r ∈ rs → r ∈ p.rows) :
    (CacheEpoch.starts seen ((demand pack rs).map route)).length ≤ 9 := by
  have v := (exactInput.mp read).1
  apply CacheEpoch.calls seen (demand pack rs) [pack] (fun _ => p.footer.offset.val)
    (fun _ _ => v.shape.1)
  intro n hit
  rcases List.mem_cons.mp hit with rfl | payload
  · exact .head _
  obtain ⟨r,rr,pos⟩ := List.mem_flatMap.mp payload
  obtain ⟨i,less,rfl⟩ := List.mem_map.mp pos
  have iLt := List.mem_range.mp less
  have span := (safeFrame v (selected _ rr)).2.1
  refine ⟨.head _,?_⟩
  change r.offset + i < p.footer.offset.val
  rw [v.atIndex]
  omega

theorem catalog {objects : PackCatalog.Objects} {k : PhysicalKey.Key} {m : Nat}
    (present : PackCatalog.listed d objects k m) :
    ∃ p i r, recognize d (objects k) = some p ∧ PackCatalog.Located d objects k m p i r ∧
      ∀ pack seen, (CacheEpoch.starts seen ((demand pack [r]).map route)).length ≤ 9 := by
  obtain ⟨body,i,r,found⟩ := PackCatalog.locate present
  have read := exactInput.mpr ⟨found.valid,found.content⟩
  refine ⟨body,i,r,read,found,fun pack seen => oneGeneration read pack seen [r] ?_⟩
  intro t hit
  have eq := List.mem_singleton.mp hit
  subst t
  exact List.mem_of_getElem? found.indexed.2

-- Small regression checks, separate from the universal proofs above.
-- The constant digest deliberately supplies no discrimination, so only
-- structural checks can reject the modified directory and offset cases.
private def opaqueDigest (_ : Bytes) : Block 32 := ⟨List.replicate 32 0,by simp⟩
private def accepts (xs : Bytes) := (recognize opaqueDigest xs).isSome
private def exampleOne := PackUnique.sample opaqueDigest
private def exampleTwo := VerifiedCut.witness opaqueDigest
private def one := bytes exampleOne
private def two := bytes exampleTwo
private def malformed : List Bytes :=
  [[],one.take (one.length-1),one ++ [0],
   one.set 4 0,                                  -- wrong first fanout word
   one.set (one.length-64) 0,                    -- magic
   one.set (one.length-56) 0,                    -- unknown Pack kind
   one.set (one.length-55) 0,                    -- version
   one.set (one.length-54) 1,                    -- reserved flag
   one.set (4+1024+32+16) 1,                    -- Tree frame in a DataPack
   two.set (16+1024+64+17) 2,                    -- overlapping payload
   one.set (one.length-52) 0,                    -- count
   one.set (one.length-48) 0,                    -- index offset
   one.set (one.length-40) 0,                    -- index length
   one.set (one.length-1) 1,                     -- expected digest
   one.set (4+1024+32) 4,                        -- offset at the end of payload
   one.set (4+1024+32+8) 0,                      -- empty frame
   one.set (4+1024+32+8) 5,                      -- length exceeds payload
   bytes {exampleTwo with ids := [VerifiedCut.zero,VerifiedCut.zero]},
   bytes {exampleTwo with ids := [VerifiedCut.one,VerifiedCut.zero]}]

#guard one.length == 1141 && two.length == 1202
#guard accepts one && accepts two
#guard malformed.length == 19 && malformed.all (fun xs => !(accepts xs))
#guard [one,two].all fun xs => (List.range xs.length).all (fun n => !(accepts (xs.take n)))

#print axioms fixedRound
#print axioms numberRound
#print axioms kindRound
#print axioms fromParsed
#print axioms recordRound
#print axioms entries
#print axioms vectorRound
#print axioms columnsRound
#print axioms candidateRound
#print axioms withinLength
#print axioms exactInput
#print axioms failClosed
#print axioms short
#print axioms badFooter
#print axioms disallowed
#print axioms inhabited
#print axioms clipped
#print axioms assembly
#print axioms oneGeneration
#print axioms catalog
end Wvn.PackRecognition
