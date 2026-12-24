import QueueAuthority
import LandingGroup

/- PS-WIRE-LOG-05. CommitLanding is a list of positions. Each position
   contains exactly its own earlier Changes in that Branch window. The
   group digest is evaluated separately under each member's algorithm.
   Hash evaluation is the same explicit interface as EntryMerkle. -/
namespace Wvn.QueueCohort
open QueueProjection
open LandingGroup (Window)
open SequenceWire (Digest)
open WireCbor (Data)
open EntryMerkle (Hash evaluate)

structure Position where
  repo : String
  branch : String
  change : String
  revision : Digest
  landing : String
  automatic : Bool
  earlier : List String
  deriving DecidableEq

def writer (w : Window) : Bool :=
  match w.raw with
  | .array [_,_,.array args] => match args.getLast? with
    | some (.array [.nat 2,_]) => true
    | _ => false
  | _ => false

def positions (ws : List Window) := ws.flatMap fun w =>
  w.rows.zipIdx.map fun (x,n) =>
    Position.mk w.branch.1 w.branch.2 x.change x.revision w.groupId (writer w)
      ((w.rows.take n).map LandingGroup.Row.change)

def identifies (p : Position) (x : Row) := same x p.repo p.branch p.change
def lookup (q : List Row) (p : Position) := q.find? (identifies p)
def linked (q : List Row) (p : Position) := (lookup q p).bind Row.group

def input (x : Row) (g : Group) : Option ByteArray := do
  let address ← JournalCbor.encodeAt 32 (.array [.text x.repo,.text x.branch,.text x.change])
  return "wvn-coland-v1".toUTF8.push 0 ++ "M".toUTF8 ++ g.nonce ++ address

def member (h : Hash) (x : Row) : Option Digest := do
  let g ← x.group
  let pre ← input x g
  evaluate h g.commit.alg pre

def tagRaw (d : Digest) := (JournalCbor.encodeAt 32 d.wire).getD ByteArray.empty
def wireOrder (d : Digest) := (tagRaw d).data.toList

def sorted (tags : List Digest) :=
  tags.mergeSort (fun a b => decide (wireOrder a ≤ wireOrder b))

def tagOK (d : Digest) :=
  RecordCbor.digest d.wire && (JournalCbor.encodeAt 32 d.wire).isSome

def groupInput (id : String) (tags : List Digest) : Option ByteArray := do
  guard (2 ≤ tags.length ∧ tags.length ≤ 16 ∧ tags.all tagOK)
  let raw ← JournalCbor.encodeAt 32 (.array [.text id,.array ((sorted tags).map Digest.wire)])
  return "wvn-coland-v1".toUTF8.push 0 ++ "G".toUTF8 ++ raw

def digest (h : Hash) (id : String) (alg : Nat) (xs : List Row) : Option Digest := do
  let tags ← xs.mapM (member h)
  evaluate h alg (← groupInput id tags)

def partners (q : List Row) (ps : List Position) (p : Position) (id : String) :=
  ((ps.filter (fun y => y.landing == p.landing)).filterMap (lookup q)).filter
    (fun x => binding x == some id)

def matchesGroup (h : Hash) (q : List Row) (ps : List Position) (p : Position) (g : Group) :=
  let xs := partners q ps p g.id
  decide (xs.length = g.count ∧ (xs.map Row.repo).Nodup ∧
    xs.all (fun x => (x.group.map Group.count) == some g.count) = true ∧
    digest h g.id p.revision.alg xs = some g.commit)

theorem agile (ok : member h x = some t) :
    ∃ g, x.group = some g ∧ t.alg = g.commit.alg ∧ RecordCbor.digest t.wire = true := by
  simp [member,evaluate,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨g,found,_,_,_,_,valid,rfl⟩ := ok
  exact ⟨g,found,rfl,valid⟩

theorem canonical {id : String} (ok : groupInput id tags = some raw) (m : t ∈ tags) :
    RecordCbor.digest t.wire = true ∧
    ∃ b, JournalCbor.encodeAt 32 t.wire = some b ∧ wireOrder t = b.data.toList := by
  simp [groupInput,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,valid⟩ := ok.1
  obtain ⟨width,has⟩ := Bool.and_eq_true_iff.mp (valid t m)
  obtain ⟨b,key⟩ := Option.isSome_iff_exists.mp has
  exact ⟨width,b,key,by simp [wireOrder,tagRaw,key]⟩

-- Sorting preserves every encoded byte across permutations, including
-- different tag widths and repeated equal byte strings.
local instance : Std.Irrefl (fun (x y : UInt8) => x < y) :=
  ⟨by intros; simp only [UInt8.lt_iff_toNat_lt] at *; omega⟩
local instance : Std.Asymm (fun (x y : UInt8) => x < y) :=
  ⟨by intros; simp only [UInt8.lt_iff_toNat_lt] at *; omega⟩
local instance : Std.Antisymm (fun (x y : UInt8) => ¬ x < y) :=
  ⟨by intros; simp only [UInt8.lt_iff_toNat_lt,← UInt8.toNat_inj] at *; omega⟩
local instance : Std.Total (fun (x y : UInt8) => ¬ x < y) :=
  ⟨by intros; simp only [UInt8.lt_iff_toNat_lt] at *; omega⟩
local instance : Trans (fun (x y : UInt8) => ¬ x < y) (fun (x y : UInt8) => ¬ x < y)
    (fun (x y : UInt8) => ¬ x < y) :=
  ⟨by intros; simp only [UInt8.lt_iff_toNat_lt] at *; omega⟩

theorem ordered (xs : List Digest) :
   ((sorted xs).map wireOrder).Pairwise (· ≤ ·) := by
   refine List.pairwise_map.mpr ?_
   unfold sorted
   refine (List.sorted_mergeSort ?_ ?_ xs).imp (fun h => of_decide_eq_true h)
   · exact fun a b c x y => decide_eq_true (List.le_trans (of_decide_eq_true x) (of_decide_eq_true y))
   · intro a b
     simpa using List.le_total (wireOrder a) (wireOrder b)

theorem oneOrder {xs ys : List Digest} (h : xs.Perm ys) :
    (sorted xs).map tagRaw = (sorted ys).map tagRaw := by
  have p : (sorted xs).Perm (sorted ys) :=
    (List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)
  have e := (p.map wireOrder).eq_of_sorted
    (le := (· ≤ ·)) (fun _ _ _ _ => List.le_antisymm) (ordered _) (ordered _)
  refine (List.map_inj_right (f := fun b : ByteArray => b.data.toList)
    (fun _ _ k => ByteArray.ext (Array.toList_inj.mp k))).mp ?_
  simpa only [List.map_map] using e

theorem tagBlocks {xs : List Digest} (valid : ∀ t ∈ xs, tagOK t = true) :
    (xs.map Digest.wire).mapM (JournalCbor.encodeAt 30) = some (xs.map tagRaw) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have has := (Bool.and_eq_true_iff.mp (valid a (by simp))).2
    obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp has
    have raw : JournalCbor.encodeAt 30 a.wire = some b := h
    simp [List.mapM_cons,raw,ih (fun t m => valid t (by simp [m])),tagRaw,h]

theorem sameInput {xs ys : List Digest} (h : xs.Perm ys) (id : String) :
    groupInput id xs = groupInput id ys := by
  have px : (sorted xs).Perm xs := List.mergeSort_perm _ _
  have py : (sorted ys).Perm ys := List.mergeSort_perm _ _
  have good : xs.all tagOK = ys.all tagOK := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,h.mem_iff]
  unfold groupInput
  by_cases v : ys.all tagOK = true
  · have vx := tagBlocks (xs := sorted xs) fun t m =>
      List.all_eq_true.mp v t (h.mem_iff.mp (px.mem_iff.mp m))
    have vy := tagBlocks (xs := sorted ys) fun t m =>
      List.all_eq_true.mp v t (py.mem_iff.mp m)
    have len : (sorted xs).length = (sorted ys).length :=
      px.length_eq.trans (h.length_eq.trans py.length_eq.symm)
    have elems : JournalCbor.encodeAt 31 (.array ((sorted xs).map Digest.wire)) =
        JournalCbor.encodeAt 31 (.array ((sorted ys).map Digest.wire)) := by
      rw [JournalCbor.encodeAt,JournalCbor.encodeAt]
      simp only [List.length_map,len,vx,vy,oneOrder h]
    simp only [h.length_eq,good]
    rw [JournalCbor.encodeAt,JournalCbor.encodeAt]
    simp only [List.mapM_cons,List.length_cons,elems]
  · simp [good,v,guard]; rfl

theorem exactRoster (ok : matchesGroup h q ps p g = true) :
    let xs := partners q ps p g.id
    xs.length = g.count ∧ (xs.map Row.repo).Nodup ∧
    (∀ x ∈ xs, x.group.map Group.count = some g.count) ∧
    digest h g.id p.revision.alg xs = some g.commit := by
  simpa [matchesGroup] using ok

theorem sameLanding {id : String} (m : x ∈ partners q ps p id) :
    binding x = some id ∧ ∃ y ∈ ps, y.landing = p.landing ∧ lookup q y = some x := by
  obtain ⟨hit,key⟩ := List.mem_filter.mp m
  obtain ⟨y,mem,found⟩ := List.mem_filterMap.mp hit
  exact ⟨eq_of_beq key,y,(List.mem_filter.mp mem).1,
    eq_of_beq (List.mem_filter.mp mem).2,found⟩

theorem everyTag {id : String} (ok : digest h id alg xs = some d) :
    ∃ tags raw, xs.mapM (member h) = some tags ∧ (sorted tags).Perm tags ∧
      groupInput id tags = some raw ∧ evaluate h alg raw = some d := by
  simp [digest,Option.bind_eq_some_iff] at ok
  obtain ⟨tags,opened,raw,bytes,hit⟩ := ok
  exact ⟨tags,raw,opened,List.mergeSort_perm _ _,bytes,hit⟩

theorem wrongRoster (bad : digest h g.id p.revision.alg (partners q ps p g.id) ≠ some g.commit) :
    matchesGroup h q ps p g = false := by simp [matchesGroup,bad]

#print axioms agile
#print axioms canonical
#print axioms ordered
#print axioms oneOrder
#print axioms tagBlocks
#print axioms sameInput
#print axioms exactRoster
#print axioms sameLanding
#print axioms everyTag
#print axioms wrongRoster
end Wvn.QueueCohort
