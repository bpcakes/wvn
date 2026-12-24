import RawInventory
import TreeReader
/- Recover evidence strictly through the Pack list on this entry.
   This evaluator covers raw whole-file / Tree / RevisionHeader inventories.
   Unsupported representations return none, never a proof of absence. -/
namespace Wvn.EvidenceCut
open WireCbor RawInventory

structure View where
  digest : Hash
  rows : List Member

def openPins (d : Hash) (store : List Pack) (pins : Data) : Option View := do
  return ⟨d,← inventory d store pins⟩

theorem present (h : one d store p = some xs) :
    ∃ pack ∈ store, authenticated d pack p = some xs := by
  unfold one at h
  split at h
  · simp [Option.bind_eq_some_iff] at h
    obtain ⟨pack,found,yes⟩ := h
    exact ⟨pack,List.mem_of_find?_eq_some found,yes⟩
  · contradiction

theorem covered (ok : openPins d store (.array ps) = some v) (hit : m ∈ v.rows) :
    ∃ p ∈ ps, ∃ pack ∈ store, ∃ xs, authenticated d pack p = some xs ∧
      m ∈ xs ∧ d (input m) = m.id := by
  simp [openPins,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,read,rfl⟩ := ok
  obtain ⟨rows,done,rfl⟩ := enumerated read
  obtain ⟨xs,inside,member⟩ := List.mem_flatten.mp hit
  have entry : ∃ p ∈ ps, one d store p = some xs := by
    clear hit member read
    induction ps generalizing rows with
    | nil => simp at done; subst rows; simp at inside
    | cons a t ih =>
      simp [List.mapM_cons,Option.bind_eq_some_iff] at done
      obtain ⟨z,hd,zs,tl,rfl⟩ := done
      rcases List.mem_cons.mp inside with eq|lt
      · exact ⟨a,.head _,eq ▸ hd⟩
      · obtain ⟨p,h,yes⟩ := ih zs tl lt
        exact ⟨p,List.mem_cons_of_mem _ h,yes⟩
  obtain ⟨p,pin,read⟩ := entry
  obtain ⟨pack,located,valid⟩ := present read
  exact ⟨p,pin,pack,located,xs,valid,member,(committed valid).2.2 _ member⟩

def lookup (v : View) (k : Nat) (key : ByteArray) :=
  (v.rows.find? (fun m => decide (m.kind = k ∧ m.id = key))).map Member.raw

theorem selected (h : lookup v k key = some raw) :
    ∃ m ∈ v.rows, m.kind = k ∧ m.id = key ∧ m.raw = raw := by
  obtain ⟨m,hit,rfl⟩ := Option.map_eq_some_iff.mp h
  have yes := List.find?_some hit
  exact ⟨m,List.mem_of_find?_eq_some hit,(of_decide_eq_true yes).1,
    (of_decide_eq_true yes).2,rfl⟩

def whole (v : View) (b r : ByteArray) (c : Bool) (n : Nat) :=
  TreeWire.file b r c n && !c && (lookup v 3 b).any (fun bytes => decide (bytes.size = n))

theorem stored (ok : whole v b r c n = true) :
    c = false ∧ r = b ∧ n ≤ 262144 ∧ ∃ m ∈ v.rows, m.kind = 3 ∧ m.id = b ∧ m.raw.size = n := by
  simp [whole] at ok
  obtain ⟨⟨file,raw⟩,someBytes⟩ := ok
  have small : n ≤ 262144 := by
    apply Nat.le_of_not_gt
    intro large
    have := TreeWire.manifest file (by omega)
    exact Bool.false_ne_true (raw.symm.trans this)
  refine ⟨raw,(TreeWire.whole file small).2,small,?_⟩
  cases eq : lookup v 3 b with
  | none => simp [eq] at someBytes
  | some bytes =>
    obtain ⟨m,hit,k,key,rfl⟩ := selected eq
    exact ⟨m,hit,k,key,by simpa [eq] using someBytes⟩

def leaf (v : View) : Data → Bool
  | .array [.nat 0,.array [.bytes b,.bytes r,.flag c,_,.nat n]] => whole v b r c n
  | .array [.nat 1,_] | .array [.nat 3,_] => true
  | _ => false

def treeStore (v : View) : TreeReader.Store :=
  ⟨v.digest,lookup v 1⟩

def closedTree (v : View) (id : ByteArray) : Bool :=
  (TreeReader.read (treeStore v) id).any fun t =>
    !t.node.conflict && t.rows.all fun row => leaf v row.2

theorem entire (yes : closedTree v key = true) :
    ∃ t, TreeReader.read (treeStore v) key = some t ∧ t.node.conflict = false ∧
      ∀ p x, (p,x) ∈ t.rows → leaf v x = true := by
  unfold closedTree at yes
  cases eq : TreeReader.read (treeStore v) key with
  | none => simp [eq] at yes
  | some t =>
    simp [eq,List.all_eq_true] at yes
    exact ⟨t,rfl,yes⟩

def revision (v : View) (repo : String) (key root : ByteArray) : Option Data := do
  let raw ← lookup v 6 key
  guard (RevisionWire.binds v.digest repo key raw)
  let doc ← ProtocolCbor.read raw
  let .array [_,_,_,_,_,.map edits,.bytes t,_,_,_,_,_] := doc | none
  guard (t = root ∧ closedTree v root = true ∧
    (edits.flatMap (BonsaiWire.uses ∘ Prod.snd)).all (fun id => (lookup v 3 id).isSome) = true)
  return doc

theorem header (ok : revision v repo key root = some doc) :
    ∃ raw, lookup v 6 key = some raw ∧ RevisionWire.binds v.digest repo key raw = true ∧
      ProtocolCbor.Canonical raw doc ∧ closedTree v root = true := by
  simp [revision,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨raw,hit,auth,d,body,more⟩ := ok
  split at more
  · simp [Option.bind_eq_some_iff] at more
    obtain ⟨⟨_,closed,_⟩,rfl⟩ := more
    exact ⟨raw,hit,auth,ProtocolCbor.exact.mp body,closed⟩
  · contradiction

def signed (v : View) (domain : Domain) (key : ByteArray) :=
  (v.rows.find? (signedBlob v.digest domain key)).map Member.raw

theorem signatureBytes {domain : Domain} (yes : signed v domain key = some bytes) :
    ∃ m ∈ v.rows, m.kind = 3 ∧ m.raw = bytes ∧
      ∃ raw sig, ProtocolCbor.Canonical bytes (.array [.bytes raw,.bytes sig]) ∧
        sig.size = 64 ∧ v.digest (preimage domain raw) = key := by
  obtain ⟨m,hit,rfl⟩ := Option.map_eq_some_iff.mp yes
  obtain ⟨k,proof⟩ := signedRequired (List.find?_some hit)
  exact ⟨m,List.mem_of_find?_eq_some hit,k,rfl,proof⟩

#print axioms present
#print axioms covered
#print axioms selected
#print axioms stored
#print axioms entire
#print axioms header
#print axioms signatureBytes
end Wvn.EvidenceCut
