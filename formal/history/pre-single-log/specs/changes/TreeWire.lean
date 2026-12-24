import ChunkWire
import RepoPath
/- sharded WIRE-TREE-01. This reader checks one canonical Tree. Linkage to
   nonempty children, chunk lists and hashes is verified separately.
   Preserve multiplicity in sorted algebraic sides. Include a Submodule
   in either the base or a positive side in the flag rollup. -/
namespace Wvn.TreeWire
open WireCbor WireFields

def file (b r : ByteArray) (chunked : Bool) (n : Nat) : Bool :=
  decide (b.size = 32 ∧ r.size = 32 ∧ n < JournalFrame.maxSQL ∧
    if n ≤ ChunkWire.threshold then chunked = false ∧ r = b else chunked = true)

theorem whole (ok : file b r chunked n = true) (small : n ≤ 262144) :
    chunked = false ∧ r = b := by
  simpa [ChunkWire.threshold,small] using (of_decide_eq_true ok).2.2.2

theorem manifest (ok : file b r chunked n = true) (large : 262145 ≤ n) :
    chunked = true := by
  have above : ¬ n ≤ 262144 := by omega
  simpa [ChunkWire.threshold,above] using (of_decide_eq_true ok).2.2.2

def linked (digest : ByteArray → ByteArray) (b r raw : ByteArray) (n : Nat) : Bool :=
  (ChunkWire.parse raw).any fun m =>
    decide (r = digest (preimage .chunkManifest raw) ∧ m.whole = b ∧ m.size = n)

theorem manifestLink (ok : linked digest b r raw n = true) :
    ∃ m : ChunkWire.Manifest, ProtocolCbor.Canonical raw m.wire ∧ ChunkWire.good m = true ∧
      r = digest (preimage .chunkManifest raw) ∧ m.whole = b ∧ m.size = n := by
  unfold linked at ok
  cases h : ChunkWire.parse raw with
  | none => simp [h] at ok
  | some m =>
    obtain ⟨syntaxOK,good⟩ := ChunkWire.accepts.mp h
    exact ⟨m,syntaxOK,good,by simpa [h] using ok⟩

def target (bs : ByteArray) := decide (1 ≤ bs.size ∧ bs.size ≤ 4096)

def term : Data → Bool
  | .array [.nat 0,.array [.bytes b,.bytes r,.flag c,.flag _,.nat n]] => file b r c n
  | .array [.nat 1,.array [.bytes t]] => target t
  | .array [.nat 2,.array [oid]] => octets 20 oid
  | _ => false

def moduleTerm : Data → Bool
  | .array [.nat 2,_] => true
  | _ => false

def side : Data → Bool
  | .array [t,.array [change,revision,line,context]] =>
    term t && segmentId change && octets 32 revision && u32 line && text 0 256 context
  | _ => false

def sideTerm : Data → Data
  | .array [t,_] => t
  | _ => .null

theorem sideFields (ok : side d = true) :
    term (sideTerm d) = true ∧
    ∃ c rev line ctx, d = .array [sideTerm d,.array [c,rev,line,ctx]] ∧
      segmentId c = true ∧ octets 32 rev = true ∧ u32 line = true ∧ text 0 256 ctx = true := by
  fun_cases side d <;> simp [side,sideTerm,and_assoc] at ok ⊢
  exact ok

def sortedSides (xs : List Data) :=
  (xs.mapM (encodeAt 16)).any (adjacent fun a b => decide (a.toList ≤ b.toList))

def conflict (base : Data) (sides : List Data) :=
  opt term base && decide (2 ≤ sides.length ∧ sides.length ≤ 16) &&
    sides.all side && sortedSides sides

theorem checkedSides (ok : conflict base xs = true) :
    opt term base = true ∧ (2 ≤ xs.length ∧ xs.length ≤ 16) ∧ (∀ t ∈ xs, side t = true) ∧
    ∃ bs : List ByteArray, xs.mapM (encodeAt 16) = some bs ∧
      adjacent (fun a b => decide (a.toList ≤ b.toList)) bs = true := by
  simp [conflict,sortedSides] at ok
  obtain ⟨⟨⟨t,sz⟩,s⟩,r⟩ := ok
  refine ⟨t,sz,s,?_⟩
  cases h : xs.mapM (encodeAt 16) with
  | none => simp [h] at r
  | some bs => exact ⟨bs,rfl,by simpa [h] using r⟩

def entry : Data → Bool
  | .array [.nat 0,.array [.bytes b,.bytes r,.flag c,.flag _,.nat n]] => file b r c n
  | .array [.nat 1,.array [.bytes t]] => target t
  | .array [.nat 2,.array [d,.flag _,.flag _]] => octets 32 d
  | .array [.nat 3,.array [oid]] => octets 20 oid
  | .array [.nat 4,.array [base,.array sides]] => conflict base sides
  | _ => false

def row : Data → Bool
  | .array [.text n,e] => RepoPath.segment n && entry e
  | _ => false

def name : Data → ByteArray
  | .array [.text s,_] => s.toUTF8
  | _ => ByteArray.empty

def value : Data → Data
  | .array [_,e] => e
  | _ => .null

def hasConflict : Data → Bool
  | .array [.nat 2,.array [_,.flag c,_]] => c
  | .array [.nat 4,_] => true
  | _ => false

def hasSubmodule : Data → Bool
  | .array [.nat 2,.array [_,_,.flag s]] => s
  | .array [.nat 3,_] => true
  | .array [.nat 4,.array [base,.array sides]] => moduleTerm base || sides.any (moduleTerm ∘ sideTerm)
  | _ => false

def valid (root : Bool) : Data → Bool
  | .array [.nat 1,.flag c,.flag m,.array rows] =>
    decide (rows.length ≤ 65536 ∧ (root = true ∨ 0 < rows.length) ∧
       c = rows.any (hasConflict ∘ value) ∧ m = rows.any (hasSubmodule ∘ value)) &&
      rows.all row && RepoPath.check (rows.map name)
  | _ => false

theorem localFacts (ok : valid root (.array [.nat 1,.flag c,.flag m,.array rows]) = true) :
    rows.length ≤ 65536 ∧ (root = true ∨ 0 < rows.length) ∧
    c = rows.any (hasConflict ∘ value) ∧ m = rows.any (hasSubmodule ∘ value) ∧
    (∀ x ∈ rows, row x = true) ∧ RepoPath.check (rows.map name) = true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  exact ⟨ok.1.1.1,ok.1.1.2.1,ok.1.1.2.2.1,ok.1.1.2.2.2,ok.1.2,ok.2⟩

theorem noEmptyChild (c s : Bool) :
    valid false (.array [.nat 1,.flag c,.flag s,.array []]) = false := by simp [valid]

theorem emptyRoot :
    valid true (.array [.nat 1,.flag c,.flag s,.array []]) = true ↔
      c = false ∧ s = false := by
  have nil : RepoPath.check [] = true := by
    rw [RepoPath.checkExact]
    exact ⟨List.Pairwise.nil,[],rfl,List.Pairwise.nil,List.Pairwise.nil⟩
  simp [valid,nil]

theorem exactFlags (h : valid root (.array [.nat 1,.flag c,.flag m,.array rows]) = true) :
    (c = true ↔ ∃ x ∈ rows, hasConflict (value x) = true) ∧
    (m = true ↔ ∃ x ∈ rows, hasSubmodule (value x) = true) := by
  obtain ⟨_,_,a,b,_⟩ := localFacts h
  simp [a,b]

theorem uniqueNames (h : valid root (.array [.nat 1,.flag c,.flag m,.array rows]) = true) :
    (rows.map name).Pairwise (fun a b => a.toList < b.toList) ∧
    ∃ names, (rows.map name).mapM RepoPath.normalized = some names ∧ RepoPath.safeSet names :=
  RepoPath.accepted (localFacts h).2.2.2.2.2

#print axioms whole
#print axioms manifest
#print axioms manifestLink
#print axioms sideFields
#print axioms checkedSides
#print axioms localFacts
#print axioms noEmptyChild
#print axioms emptyRoot
#print axioms exactFlags
#print axioms uniqueNames
end Wvn.TreeWire
