import RevisionWire
/- sharded WIRE-READ-02. Check Skeletons at the wire boundary, using the
   canonical Tree name order also for the derived skeleton. Distinguish
   an absent root path, a path component, and the empty root Tree.
   Compression and subtree authorization are independent predicates. -/
namespace Wvn.ProjectionWire
open WireCbor WireFields

def child : Data → Bool
  | .array [.text n,.nat 0,.null] => RepoPath.segment n
  | .array [.text n,.nat 1,d] => RepoPath.segment n && octets 32 d
  | _ => false

def name : Data → ByteArray
  | .array [.text n,_,_] => n.toUTF8
  | _ => ByteArray.empty

def skeleton : Data → Bool
  | .array [.nat 1,d,.array xs] =>
    octets 32 d && decide (xs.length ≤ 65536) && xs.all child && RepoPath.check (xs.map name)
  | _ => false

theorem leaf (ok : child (.array [s,.nat 0,k]) = true) : k = .null := by
  cases s <;> cases k <;> simp [child] at ok ⊢

theorem directory (ok : child (.array [s,.nat 1,k]) = true) :
    ∃ digest, k = .bytes digest ∧ digest.size = 32 := by
  cases s <;> cases k <;> simp [child,octets] at ok ⊢
  exact ok.2

theorem names (yes : skeleton (.array [.nat 1,d,.array xs]) = true) :
    (∀ x ∈ xs, child x = true) ∧ (xs.map name).Pairwise (fun a b => a.toList < b.toList) ∧
    ∃ ps, (xs.map name).mapM RepoPath.normalized = some ps ∧ RepoPath.safeSet ps := by
  simp only [skeleton,Bool.and_eq_true,List.all_eq_true] at yes
  exact ⟨yes.1.2,RepoPath.accepted yes.2⟩

-- Single-value alternative used only as a control. The active multipart
-- codec and the nullable root are checked in ProjectedStream.
def frame (zero : Bool) (payload : ByteArray) :=
  match payload.toList with
  | 1::0::1::_ => zero
  | 1::1::1::rest => decide (0 < rest.length)
  | 1::3::1::rest => zero && decide (32 < rest.length)
  | _ => false

def singleValueControl : Data → Bool
  | .array [.flag zero,.text path,.bytes b] =>
    (RepoPath.normalized path.toUTF8).isSome && decide (b.size ≤ maxBlob) && frame zero b
  | _ => false

theorem mixed (h : frame false b = true) :
    ∃ rest, b.toList = 1::1::1::rest ∧ 0 < rest.length := by
  unfold frame at h
  split at h <;> simp at h
  exact ⟨_,by assumption,h⟩

theorem noRoot (z : Bool) (b : ByteArray) :
    singleValueControl (.array [.flag z,.text "",.bytes b]) = false := by rfl

theorem nonempty (ok : singleValueControl (.array [.flag z,.text p,.bytes b]) = true) :
    1 ≤ p.toUTF8.size ∧ b.size ≤ 16777216 := by
  simp [singleValueControl,maxBlob] at ok
  obtain ⟨xs,pr⟩ := Option.isSome_iff_exists.mp ok.1.1
  exact ⟨(RepoPath.decoded pr).2.2.1.1,ok.1.2⟩

-- An authorized snapshot is insufficient to select the fast path
-- observably. The decision must be stable across all hidden edits.
structure Request where
  prefixAllowed : Bool
  hasVisible : Bool
  dictionaryAllowed : Bool

structure Snapshot where
  visible : List Nat
  hasHidden : Bool

def opportunistic (a : Snapshot) := !a.hasHidden && !a.visible.isEmpty

theorem modeObservable :
    let a : Snapshot := ⟨[1],false⟩
    let b : Snapshot := ⟨[1],true⟩
    a.visible = b.visible ∧ opportunistic a ≠ opportunistic b := by decide

def eligible (r : Request) := r.prefixAllowed && r.hasVisible && r.dictionaryAllowed

-- For a partial prefix always transform using only the authorized view.
-- A full prefix needs stable bytes for unchanged content and dictionaries.
def render (r : Request) (encode : List Nat → List UInt8)
    (raw : List UInt8) (s : Snapshot) :=
  if eligible r then (true,raw) else (false,encode s.visible)

theorem independent (equal : a.visible = b.visible)
    (same : eligible r = true → raw = raw') :
    render r fn raw a = render r fn raw' b := by
  cases h : eligible r <;> simp [render,h,equal,same]

theorem restricted {r : Request} (partialPrefix : r.prefixAllowed = false) :
    render r fn raw s = (false,fn s.visible) := by
  simp [render,eligible,partialPrefix]

-- Check log redaction is on both outputs, independently of the exit status.
def logs (allowed : Bool) (id : Option ByteArray) (summary : String) : Option ByteArray × String :=
  if allowed then (id,summary) else (none,"")

theorem hiddenLogs (id id' : Option ByteArray) (a b : String) :
    logs false id a = logs false id' b ∧ logs false id a = (none,"") := ⟨rfl,rfl⟩

#print axioms leaf
#print axioms directory
#print axioms names
#print axioms mixed
#print axioms noRoot
#print axioms nonempty
#print axioms modeObservable
#print axioms independent
#print axioms restricted
#print axioms hiddenLogs
end Wvn.ProjectionWire
