import BundleCompleteness
import CheckedFrame

/- PS-WIRE-JF-01 and PS-WIRE-REL-01. The local verifier uses the selected
   Repository seed, never a hidden Repository's seed. "Bound" is the
   external commitment interface on the authenticated journal. It does
   not grant the verifier a view of undisclosed bytes. -/
namespace Wvn.ScopeDisclosure
open BundleScope EntryMerkle
open WireCbor (Data)
open SequenceWire (Digest)

abbrev Keys := Digest × Digest
abbrev Cell := Slot Data Keys

def tag (hash : Hash) (c : Context) (alg i : Nat) (r : Option String) : Node :=
  (scopeInput c i r).bind (evaluate hash alg)

def allow (hash : Hash) (c : Context) (alg : Nat) (r : Option String) (i : Nat) : Cell → Bool
  | .openEntry e => visible r e
  | .stub (t,_) =>
    match r,tag hash c alg i none,tag hash c alg i r with
    | some _,some global,some own => decide (t ≠ global ∧ t ≠ own)
    | _,_,_ => false

def parse (count : Nat) : Data → Option Cell
  | .array [.nat 0,d] => do
    let k ← LogSchemas.inspect d
    guard (k = 0 ∨ k = 1 ∨ k = 20 → count = 1)
    return .openEntry (← disclose d)
  | .array [.nat 1,.array [t,b]] => do return .stub (← Digest.read t,← Digest.read b)
  | _ => none

def cells (hash : Hash) (c : Context) (a : Nat) (r : Option String) (n : Nat) :
    List Cell → Option (List Node)
  | [] => some []
  | x::xs => do
    guard (allow hash c a r n x)
    let d ← match x with
      | .stub p => leaf hash a n p
      | .openEntry e => entry hash c a n e
    return some d :: (← cells hash c a r (n+1) xs)

def packet (hash : Hash) (r : Option String) (seeds : List (String × ByteArray))
    (raw : ByteArray) : Option (List Cell) := do
  let e ← LogSchemas.envelope (← RecordCbor.decode raw)
  let h ← RecordCbor.decode e.bytes
  guard (0 < e.bytes.size ∧ e.bytes.size ≤ 4096 ∧ LogSchemas.header h = true ∧
    RecordCbor.digest e.kid = true ∧ RecordCbor.signature e.sig = true ∧
    LogSchemas.countOf h = some e.entries.length)
  let f ← CheckedFrame.extract h
  let xs ← e.entries.mapM (parse e.entries.length)
  let ns ← cells hash ⟨f.ordinal,seeds⟩ f.root.alg r 0 xs
  guard (root (parent hash f.root.alg) ns = some (some f.root))
  return xs

variable {hash : Hash} {c : Context} {xs : List Cell}

theorem checked (ok : packet hash r seeds raw = some xs) :
    ∃ e h f ns, RecordCbor.decode raw = some (LogSchemas.Envelope.wire e) ∧
      RecordCbor.decode e.bytes = some h ∧ LogSchemas.countOf h = some e.entries.length ∧
      CheckedFrame.extract h = some f ∧ e.entries.mapM (parse e.entries.length) = some xs ∧
      cells hash ⟨f.ordinal,seeds⟩ f.root.alg r 0 xs = some ns ∧
      root (parent hash f.root.alg) ns = some (some f.root) := by
  simp [packet,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨d,h,e,eq,head,dh,valid,f,hf,_,parsed,ns,cs,auth,rfl⟩ := ok
  rw [LogSchemas.outer eq] at h
  exact ⟨e,head,f,ns,h,dh,valid.2.2.2.2.2,hf,parsed,cs,auth⟩

theorem withheld (ok : allow hash c a r n (.stub (t,b)) = true) :
    ∃ s g own, r = some s ∧ tag hash c a n none = some g ∧
      tag hash c a n r = some own ∧ t ≠ g ∧ t ≠ own := by
  cases r with
  | none => simp [allow] at ok
  | some repo =>
    cases hg : tag hash c a n none <;>
      cases hr : tag hash c a n (some repo) <;> simp [allow,hg,hr] at ok
    simpa [hg,hr] using ok

theorem mustDisclose (ok : allow hash c a r n (.stub (t,b)) = true)
    (bound : tag hash c a n scope = some t) : scope ≠ none ∧ scope ≠ r := by
  obtain ⟨_,_,_,_,g,v,ng,nv⟩ := withheld ok
  constructor
  · rintro rfl
    exact ng (Option.some.inj (bound.symm.trans g))
  · rintro rfl
    exact nv (Option.some.inj (bound.symm.trans v))

inductive Bound (hash : Hash) (c : Context) (a : Nat) :
    Nat → List Item → List Cell → Prop where
  | nil : Bound hash c a n [] []
  | opened : Bound hash c a (n+1) es ss →
      Bound hash c a n (e::es) (.openEntry e :: ss)
  | hidden : tag hash c a n e.scope = some t → Bound hash c a (n+1) es ss →
      Bound hash c a n (e::es) (.stub (t,b) :: ss)

theorem one (ok : cells hash c a r n (s::xs) = some ns) :
    allow hash c a r n s = true ∧ ∃ more, cells hash c a r (n+1) xs = some more := by
  cases s <;> simp [cells,guard,Option.bind_eq_some_iff] at ok <;>
    obtain ⟨hit,_,_,more,tail,_⟩ := ok <;>
    exact ⟨hit,more,tail⟩

def reveal : Cell → Option Item
  | .openEntry e => some e
  | .stub _ => none

-- The disclosure is exactly the projection of the authenticated entries.
-- This statement concerns *outer scopes*, not data inside a visible body.
theorem exactProjection (bound : Bound hash c a n es xs)
    (ok : cells hash c a r n xs = some ns) :
    xs.filterMap reveal = es.filter (visible r) := by
  induction bound generalizing ns with
  | nil => rfl
  | opened _ ih =>
    obtain ⟨hit,_,tail⟩ := one ok
    simp only [allow] at hit
    simp [reveal,hit,ih tail]
  | hidden proof _ ih =>
    obtain ⟨hit,_,tail⟩ := one ok
    obtain ⟨_,_,_,eq,_⟩ := withheld hit
    obtain ⟨ng,nr⟩ := mustDisclose hit proof
    rw [eq] at nr
    rw [List.filter_cons]
    simp [reveal,ih tail,visible,ng,nr,eq]

#print axioms checked
#print axioms withheld
#print axioms mustDisclose
#print axioms one
#print axioms exactProjection

end Wvn.ScopeDisclosure
