import WriterAuthority
/- PS-MUT-00(3), PS-WIRE-JF-01 and PS-WIRE-LOG-01. The observable
   winner is the verified object at the offered ordinal. Receipt of
   AlreadyExists alone says nothing about which standby joined.
   Keys may change between successive cuts. -/
namespace Wvn.EpochOwner
open CheckedFrame WriterAuthority
open SequenceWire (Digest)
variable {hash : EntryMerkle.Hash} {verify : SignatureBinding.Verify}
open LogOrder (Cursor)

inductive Response where
  | committed
  | passive
  | halted
  deriving DecidableEq

def resolvePut (standby : Bool) (mine : Digest) (winning : Option Digest) :=
  if winning = some mine then Response.committed
  else if standby then .passive else .halted

theorem winner :
    resolvePut candidate mine response = .committed ↔ response = some mine := by
  cases candidate <;> simp [resolvePut]

theorem miss (diff : actual ≠ some mine) :
    resolvePut true mine actual = .passive ∧ resolvePut false mine actual = .halted := by
  simp [resolvePut,diff]

theorem oneDigest (first : resolvePut standby x same = .committed)
    (second : resolvePut other y same = .committed) : x = y := by
  exact Option.some.inj ((winner.mp first).symm.trans (winner.mp second))

-- Distinct accepted headers have distinct authenticated commitments
-- at this trust interface. FrameDigest binds the header, not signature bytes.
def Binding (hash : EntryMerkle.Hash) :=
  ∀ a b x y, read hash a = some x → read hash b = some y →
    x.id = y.id → x.data.head = y.data.head

theorem oneNode {x y : Verified} (bound : Binding hash)
    (readX : read hash s = some x) (readY : read hash t = some y)
    (first : resolvePut true x.id actual = .committed)
    (second : resolvePut true y.id actual = .committed) :
    x.fields.writer = y.fields.writer ∧ x.fields.epoch = y.fields.epoch := by
  have eq := bound _ _ _ _ readX readY (oneDigest first second)
  have f := (checked readX).2.1
  rw [eq,(checked readY).2.1] at f
  simp [Option.some.inj f]

def extend (hash : EntryMerkle.Hash) (verify : SignatureBinding.Verify)
    (pre : Pre) (cursor : Cursor) (src : Source) (standby : Bool) (actual : Option Digest) := do
  let (v,t) ← WriterAuthority.step hash verify pre cursor src
  guard (standby = decide (v.data.tags = [1]))
  let result := resolvePut standby v.id actual
  return (result, if result = Response.committed then t else cursor)

theorem noCommit (ok : extend hash verify pre cursor src candidate result = some (outcome,t))
    (lost : outcome ≠ .committed) : t = cursor := by
  simp only [extend,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨v,u⟩,_,_,_,hout⟩ := ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hout)
  exact if_neg lost

theorem confirmed (ok : extend hash verify pre cursor src candidate result = some (.committed,t)) :
    ∃ v, WriterAuthority.step hash verify pre cursor src = some (v,t) ∧
      candidate = decide (v.data.tags = [1]) ∧ result = some v.id ∧
      t.len = cursor.len+1 ∧ t.last = some (key v.id) := by
  simp only [extend,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨v,u⟩,h,z,g,hout⟩ := ok
  obtain ⟨hwin,hu⟩ := Prod.mk.inj (Option.some.inj hout)
  rw [if_pos hwin] at hu
  change u = t at hu
  subst u
  have facts := LogOrder.onTip (WriterAuthority.ordered h).2.1
  exact ⟨v,h,by split at g <;> first | assumption | contradiction,
    winner.mp hwin,facts.2.2.1,facts.2.2.2.2.1⟩

-- A sequence of verified objects sharing the out-of-band anchor.
-- Each next resolver sees precisely the writer installed at the last cut.
inductive Trail (hash : EntryMerkle.Hash) (verify : SignatureBinding.Verify) (anchor : Digest) :
    Cursor → Option String → List Verified → Prop where
  | nil : Trail hash verify anchor c node []
  | cons {c node keys raw v d vs}
      (admit : WriterAuthority.step hash verify ⟨node,keys,anchor⟩ c raw = some (v,d))
      (rest : Trail hash verify anchor d (some v.fields.writer) vs) :
      Trail hash verify anchor c node (v::vs)

theorem inherited {v : Verified}
    (admit : WriterAuthority.step hash verify p c src = some (v,t)) (live : 0 < c.len) :
    c.epoch ≤ v.fields.epoch ∧ (c.epoch = v.fields.epoch → p.node = some v.fields.writer) := by
  obtain ⟨_,ord,_,k,auth⟩ := WriterAuthority.ordered admit
  obtain ⟨_,vk,res,_⟩ := WriterAuthority.verified auth
  have n : v.fields.ordinal = c.len := (LogOrder.onTip ord).1
  have ep : t.epoch = v.fields.epoch := (LogOrder.onTip ord).2.2.2.2.2.1
  rcases LogOrder.handover ord live with ⟨_,_,inc,_⟩|⟨nc,_,same⟩
  · omega
  · have owner := (WriterAuthority.prefixKey res (by omega)).2.2
    exact ⟨by omega,fun _ => owner (fun eq => nc (by change 1 ∈ v.data.tags; simp [eq]))⟩

theorem suffix (chain : Trail hash verify anchor c node xs)
    (live : 0 < c.len) (member : y ∈ xs) :
    c.epoch ≤ y.fields.epoch ∧ (c.epoch = y.fields.epoch → node = some y.fields.writer) := by
  induction chain with
  | nil => simp at member
  | @cons c node keys raw v d vs admit rest ih =>
    have h := inherited admit live
    rcases List.mem_cons.mp member with rfl|later
    · exact h
    · have h' := LogOrder.onTip (WriterAuthority.ordered admit).2.1
      have ep : d.epoch = v.fields.epoch := h'.2.2.2.2.2.1
      have g := ih (by have := h'.2.2.1; omega) later
      exact ⟨by omega,fun e => (h.2 (by omega)).trans (g.2 (by omega))⟩

theorem oneOwner (chain : Trail hash verify anchor c node xs) :
    xs.Pairwise fun x y => x.fields.epoch = y.fields.epoch → x.fields.writer = y.fields.writer := by
  induction chain with
  | nil => exact List.Pairwise.nil
  | @cons c node keys raw v d vs admit rest ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih⟩
    intro y mem eq
    have facts := LogOrder.onTip (WriterAuthority.ordered admit).2.1
    have len : 0 < d.len := by have := facts.2.2.1; omega
    exact Option.some.inj ((suffix rest len mem).2 (facts.2.2.2.2.2.1.trans eq))

#print axioms winner
#print axioms miss
#print axioms oneDigest
#print axioms oneNode
#print axioms noCommit
#print axioms confirmed
#print axioms inherited
#print axioms suffix
#print axioms oneOwner

end Wvn.EpochOwner
