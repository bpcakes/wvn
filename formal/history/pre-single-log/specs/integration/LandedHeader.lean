import RevisionWire
import CommitWire
/- sharded WIRE-REP-03 and sharded WIRE-TREE-03. Resolve each header through
   the authenticated member table of a TreePack named by this entry.
   The original bytes, including descriptions and provenance, must be
   recoverable with no lookup in a newer SQLite image. -/
namespace Wvn.LandedHeader
open WireCbor

structure Identity where
  change : String
  base : Option ByteArray
  tree : ByteArray
  tip : Bool
  deriving DecidableEq

structure Wanted where
  id : ByteArray
  identity : Identity

def target (d : Data) : Option Wanted := do
  let row ← CommitWire.item d
  let .array [.text c,_,_,_,_,_,_,.bytes tree,_,_] := d | none
  return ⟨row.revision,c,row.base,tree,row.tip⟩

def extract : Data → Option Identity
  | .array [_,_,.text c,b,_,_,.bytes tree,.flag tip,_,_,_,_] =>
    return ⟨c,← CommitWire.parent b,tree,tip⟩
  | _ => none

def aligns (digest : ByteArray → ByteArray) (repo : String)
    (w : Wanted) (raw : ByteArray) :=
  RevisionWire.binds digest repo w.id raw &&
    decide ((ProtocolCbor.read raw).bind extract = some w.identity)

theorem binding (ok : aligns digest repo w raw = true) :
    w.id = digest (preimage .revision raw) ∧ ∃ x, ProtocolCbor.Canonical raw x ∧
      RevisionWire.header x = true ∧ extract x = some w.identity := by
  simp only [aligns,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨id,v,rest,syntaxOK,valid⟩ := RevisionWire.authenticated ok.1
  refine ⟨id,_,syntaxOK,valid,?_⟩
  simpa [ProtocolCbor.exact.mpr syntaxOK] using ok.2

-- The untrusted candidate bytes and the digest result are separate
-- inputs. Equal raw bytes cannot satisfy two divergent journal entries.
theorem consistent (a : aligns digest repo u raw = true) (b : aligns digest repo v raw = true) :
    u.id = v.id ∧ u.identity = v.identity := by
  refine ⟨(binding a).1.trans (binding b).1.symm,?_⟩
  simp only [aligns,Bool.and_eq_true,decide_eq_true_eq] at a b
  exact Option.some.inj (a.2.symm.trans b.2)

structure Pin where
  repo : String
  key : String
  member : ByteArray
  kind : Nat
  raw : ByteArray

def pinKey (repo : String) (key : String) : Data → Bool
  | d@(.array [.text s,.text r,_,.nat 1,_,_,_,_]) =>
    PackWire.metadata d && decide (s = key ∧ r = repo)
  | _ => false

def found (digest : ByteArray → ByteArray) (repo : String) (packs : List Data)
    (w : Wanted) (pin : Pin) :=
  decide (pin.kind = 6 ∧ pin.repo = repo ∧ pin.member = w.id) &&
    packs.any (pinKey repo pin.key) && aligns digest repo w pin.raw

def backed (digest : ByteArray → ByteArray) (repo : String) (record : Data)
    (pins : List Pin) :=
  (CommitWire.read record).isSome &&
  match record with
  | .array [_,_,_,_,_,_,.array items,.array packs,_,_,_] => items.all fun row =>
    (target row).any fun w => pins.any (found digest repo packs w)
  | _ => false

theorem all (ok : backed digest repo
    (.array [l,b,a,s,n,t,.array items,.array packs,p,u,c]) pins = true)
    (hit : entry ∈ items) :
    ∃ w pin, target entry = some w ∧ pin ∈ pins ∧ pin.kind = 6 ∧ pin.repo = repo ∧
      pin.member = w.id ∧ (∃ pack ∈ packs, pinKey repo pin.key pack = true) ∧
      aligns digest repo w pin.raw = true := by
  simp only [backed,Bool.and_eq_true,List.all_eq_true] at ok
  have yes := ok.2 entry hit
  cases eq : target entry with
  | none => simp [eq] at yes
  | some w =>
    simp [eq,found] at yes
    obtain ⟨pin,present,⟨⟨kind,repo,member⟩,key⟩,linked⟩ := yes
    exact ⟨w,pin,rfl,present,kind,repo,member,key,linked⟩

theorem lossless (ok : backed digest repo record pins = true) :
    ∃ base items, CommitWire.read record = some (base,items) ∧
      CommitWire.Linked base items ∧ (items.filter CommitWire.Item.tip).length = 1 := by
  simp only [backed,Bool.and_eq_true] at ok
  obtain ⟨⟨base,items⟩,hit⟩ := Option.isSome_iff_exists.mp ok.1
  exact ⟨base,items,hit,(CommitWire.window hit).2.2⟩

#print axioms binding
#print axioms consistent
#print axioms all
#print axioms lossless
end Wvn.LandedHeader
