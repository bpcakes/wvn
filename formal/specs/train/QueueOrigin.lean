import QueueStop

/- PS-WIRE-TOK-01 and PS-WIRE-LOG-03. A writer cannot turn an
   unlanded stack into an unqualified solo admission by restacking
   onto a landed base. Follow the admitted publication chain, including
   the first caller-authored Revision, using each original kind 6 row. -/
namespace Wvn.QueueOrigin
open SequenceWire (Digest)
open WireCbor (Data)
open EntryMerkle (Hash)
open QueueProjection (Row)

structure Link where
  id : Digest
  base : Option Digest
  previous : Option Digest
  deriving DecidableEq

structure Record where
  repo : String
  change : String
  link : Link

def record (h : Hash) (fetch : QueuePacket.Fetch) (repo change : String) (id : Digest)
    (auto : Bool) : Option Record := do
  let raw ← fetch id 6
  let hdr ← RevisionBasis.fetch h id raw
  guard (hdr.repo = repo ∧ hdr.change = change)
  if !auto then return ⟨repo,change,⟨id,hdr.base,none⟩⟩
  guard (hdr.origin = 3 ∨ hdr.origin = 5)
  let .array (_::_::_::_::.array [p]::_) ← RecordCbor.decode raw | none
  let parent ← Digest.read p
  return ⟨repo,change,⟨id,hdr.base,some parent⟩⟩

def capture (h : Hash) (fetch : QueuePacket.Fetch) : Data → Option (List Record)
  | .array [.text repo,.nat 10,.array (.text c::d::fs)] => do
    return [← record h fetch repo c (← Digest.read d) (QueueStop.writer fs)]
  | _ => some []

def links (xs : List Record) (r c : String) :=
  (xs.filter fun x => x.repo == r && x.change == c).map Record.link

def lookup (xs : List Link) (d : Digest) := xs.find? (fun x => decide (x.id = d))

-- Each writer edge goes back to a strictly earlier publication.
-- The number of records is a sufficient fuel bound. A cycle or
-- missing header cannot yield a successful prefix.
def walk (xs : List Link) : Nat → Digest → Option (List Link)
  | 0,_ => none
  | fuel+1,d => do
    let x ← lookup xs d
    match x.previous with
    | none => return [x]
    | some p => return x :: (← walk xs fuel p)

inductive Path (xs : List Link) : Digest → List Link → Prop
  | caller : lookup xs d = some x → x.previous = none → Path xs d [x]
  | writer : lookup xs d = some x → x.previous = some p →
      Path xs p tail → Path xs d (x::tail)

def bases (xs : List Link) (landed : List Digest) (d : Digest) :=
  (walk xs xs.length d).any fun ys =>
    ys.all fun x => x.base.all fun b => decide (b ∈ landed)

def solo (x : Row) (s : QueueStop.Flags) (enable : Bool) (status : Nat)
    (xs : List Link) (landed : List Digest) :=
  enable && x.parent.isNone && x.group.isNone && !s.blocked && !s.constrained && status != 6 &&
    bases xs landed x.expected

theorem writerEdge (ok : record h f r c d true = some row) :
    ∃ raw hdr p, f d 6 = some raw ∧ RevisionBasis.fetch h d raw = some hdr ∧
      hdr.repo = r ∧ hdr.change = c ∧ (hdr.origin = 3 ∨ hdr.origin = 5) ∧
      row.link = ⟨d,hdr.base,some p⟩ := by
  simp [record,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨raw,get,hdr,got,⟨a,b⟩,orig,_,_,hp⟩ := ok
  split at hp <;> try contradiction
  simp [Option.bind_eq_some_iff] at hp
  obtain ⟨parent,_,rfl⟩ := hp
  exact ⟨raw,hdr,parent,get,got,a,b,by by_cases u : hdr.origin = 3; exact .inl u; exact .inr (orig u),rfl⟩

theorem complete : walk xs n d = some ys ↔ Path xs d ys ∧ ys.length ≤ n := by
  induction n generalizing d ys with
  | zero =>
    simp [walk]
    rintro h rfl
    cases h
  | succ n ih =>
    constructor
    · simp [walk,Option.bind_eq_some_iff]
      intro x found
      split
      · rename_i last
        simp only [Option.some.injEq]
        rintro rfl
        exact ⟨.caller found last,by simp⟩
      · rename_i p next
        simp [Option.bind_eq_some_iff,ih]
        rintro tail path len rfl
        exact ⟨.writer found next path,by simpa using len⟩
    · rintro ⟨path,len⟩
      cases path with
      | caller atD last => simp [walk,atD,last]
      | writer atD next path =>
        have step := ih.mpr ⟨path,by simpa using len⟩
        simp [walk,atD,next,step]

theorem allBases :
    bases xs landed d = true ↔ ∃ ys, (Path xs d ys ∧ ys.length ≤ xs.length) ∧
      ∀ y ∈ ys, ∀ b ∈ y.base, b ∈ landed := by
  simp only [bases,Option.any_eq_true,complete,List.all_eq_true]
  simp [Option.all_eq_true]

theorem direct (hd : lookup xs d = some x) (old : x.base = some b)
    (unlanded : b ∉ landed) : bases xs landed d = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨ys,⟨path,_⟩,all⟩ := allBases.mp ok
  cases path with
  | caller found _ | writer found _ _ =>
    cases Option.some.inj (found.symm.trans hd)
    exact unlanded (all _ (by simp) _ old)

theorem tail (ok : bases xs landed d = true) (hd : lookup xs d = some x)
    (edge : x.previous = some p) : bases xs landed p = true := by
  obtain ⟨ys,⟨path,n⟩,all⟩ := allBases.mp ok
  cases path with
  | caller found last =>
    cases Option.some.inj (found.symm.trans hd)
    rw [last] at edge
    contradiction
  | writer found next path =>
    cases Option.some.inj (found.symm.trans hd)
    cases Option.some.inj (next.symm.trans edge)
    exact allBases.mpr ⟨_,⟨path,by simp at n; omega⟩,fun y m => all y (by simp [m])⟩

theorem necessary (ok : solo x s en code xs done = true) :
    en = true ∧ x.parent = none ∧ x.group = none ∧ s.blocked = false ∧ s.constrained = false ∧ code ≠ 6 ∧
    bases xs done x.expected = true := by
  simpa [solo,and_assoc] using ok

#print axioms writerEdge
#print axioms complete
#print axioms allBases
#print axioms direct
#print axioms tail
#print axioms necessary

end Wvn.QueueOrigin
