import IdentityHistory
import ControlAccess

/- PS-CORE-04, PS-WIRE-TOK-01 and PS-WIRE-LOG-01..06. Derive a
   permanent index from canonical entries of the authenticated full
   journal. Physical pins reference existing Packs. Added Packs allocate
   an incarnation. Holder keys embedded in a token are verification
   material and do not enroll a new authority. Revocation, checkpoint
   and retirement have no inverse operation in this index. -/
namespace Wvn.IdentityIndex
open WireCbor (Data)
open IdentityHistory
open SequenceWire (Digest)
open LogReplay (replay)

def entity (p : String) := allocate (.entity p)
def enroll (k : Digest) := allocate (.key k)

def bootstrap : List Data → Option History
  | [.text p,_,a,_,.text i,b,_,.text w,c,_] =>
    return [entity p,enroll (← Digest.read a),entity i,enroll (← Digest.read b),
      entity w,enroll (← Digest.read c)]
  | _ => none

def control : Nat → Data → Option History
  | 2,.array [.text r,_,_] => some [entity r]
  | 3,.array [.text p,_,_,initial] =>
    return entity p :: (← ControlAccess.added initial).toList.map enroll
  | 4,.array [_,fresh,_] => return (← ControlAccess.added fresh).toList.map enroll
  | 5,.array [_,.array [.text id,d,_]] => return [entity id,enroll (← Digest.read d)]
  | 6,.array [.text id,d,_,_,_] => return [entity id,enroll (← Digest.read d)]
  | 7,_ | 8,_ => some []
  | _,_ => none

def token : Data → Option Event
  | .array [.bytes bs,_] => do
    let g ← DelegatedGrant.extract bs
    return presented g.id bs
  | _ => none

def caller : Data → Option History
  | .array [.nat 1,.array [.array xs,_,_]] => xs.mapM token
  | .array [.nat 0,_] | .array [.nat 2,_] => some []
  | _ => none

def client (fs : List Data) : Option History := do caller (← fs.getLast?)

def vote : Data → Option History
  | .array [_,.array [.nat 1,.array [.array xs,_]],_] => xs.mapM token
  | .array [_,.array [.nat 0,_],_] => some []
  | _ => none

def approved : Data → Option History
  | .array (_::a::_) => vote a
  | _ => none

def pack : Data → Option Event
  | .array (.text k::.text repo::_::_::.nat category::_) => do
    let (_,inc) ← PackWire.parts k repo category
    guard (RecordCbor.fixed inc)
    return allocate (.pack inc)
  | _ => none

def allocations (fs : List Data) (n : Nat) : Option History := do
  let .array metas ← fs[n]? | none
  metas.mapM pack

def completion (n : Nat) (group : String) (fs : List Data) (items : List Data) :
    Option History := do
  let approvals ← items.mapM approved
  return landing group n :: (approvals.flatten ++ (← client fs))

def inspect (n : Nat) (v : Data) : Option History := do
  let t ← LogSchemas.inspect v
  let .array [scope,_,.array fs] := v | none
  match t,fs with
  | 0,_ => bootstrap fs
  | 1,_ | 9,_ | 13,_ | 18,[.nat 1,_] => some []
  | 10,_ => return (← allocations fs 7) ++ (← client fs)
  | 11,_ | 15,_ | 16,_ => client fs
  | 12,voteRecord::_ => vote voteRecord
  | 14,_ => allocations fs 5
  | 17,.text group::.array (_::_::_::_::_::.array items::_)::_ => completion n group fs items
  | 18,[.nat 0,.array args] => do
    let .array (_::_::.text rel::_)::_ := args | none
    return allocate (.release rel) :: (← client args)
  | 19,[_,.array args] => client args
  | 20,_ => allocations fs 1
  | 21,[_,_,_,_,.array metas,_,_,auth] => do
    let grants ← match auth with
      | .null => some []
      | .array [.array xs,_,_] => xs.mapM token
      | _ => none
    return (← metas.mapM pack) ++ grants
  | _,[op] => do
    let (_,payload) ← SlotAuthority.command (← SequenceWire.readString scope) t op
    control t payload
  | _,_ => none

def slot (n : Nat) (raw : ByteArray) : Option History :=
  (RecordCbor.decode raw).bind (inspect n)

def batch (n : Nat) (es : List ByteArray) : Option History := do
  guard (1 ≤ es.length ∧ es.length ≤ 64)
  return (← es.mapM (slot n)).flatten

def events (proof : List (List ByteArray)) : Option History := do
  let fs ← proof.zipIdx.mapM fun (es,n) => batch n es
  return fs.flatten

def check (proof : List (List ByteArray)) : Option History := do
  let rows ← events proof
  let h ← replay step [] rows
  return h.reverse

theorem exactInput (decoded : events proof = some xs) :
    (check proof).isSome = true ↔ xs.reverse.Pairwise agrees := by
  rw [← IdentityHistory.exact]
  simp [check,decoded]
  cases replay step [] xs <;> rfl

theorem exactOutput (decoded : events proof = some xs)
    (ok : check proof = some ys) : ys = xs := by
  simp only [check,decoded,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,eq,h,good,done⟩ := ok
  cases eq
  have eq := (accepted good).1
  simpa [eq] using (Option.some.inj done).symm

theorem noRecycle (decoded : events proof = some (xs ++ allocate k :: ys))
    (old : e ∈ xs) (same : e.1 = k) : check proof = none := by
  unfold check
  rw [decoded]
  simp [neverAgain old same]

theorem birthInGroup (ok : completion n group fs items = some xs) : landing group n ∈ xs := by
  simp [completion,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  exact List.mem_cons_self

theorem loggedGrant (read : token (.array [.bytes bs,sig]) = some e)
    (resolved : DelegatedGrant.extract bs = some g) : e = presented g.id bs := by
  simpa [token,resolved,eq_comm] using read

theorem cannotReEnroll (d : Digest) :
    replay step s (xs ++ enroll d :: mid ++ enroll d :: ys) = none := by
  apply neverAgain (e := enroll d) _ rfl
  simp

theorem addedAtMostOnce (id : String) :
    replay step s (xs ++ allocate (.pack id) :: mid ++ allocate (.pack id) :: ys) = none := by
  apply neverAgain (e := allocate (.pack id)) _ rfl
  simp

#print axioms exactInput
#print axioms exactOutput
#print axioms noRecycle
#print axioms birthInGroup
#print axioms loggedGrant
#print axioms cannotReEnroll
#print axioms addedAtMostOnce

end Wvn.IdentityIndex
