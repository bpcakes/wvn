import LogSchemas
import EntryMerkle
import RecordEquality

/- PS-WIRE-TOK-01. Request inputs come from the disclosed entry.
   The preimage excludes server-assigned identifiers and Pack selection.
   Replay never needs an UploadSession, the client or a second database. -/
namespace Wvn.LoggedRequest
open WireCbor (Data)
open SequenceWire (Digest)
open EntryMerkle (Hash evaluate)
open RecordEquality (same)

def enqueue : Data → Data
  | .array [.nat 0,.array (_::xs)] => .array [.nat 0,.array xs]
  | x => x

def row (r : Data) (pieces : List Data) (i d : Data) : Option (Data × Digest) := do
  return (.array ([.nat 1,r] ++ pieces ++ [i]),← Digest.read d)

def parsed : Data → Option (Data × Digest)
  | .array [r,.nat 10,.array [c,v,t,w,b,a,s,_,_,_,i,d,_]] => row r [c,v,t,w,b,a,s] i d
  | .array [r,.nat 11,.array [c,x,_,_,i,d,_]] => row r [c,x] i d
  | .array [r,.nat 12,.array [x,i,d]] => row r [x] i d
  | .array [r,.nat 15,.array [k,c,p,a,v,t,s,w,n,f,e,_,_,_,i,d,_]] =>
    row r [k,c,p,a,v,t,s,w,n,f,e] i d
  | .array [r,.nat 16,.array [x,_,_,i,d,_]] => row r [enqueue x] i d
  | .array [r,.nat 17,.array [g,.array [_,b,t,y,z,x,e,c,l,_,o,w],_,_,i,d,_]] =>
    row r [g,b,t,y,z,x,e,c,l,o,w] i d
  | .array [r,.nat 18,.array [.nat 0,.array [b,_,_,_,i,d,_]]] => row r [b] i d
  | .array [r,.nat 19,.array [.nat 0,.array [k,_,_,_,i,d,_]]] => row r [.nat 0,k] i d
  | .array [r,.nat 19,.array [.nat 1,.array [k,h,l,x,_,_,i,d,_]]] => row r [.nat 1,k,h,l,x] i d
  | _ => none

def input (bs : ByteArray) := "wvn-req-v1".toUTF8.push 0 ++ bs

def check (h : Hash) (alg : Nat) (e : Data) : Option ByteArray := do
  let (q,d) ← parsed e
  let raw ← JournalCbor.encodeAt 32 q
  guard (evaluate h alg (input raw) = some d)
  return raw

def verify (h : Hash) (alg : Nat) (raw : ByteArray) : Option ByteArray := do
  let e ← RecordCbor.decode raw
  guard ((LogSchemas.inspect e).isSome)
  check h alg e

theorem issued {h : Hash} (ok : check h alg e = some raw) :
    ∃ q d, parsed e = some (q,d) ∧ JournalCbor.encodeAt 32 q = some raw ∧
      d.alg = alg ∧ h alg (input raw) = some d.bytes := by
  simp [check,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨q,d,read,encoded,hash⟩ := ok
  obtain ⟨a,v,_⟩ := EntryMerkle.observed hash
  exact ⟨q,d,read,encoded,a,v⟩

theorem tag {h : Hash} (ok : verify h alg raw = some bytes) :
    ∃ e k, RecordCbor.decode raw = some e ∧ LogSchemas.inspect e = some k ∧
      check h alg e = some bytes := by
  simpa [verify,guard,Option.bind_eq_some_iff,Option.isSome_iff_exists,and_assoc] using ok

theorem assigned :
    enqueue (.array [.nat 0,.array (q::xs)]) = enqueue (.array [.nat 0,.array (n::xs)]) := rfl

theorem supplied :
    parsed (.array [r,.nat 10,.array [c,v,t,w,b,a,s,p,u,x,i,d,h]]) =
    parsed (.array [r,.nat 10,.array [c,v,t,w,b,a,s,p',u',x',i,d,h']]) := rfl

theorem transport :
    parsed (.array [r,.nat 10,.array [c,v,t,w,b,a,s,p,u,x,i,(d : Digest).wire,h]]) =
      some (.array [.nat 1,r,c,v,t,w,b,a,s,i],d) := by
  cases d
  rfl

theorem sequence :
    parsed (.array [r,.nat 19,.array [.nat 0,.array [k,n,a,s,i,d,h]]]) =
    parsed (.array [r,.nat 19,.array [.nat 0,.array [k,m,a,s,i,d,h]]]) := rfl

theorem landing :
    parsed (.array [r,.nat 17,.array [g,.array [r,b,t,y,z,x,e,c,l,p,o,w],a,s,i,(d : Digest).wire,h]]) =
      some (.array [.nat 1,r,g,b,t,y,z,x,e,c,l,o,w,i],d) := by
  cases d
  rfl

theorem effect :
    parsed (.array [r,.nat 19,.array [.nat 1,.array [k,h,l,x,u,s,i,(d : Digest).wire,g]]]) =
      some (.array [.nat 1,r,.nat 1,k,h,l,x,i],d) := by
  cases d
  rfl

#print axioms issued
#print axioms tag
#print axioms assigned
#print axioms supplied
#print axioms transport
#print axioms sequence
#print axioms landing
#print axioms effect

end Wvn.LoggedRequest
