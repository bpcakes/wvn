import WireFields
namespace Wvn.PackWire
open WireCbor WireFields

def hexDigit (n : Nat) := Char.ofNat (if n < 10 then 48+n else 87+n)

def hex (b : ByteArray) :=
  String.mk (b.toList.flatMap fun x => [hexDigit (x.toNat / 16),hexDigit (x.toNat % 16)])

def dir (kind : Nat) := if kind = 1 then "trees" else "data"
def ext (kind : Nat) := if kind = 1 then ".wtpack" else ".wdpack"

def key (repo : String) (kind : Nat) (digest id : String) :=
  "packs/" ++ repo ++ "/" ++ dir kind ++ "/" ++ digest ++ "-" ++ id ++ ext kind

def parts (s : String) (repo : String) (kind : Nat) : Option (String × String) := do
  let ["packs",_,_,tail] := s.splitOn "/" | none
  let digest := String.mk (tail.toList.take 64)
  let id := String.mk ((tail.toList.drop 65).take 26)
  guard (digest.toList.length = 64 ∧ digest.toList.all (fun c =>
    "0123456789abcdef".toList.contains c) = true ∧ ulid id = true ∧
    s = key repo kind digest id)
  return (digest,id)

theorem binds (ok : parts s r k = some (d,i)) :
    s = key r k d i ∧ d.toList.length = 64 ∧ ulid i = true := by
  unfold parts at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨size,_,fixed,eq⟩,rfl,rfl⟩ := ok
    exact ⟨eq,by simpa using size,fixed⟩
  · contradiction

#print axioms binds

end Wvn.PackWire
