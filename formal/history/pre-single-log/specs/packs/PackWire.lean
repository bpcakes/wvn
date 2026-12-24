import WireFields
/- sharded WIRE-PACK-02 and sharded WIRE-DEL-01. The pack digest and provider
   confirmation are inputs. Validate the full key and metadata binding
   before projecting a catalog entry or pairing two delete records. -/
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

def layout (size count start len : Nat) :=
  decide (1 ≤ count ∧ count ≤ 262144 ∧ start ≤ 134217728 ∧ 3*count ≤ start ∧
    len = 1024 + 49*count ∧ 64 ≤ size ∧ start ≤ size - 64 ∧ len = size - 64 - start)

def metadata : Data → Bool
  | .array [.text s,.text repo,.bytes hash,.nat k,.nat size,.nat count,.nat start,.nat len] =>
    identifier true repo && decide (hash.size = 32 ∧ (k = 1 ∨ k = 2)) &&
      layout size count start len && (parts s repo k).any (fun p => decide (p.1 = hex hash))
  | _ => false

theorem boundedLayout (ok : layout size count offset len = true) :
    size = offset + len + 64 ∧ size ≤ 147063872 ∧ size < JournalFrame.maxSQL ∧
      1 ≤ count ∧ count ≤ 262144 ∧ len = 1024 + 49*count := by
  simp [layout] at ok
  unfold JournalFrame.maxSQL
  omega

theorem metaDigest {hash : ByteArray} (ok : metadata (.array [.text s,.text repo,.bytes hash,.nat k,.nat size,
    .nat count,.nat start,.nat len]) = true) :
    ∃ id, ulid id = true ∧ s = key repo k (hex hash) id := by
  simp [metadata] at ok
  cases h : parts s repo k with
  | none => simp [h] at ok
  | some p =>
    obtain ⟨d,i⟩ := p
    have eq : d = hex hash := by simpa [h] using ok.2
    exact ⟨i,(binds h).2.2,eq ▸ (binds h).1⟩

def oldEnough (stamp now : Nat) := decide (stamp ≤ now ∧ 86400000 < now-stamp ∧ now < JournalFrame.maxSQL)

theorem strictAge : oldEnough stamp now = true ↔
    stamp + 86400000 < now ∧ now < JournalFrame.maxSQL := by
  simp [oldEnough]; omega

def intent : Data → Bool
  | .array [.nat 1,.text s,.text repo,.text i,.text a,.nat stamp,.nat now] =>
    identifier true repo && ulid a && oldEnough stamp now &&
      [1,2].any fun k => (parts s repo k).any fun p => decide (p.2 = i)
  | _ => false

def done : Data → Bool
  | .array [.nat 1,.text _,a,v,t] => fixed a && num 0 1 v && sql t
  | _ => false

def matched (i d : Data) :=
  intent i && done d && match i,d with
  | .array [_,.text k,_,_,.text a,_,_], .array [_,.text l,.text b,_,_] => decide (k = l ∧ a = b)
  | _,_ => false

theorem sameAttempt (ok : matched (.array [one,.text k,r,f,.text a,t,n])
    (.array [two,.text l,.text b,v,m]) = true) : k = l ∧ a = b := by
  simp only [matched,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.2

#print axioms binds
#print axioms boundedLayout
#print axioms metaDigest
#print axioms strictAge
#print axioms sameAttempt
end Wvn.PackWire
