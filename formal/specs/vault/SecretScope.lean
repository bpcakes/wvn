/- §10. Keep the durable vault projection limited to opaque ciphertext
   references. The provider, access checks and key protection remain
   external premises. No plaintext or key material is modeled. -/
namespace Wvn.SecretScope

structure Ref where
  repo : Nat
  version : Nat
  ciphertext : Nat
  wrappingKey : Nat
  deriving DecidableEq

structure Record where
  repo : Nat
  current : Option Ref
  retired : List Nat

def publish (s : Record) (e : Ref) : Option Record :=
  if e.repo = s.repo ∧ e.ciphertext ∉ s.retired ∧
    s.current.all (fun r => decide (r.version < e.version)) then some { s with current := some e }
  else none

def erase (s : Record) (d : Nat) : Record :=
  {s with current := s.current.filter (fun r => r.ciphertext != d), retired := d :: s.retired}

theorem owner (ok : publish s e = some t) : e.repo = s.repo ∧ e.ciphertext ∉ s.retired ∧
    t.current = some e ∧ t.retired = s.retired := by
  unfold publish at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨h.1,h.2.1,rfl,rfl⟩
  · contradiction

theorem retained (old : s.current = some e) : (erase s e.ciphertext).current = none := by
  simp [erase,old]

theorem noReuse (same : e.ciphertext = d) : publish (erase s d) e = none := by
  simp [publish,erase,same]

theorem rotated (old : s.current = some r) (next : publish s e = some t) :
    r.version < e.version := by
  unfold publish at next
  split at next
  · rename_i h
    simpa [old] using h.2.2
  · contradiction

#print axioms owner
#print axioms retained
#print axioms noReuse
#print axioms rotated

end Wvn.SecretScope
