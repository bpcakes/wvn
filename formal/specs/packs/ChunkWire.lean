namespace Wvn.ChunkWire
abbrev threshold := 262144
abbrev maximum := 4194304
abbrev pieces := 16384

abbrev Cut := List UInt8 → List Nat

theorem order : 0 < threshold ∧ threshold < maximum ∧ pieces * maximum = 68719476736 := by decide

#print axioms order

end Wvn.ChunkWire
