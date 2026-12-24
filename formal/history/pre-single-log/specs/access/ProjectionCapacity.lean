import ProjectionWire
/- Negative control for sharded WIRE-READ-02. One CBOR byte string has a limit
   independent of the chosen compressor. A non-root directory can have
   8,192 visible symlinks with fixed sorted four-digit names, one hidden
   entry and 4,096-byte targets over a 32-symbol alphabet. The observation
   holds for a fixed path and mode with no side channel or fragmentation. -/
namespace Wvn.ProjectionCapacity
open ProjectionWire WireCbor

-- All variable-length octet sequences inject into naturals. A sentinel
-- distinguishes empty and trailing-zero encodings.
def rank : List UInt8 → Nat
  | [] => 1
  | a::as => a.toNat + 256 * rank as

theorem space (xs : List UInt8) :
    0 < rank xs ∧ rank xs < 256 ^ (xs.length + 1) := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have byte := a.toNat_lt
    rw [rank,List.length_cons,Nat.pow_succ]
    omega

theorem recover (xs ys : List UInt8) (eq : rank xs = rank ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys => have h := (space ys).1; simp only [rank] at eq; omega
  | cons a xs ih =>
    cases ys with
    | nil => have h := (space xs).1; simp only [rank] at eq; omega
    | cons b ys =>
      have x := a.toNat_lt
      have y := b.toNat_lt
      simp only [rank] at eq
      have tails : rank xs = rank ys := by omega
      have heads : a.toNat = b.toNat := by omega
      rw [UInt8.toNat_inj.mp heads,ih ys tails]

-- Remove the final image from an injection [0,n+1) → [0,m).
theorem cardinal (n m : Nat) (f : Nat → Nat)
    (bound : ∀ i < n, f i < m)
    (unique : ∀ i < n, ∀ j < n, f i = f j → i = j) : n ≤ m := by
  induction n generalizing m f with
  | zero => omega
  | succ n ih =>
    let g := fun i => if f i < f n then f i else f i - 1
    have top := bound n (by omega)
    have apart : ∀ i < n, f i ≠ f n :=
      fun i hi e => (Nat.ne_of_lt hi) (unique i (by omega) n (by omega) e)
    have room : ∀ i < n, g i < m - 1 := by
      intro i hi
      have b := bound i (by omega)
      have x := apart i hi
      unfold g
      split <;> omega
    have inj : ∀ i < n, ∀ j < n, g i = g j → i = j := by
      intro i hi j hj eq
      have a := apart i hi
      have b := apart j hj
      apply unique i (by omega) j (by omega)
      unfold g at eq
      split at eq <;> split at eq <;> omega
    have le := ih (m-1) g room inj
    omega

theorem capacity {count limit : Nat} {encode : Nat → List UInt8}
    (small : ∀ i < count, (encode i).length ≤ limit)
    (lossless : ∀ i < count, ∀ j < count, encode i = encode j → i = j) :
    count ≤ 2 ^ (8 * (limit + 1)) := by
  rw [Nat.pow_mul]
  change count ≤ 256 ^ (limit + 1)
  apply cardinal count _ (fun i => rank (encode i))
  · exact fun i hi => Nat.lt_of_lt_of_le (space _).2
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (small i hi) 1))
  · exact fun i hi j hj e => lossless i hi j hj (recover _ _ e)

theorem oneResponse (bits : Nat) (wide : 8 * (16777216 + 1) < bits)
    (p : String) (payload : Nat → ByteArray)
    (valid : ∀ i < 2 ^ bits, singleValueControl (.array [.flag false,.text p,.bytes (payload i)]) = true) :
    ¬∃ decode : List UInt8 → Nat, ∀ i < 2 ^ bits, decode (payload i).data.toList = i := by
  rintro ⟨decode,rt⟩
  apply Nat.not_le_of_lt (Nat.pow_lt_pow_right (a := 2) (by decide) wide)
  apply capacity (encode := fun i => (payload i).data.toList)
  · intro i hi
    simpa [ByteArray.size] using (nonempty (valid i hi)).2
  · intro i hi j hj e
    exact (rt i hi).symm.trans ((congrArg decode e).trans (rt j hj))

-- A family with no appeal to empirical compression ratios. Each natural
-- labels a table of fixed-width base-32 targets for the fixed names.
def digits (radix : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,k => k % radix :: digits radix n (k / radix)

def value (radix : Nat) : List Nat → Nat
  | [] => 0
  | d::ds => d + radix * value radix ds

theorem fixed (r n k : Nat) (pos : 0 < r) :
    (digits r n k).length = n ∧ ∀ d ∈ digits r n k, d < r := by
  induction n generalizing k with
  | zero => simp [digits]
  | succ n ih =>
    simp [digits,(ih (k / r)).1,Nat.mod_lt _ pos]
    exact (ih (k / r)).2

theorem unpack (r n k : Nat) (pos : 0 < r) (below : k < r ^ n) :
    value r (digits r n k) = k := by
  induction n generalizing k with
  | zero => simp [digits,value] at *; omega
  | succ n ih =>
    rw [Nat.pow_succ] at below
    rw [digits,value,ih _ ((Nat.div_lt_iff_lt_mul pos).mpr below),Nat.mod_add_div]

def family (rows width i : Nat) :=
  (digits (32 ^ width) rows i).map (digits 32 width)

def index (width : Nat) (targets : List (List Nat)) :=
  value (32 ^ width) (targets.map (value 32))

theorem shape (rows width i : Nat) :
    (family rows width i).length = rows ∧
    ∀ t ∈ family rows width i, t.length = width ∧ ∀ d ∈ t, d < 32 := by
  constructor
  · rw [family,List.length_map]
    exact (fixed _ _ _ (Nat.pow_pos (by decide))).1
  · intro t h
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
    exact fixed _ _ _ (by decide)

theorem indexFamily (rows width i : Nat) (ok : i < 2 ^ (5 * width * rows)) :
    index width (family rows width i) = i := by
  have pos : 0 < 32 ^ width := Nat.pow_pos (by decide)
  rw [Nat.pow_mul,Nat.pow_mul] at ok
  have bounded := (fixed _ rows i pos).2
  have loop : ((digits (32 ^ width) rows i).map (digits 32 width)).map (value 32)
      = digits (32 ^ width) rows i := by
    rw [List.map_map]
    exact List.map_congr_left (fun d hd => unpack _ _ _ (by decide) (bounded d hd)) |>.trans (List.map_id _)
  rw [index,family,loop]
  exact unpack _ _ _ pos ok

theorem impossible (rows width : Nat) (wide : 8 * (16777216 + 1) < 5 * width * rows)
    (p : String) (payload : List (List Nat) → ByteArray)
    (valid : ∀ i < 2 ^ (5 * width * rows),
      singleValueControl (.array [.flag false,.text p,.bytes (payload (family rows width i))]) = true) :
    ¬∃ decode : List UInt8 → List (List Nat), ∀ i < 2 ^ (5 * width * rows),
      decode (payload (family rows width i)).data.toList = family rows width i := by
  rintro ⟨decode,rt⟩
  apply oneResponse _ wide p (fun i => payload (family rows width i)) valid
  refine ⟨fun b => index width (decode b),?_⟩
  intro i hi
  change index width (decode (payload (family rows width i)).data.toList) = i
  rw [rt i hi,indexFamily _ _ _ hi]

-- For four ASCII digits, one entry takes 1 + 5 + 2 + 1 + 3 + 4096
-- bytes. The parent array (four fields) adds seven bytes. Include an
-- extra hidden leaf with the same shape before projection.
theorem exampleBounds :
    8192 + 1 ≤ 65536 ∧ 8192 + 1 < 10000 ∧
    7 + (8192 + 1) * (1 + 5 + 2 + 1 + 3 + 4096) ≤ 50 * 1024 * 1024 ∧
    8 * (16777216 + 1) < 5 * 4096 * 8192 := by decide

#print axioms space
#print axioms recover
#print axioms cardinal
#print axioms capacity
#print axioms oneResponse
#print axioms fixed
#print axioms unpack
#print axioms shape
#print axioms indexFamily
#print axioms impossible
#print axioms exampleBounds
end Wvn.ProjectionCapacity
