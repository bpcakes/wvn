import QueueAdmission
/- §7.2. The external QueueAdmissionId is a sequence of ASCII bytes.
   Decode a bounded decimal and compare its unique canonical encoding. -/
namespace Wvn.QueueCodec
open QueueAdmission JournalFrame

def tag : List Nat := [113,97,100,109,95] -- qadm_

def digits (n : Nat) : List Nat :=
  if n < 10 then [48+n] else digits (n/10) ++ [48 + n%10]
termination_by n
decreasing_by omega

def step (value byte : Nat) := value*10 + (byte-48)
def raw (n : Nat) := tag ++ digits n

def encode (n : Nat) :=
  if Valid n then some (raw n) else none

def decode (bytes : List Nat) : Option Nat :=
  if bytes.length ≤ 24 then
    let n := (bytes.drop 5).foldl step 0
    if Valid n ∧ raw n = bytes then some n else none
  else none

theorem decimal (n : Nat) : (digits n).foldl step 0 = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]
    split
    · simp [step]
    · rw [List.foldl_append,ih (n/10) (by omega)]
      simp [step]
      omega

theorem characters (n : Nat) (positive : 0 < n) :
    (∃ h t, digits n = h :: t ∧ 49 ≤ h ∧ h ≤ 57) ∧
    ∀ c ∈ digits n, 48 ≤ c ∧ c ≤ 57 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]
    split
    · exact ⟨⟨48+n,[],rfl,by omega,by omega⟩,by simp; omega⟩
    · obtain ⟨⟨h,t,ht,lo,hi⟩,rest⟩ := ih (n/10) (by omega) (by omega)
      refine ⟨⟨h,t ++ [48+n%10],by rw [ht]; rfl,lo,hi⟩,?_⟩
      intro c hit
      rcases List.mem_append.mp hit with prev|last
      · exact rest c prev
      · replace last := List.mem_singleton.mp last
        omega

theorem width (k n : Nat) (pos : 0 < k) (small : n < 10^k) : (digits n).length ≤ k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [Nat.pow_succ] at small
    rw [digits]
    split
    · simp
    · have h : 0 < k := by
        cases k
        · simp at small; omega
        · omega
      simpa using ih (n/10) h (by omega)

theorem exact : decode bytes = some n ↔ Valid n ∧ raw n = bytes := by
  have within (v : Valid n) : (raw n).length ≤ 24 := by
    have length := width 19 n (by decide)
      (Nat.lt_trans v.2 (by decide : maxSQL < 10^19))
    simp [raw,tag]
    omega
  constructor
  · intro yes
    unfold decode at yes
    split at yes
    · dsimp only at yes
      split at yes
      · cases yes
        assumption
      · contradiction
    · contradiction
  · rintro ⟨ok,rfl⟩
    have short := within ok
    have parse : ((raw n).drop 5).foldl step 0 = n := by
      change (digits n).foldl step 0 = n
      exact decimal n
    rw [decode,if_pos short]
    dsimp only
    rw [parse,if_pos ⟨ok,rfl⟩]

theorem roundTrip : decode bytes = some n ↔ encode n = some bytes := by
  rw [exact]
  unfold encode
  by_cases v : Valid n
  · rw [if_pos v, Option.some.injEq]
    exact ⟨And.right,fun eq => ⟨v,eq⟩⟩
  · rw [if_neg v]
    exact ⟨fun h => False.elim (v h.1),fun h => nomatch h⟩

theorem canonical (yes : decode bytes = some n) :
    1 ≤ n ∧ n < maxSQL ∧ ∃ c t, bytes = tag ++ (c :: t) ∧
      49 ≤ c ∧ c ≤ 57 ∧ ∀ x ∈ t, 48 ≤ x ∧ x ≤ 57 := by
  obtain ⟨v,rfl⟩ := exact.mp yes
  obtain ⟨⟨c,t,h,lo,hi⟩,rest⟩ := characters n v.1
  exact ⟨v.1,v.2,c,t,by rw [raw,h],lo,hi,fun x hit => rest x (by rw [h]; simp [hit])⟩

theorem distinct (a : encode n = some bytes) (b : encode m = some bytes) : n = m :=
  Option.some.inj ((roundTrip.mpr a).symm.trans (roundTrip.mpr b))

theorem ends :
    encode 0 = none ∧ encode maxSQL = none ∧
    decode (raw 1) = some 1 ∧ decode (raw (maxSQL-1)) = some (maxSQL-1) := by
  exact ⟨rfl,rfl,exact.mpr ⟨by decide,rfl⟩,exact.mpr ⟨by decide,rfl⟩⟩

#print axioms decimal
#print axioms characters
#print axioms width
#print axioms exact
#print axioms roundTrip
#print axioms canonical
#print axioms distinct
#print axioms ends
end Wvn.QueueCodec
