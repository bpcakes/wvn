import ProjectionBudget

/- PS-WIRE-POL-01, PS-WIRE-LOG-05, PS-WIRE-REL-01. In a full projection
   Approved records include their path openings in the clear. Verify
   the lower bound against successful encodings of nested CBOR arrays.
   Repetition counts occurrences, even with one shared in-memory list. -/
namespace Wvn.LandingSize
open WireCbor (Data)
open JournalCbor (encodeAt)
open WireCapacity (fits32)

def floor (x : Data) (n : Nat) := ∀ k bs, encodeAt k x = some bs → n ≤ bs.size
def nested (P : Data → Prop) (x : Data) := ∃ xs, x = .array xs ∧ ∃ y ∈ xs, P y
def repeated (n : Nat) (P : Data → Prop) (x : Data) :=
  ∃ xs, x = .array xs ∧ n ≤ xs.length ∧ ∀ y ∈ xs, P y

theorem material (ok : encodeAt k (.array xs) = some bs) :
    ∃ ys, xs.mapM (encodeAt (k-1)) = some ys ∧ (ys.map ByteArray.size).sum ≤ bs.size := by
  cases k with
  | zero => contradiction
  | succ k =>
    simp [encodeAt,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,ys,h,rfl⟩ := ok
    exact ⟨ys,h,by rw [PageAdmission.array]; omega⟩

variable {xs : List Data} {ys : List ByteArray}

theorem part (h : xs.mapM (encodeAt k) = some ys) (hit : x ∈ xs) (bound : floor x n) :
    n ≤ (ys.map ByteArray.size).sum := by
  induction xs generalizing ys with
  | nil => simp at hit
  | cons a xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at h
    obtain ⟨b,one,rest,tail,rfl⟩ := h
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hit with rfl|later
    · exact Nat.le_add_right_of_le (bound k b one)
    · exact Nat.le_add_left_of_le (ih tail later)

theorem weight (h : xs.mapM (encodeAt k) = some ys) (bound : ∀ x ∈ xs, floor x n) :
    xs.length * n ≤ (ys.map ByteArray.size).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at h
    obtain ⟨b,one,rest,tail,rfl⟩ := h
    have := bound x List.mem_cons_self k b one
    have := ih tail (fun v m => bound v (List.mem_cons_of_mem _ m))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem inside {P : Data → Prop} (h : ∀ y, P y → floor y n) :
    ∀ x, nested P x → floor x n := by
  rintro _ ⟨xs,rfl,y,m,p⟩ k bs ok
  obtain ⟨_,all,b⟩ := material ok
  exact Nat.le_trans (part all m (h _ p)) b

theorem copies {P : Data → Prop} (count : Nat) (h : ∀ y, P y → floor y n) :
    ∀ x, repeated count P x → floor x (count*n) := by
  rintro _ ⟨xs,rfl,len,p⟩ k bs ok
  obtain ⟨_,all,b⟩ := material ok
  exact Nat.le_trans (Nat.mul_le_mul_right _ len)
    (Nat.le_trans (weight all (fun y m => h _ (p y m))) b)

def long (x : Data) := ∃ s, x = .text s ∧ s.toUTF8.size = 4095

theorem text : ∀ x, long x → floor x 4095 := by
  rintro _ ⟨s,rfl,len⟩ k bs ok
  cases k with
  | zero => contradiction
  | succ k =>
    simp [encodeAt,WireCbor.encodeAt,len,WireCbor.maxText] at ok
    subst bs
    rw [PageAdmission.append,len]
    omega

-- Deny paths in an opened pair, pairs per chain, ApprovalAuth body,
-- tagged authorization, SignedApproval, LandedRevisionItem,
-- RepoLandingWindow, CommitLanding body, LogEntry and disclosed slot.
def item := nested (nested (nested (nested (repeated 5 (nested (repeated 208 long))))))
def slot := nested (nested (nested (nested (repeated 64 item))))
def full := nested (repeated 16 slot)

def minimum (repos items links rules width : Nat) := repos * (items * (links * (rules * width)))

theorem repeatedPaths : ∀ x, full x → floor x (minimum 16 64 5 208 4095) :=
  inside (copies 16 (inside (inside (inside (inside (copies 64
    (inside (inside (inside (inside (copies 5 (inside (copies 208 text)))))))))))))

theorem feasible :
    16 ≤ 64 ∧ 64 ≤ 64 ∧ 5 ≤ 9 ∧ 208 + (5-1) ≤ 256 ∧
    16*255+15 = 4095 ∧ 4095 ≤ 4096 ∧ minimum 16 64 5 208 4095 = 4361011200 := by decide

theorem overFrame (encoded : encodeAt k x = some bs) (large : full x) :
    fits32 bs.size = false := by
  have lower := repeatedPaths x large k bs encoded
  have eq : minimum 16 64 5 208 4095 = 4361011200 := by decide
  simp only [fits32,decide_eq_false_iff_not]
  omega

#print axioms material
#print axioms part
#print axioms weight
#print axioms inside
#print axioms copies
#print axioms text
#print axioms repeatedPaths
#print axioms feasible
#print axioms overFrame

end Wvn.LandingSize
