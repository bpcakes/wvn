import CoreRevision
import BundleStream
import TreeExpansion
/- PS-CORE-03, PS-WIRE-TOK-02 and PS-WIRE-REL-01. Size the actual
   serialized names, not an average Repository. Offsets are measured
   outside compressed Pack payloads. -/
namespace Wvn.WireCapacity
open OracleCbor (lead)
open PageAdmission (budget)

def fits32 (size : Nat) := decide (size < 2^32)

theorem enforceBeforeAppend (bytes : Nat) :
    fits32 bytes = true ↔ bytes ≤ 4294967295 := by
  simp only [fits32,decide_eq_true_eq]
  omega

def text (n : Nat) := (lead 3 n).size + n
def digest (n : Nat) := 2 + (lead 2 n).size + n
-- packs/ + repo + /data/ or /trees/ + 64 hex + "-" + 26 chars + suffix.
def physical (n : Nat) (tree : Bool) :=
  6 + n + 1 + (if tree then 5 else 4) + 1 + 64 + 1 + 26 + 7

def reference (n w : Nat) (tree : Bool) :=
  1 + text n + text (physical n tree) + 2 + digest w

def metadata (n w : Nat) (tree : Bool) (numerics : Nat) :=
  reference n w tree + digest 32 + numerics

def bodyFloor (n w retired added : Nat) :=
  retired * reference n w false + added * metadata n w true 4

-- Body overhead for a 7-field RootOperatorCommand, the tagged union and
-- 5-field payload. Each of the three bounded integers takes at most nine
-- bytes. Text lengths are byte counts. The three arrays have 3, 2 and
-- 3 header bytes respectively at the maxima of 256, 64 and 256.
def overhead := 1+1+9+text 128+text 256+9+9+1+1+1+text 128+3+2+3+1
def upper (targets added retired : Nat) :=
  overhead + targets * digest 64 + added * metadata 128 64 true 20 +
    retired * reference 128 64 true

theorem command :
    reference 4 32 false = 160 ∧ reference 128 64 false = 441 ∧
    reference 128 64 true = 442 ∧ metadata 128 64 true 10 = 488 ∧
    metadata 128 64 true 20 = 498 ∧ digest 64 = 68 ∧ overhead = 560 ∧
    upper 256 64 256 = 162992 ∧ 162992 < 262144 := by decide

theorem overCommand {cmd : ByteArray} (large : 262144 < cmd.size) :
    SignedRecords.embedded 262144 check (.bytes cmd) = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  exact Nat.not_lt_of_le (SignedRecords.embeddedExact allowed).1.2 large

theorem textMono (ok : n ≤ m) : text n ≤ text m :=
  Nat.add_le_add (PageAdmission.monotoneHeader ok) ok

theorem rowMax (repo : n ≤ 128) (alg : w ≤ 64) (nums : extra ≤ 20) :
    reference n w tree ≤ 442 ∧ metadata n w tree extra ≤ 498 := by
  have a := textMono repo
  have b := textMono (show physical n tree ≤ physical 128 true by
    cases tree <;> simp [physical] <;> omega)
  have c : digest w ≤ digest 64 := Nat.add_le_add
    (Nat.add_le_add_left (PageAdmission.monotoneHeader alg) 2) alg
  have d : reference n w tree ≤ reference 128 64 true := by
    unfold reference
    omega
  have e : metadata n w tree extra ≤ metadata 128 64 true 20 := by
    unfold metadata
    omega
  exact ⟨Nat.le_trans d (by decide),Nat.le_trans e (by decide)⟩

-- The entry_count and 134,217,728-byte data bound make all four
-- CatalogedPackMeta layout integers at most 5 bytes each.
theorem layout (ok : CorePack.valid f n = true) :
    (lead 0 n).size + (lead 0 f.count).size + (lead 0 f.offset).size +
      (lead 0 f.index).size ≤ 20 := by
  have z := CorePack.total ok
  have each : ∀ i, i ≤ 155452480 → (lead 0 i).size ≤ 5 :=
    fun i hi => Nat.le_trans (PageAdmission.monotoneHeader hi) (by decide)
  simp only [CorePack.valid,decide_eq_true_eq] at ok
  have a := each n z.2.2.2
  have b := each f.count (by omega)
  have c := each f.offset (by omega)
  have d := each f.index (by omega)
  omega

theorem commandBound (targets : t ≤ 256) (added : a ≤ 64) (retired : r ≤ 256) :
    upper t a r ≤ 162992 := by
  have tops : upper 256 64 256 = 162992 := by decide
  rw [← tops]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ targets) _) (Nat.mul_le_mul_right _ added))
    (Nat.mul_le_mul_right _ retired)

-- A 128-byte Repository identifier with SHA-512 allows more than
-- 138 KiB in two columns alone. The 256 KiB admission cap has ample room.
theorem estimate :
    138*1024 < bodyFloor 128 64 256 64 ∧
    bodyFloor 128 64 256 64 + 256*digest 64 = 161152 ∧
    upper 256 64 256 < 160*1024 := by decide

-- A singleton can have up to 64 operator votes, each with its own
-- copy of the command, signer KeyId and a maximum-length signature.
-- Reserve a full command size for the repeated entry fields, then
-- 512 bytes for array heads, scope, tags and disclosed-slot wrapper.
def signedCommand := 1+5+upper 256 64 256+digest 64+(1+1+3+29792)
theorem frameRoom :
    4099 + digest 64 + 29797 + 512 + upper 256 64 256 + 64*signedCommand ≤
      16777216 := by decide

-- The member count affects the separately stored directory, never
-- the number of wire fields or the length of its reference.
def binary (w count : Nat) := 1024 + (w + 17) * count

theorem directory (alg : w ≤ 64) (bound : count ≤ 262144) :
    binary w count ≤ 21234688 ∧ 21234688 ≤ CorePack.cap 16 := by
  have cap := Nat.mul_le_mul (Nat.add_le_add_right alg 17) bound
  unfold binary
  exact ⟨by omega,by decide⟩

theorem smallDirectory : binary 64 262144 = 21234688 ∧
    CorePack.member 1 16 = true ∧ CorePack.member 2 16 = false := by decide

-- CopyInfo is charged once at EACH destination. The expanded Tree
-- admission and the FileChangeSet byte limit are separate checks.
def sourcePath := 16*255+15
def copies := 7*60000
def changeLimit := 268435456
def copyBytes :=
  (lead 3 8).size + 8 + (lead 4 2).size + (lead 0 0).size + (lead 4 7).size +
  digest 32*2 + 3 + (lead 4 2).size + digest 32 + (lead 3 sourcePath).size +
  sourcePath + 1

theorem repeatedSource : sourcePath = 4095 ∧ copyBytes = 4223 ∧
    copies * copyBytes = 1773660000 ∧ changeLimit < copies * copyBytes := by decide

def pageBytes (idx count row : Nat) :=
  (lead 4 3).size + (lead 0 1).size + (lead 0 idx).size + (lead 5 count).size + count * row
def pageOk (idx count row : Nat) :=
  decide (idx < 64 ∧ 1 ≤ count ∧ count ≤ 65536 ∧ pageBytes idx count row ≤ budget)

theorem limitAt (i : Nat) (ok : i < 64) :
    pageOk i 5959 copyBytes = true ∧ pageOk i 5960 copyBytes = false := by
  have b := repeatedSource.2.1
  have x : (lead 0 i).size ≤ 2 :=
    Nat.le_trans (PageAdmission.monotoneHeader (t := 0) (show i ≤ 63 by omega)) (by decide)
  have y : (lead 4 3).size = 1 ∧ (lead 0 1).size = 1 ∧
      (lead 5 5959).size = 3 ∧ (lead 5 5960).size = 3 := by decide
  simp only [pageOk,decide_eq_true_eq,decide_eq_false_iff_not,pageBytes,budget]
  omega

#print axioms enforceBeforeAppend
#print axioms command
#print axioms overCommand
#print axioms textMono
#print axioms rowMax
#print axioms layout
#print axioms commandBound
#print axioms estimate
#print axioms frameRoom
#print axioms directory
#print axioms smallDirectory
#print axioms repeatedSource
#print axioms limitAt

end Wvn.WireCapacity
