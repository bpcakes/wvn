import RevisionWire
import CheckWire
/- §§3.2 and 10.1–3. Test direct preservation, without substituting a
   truncated identifier, lossy normalization or an unstated alias map.
   Mode digits here are the printed numerals, not a file's stat mode. -/
namespace Wvn.GitAdmission
open WireCbor

def mode (n : Nat) := [100644,100755,120000,40000,160000].contains n

def advertised (names : List ByteArray) (modes : List Nat) :=
  decide (names.length = modes.length) && names.all (fun n => (utf8 n).isSome) && modes.all mode

-- Each branch is the actual production of one of the four wire records.
def gitlink (oid : ByteArray) :=
  let v := Data.array [.bytes oid]
  [TreeWire.entry (.array [.nat 3,v]), TreeWire.term (.array [.nat 2,v]),
   RevisionWire.change (.array [.nat 2,v]), CheckWire.entry (.array [.nat 2,v])]

theorem width (oid : ByteArray) :
    gitlink oid = List.replicate 4 (decide (oid.size = 20)) := by rfl

theorem longId {oid : ByteArray} (size : oid.size = 32) :
    gitlink oid = [false,false,false,false] := by
  rw [width,size]
  rfl

theorem alias (left right : Data) (a b : String) (different : a ≠ b)
    (fold : RepoPath.F a = RepoPath.F b)
    (n₁ : RepoPath.normalized a.toUTF8 = some [a])
    (n₂ : RepoPath.normalized b.toUTF8 = some [b]) :
    TreeWire.valid root (.array [.nat 1,.flag c,.flag m,.array
      [.array [.text a,left],.array [.text b,right]]]) = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  obtain ⟨_,xs,read,_,spelling⟩ := TreeWire.uniqueNames valid
  simp [TreeWire.name,List.mapM_cons,n₁,n₂] at read
  subst xs
  have wrong : RepoPath.visiblePair [a] [b] = false :=
    RepoPath.aliasAtDepth [] [] [] different fold
  simp [RepoPath.sameSpelling,wrong] at spelling

theorem parents (bound : 16 < ps.length) :
    RevisionWire.header (.array [.nat 1,r,c,b,.array ps,f,t,.flag tip,o,d,s,n]) = false := by
  have tooMany : ¬ps.length ≤ 16 := Nat.not_le.mpr bound
  simp [RevisionWire.header,WireFields.many,tooMany]

theorem allowed (modes : List Nat) (ok : advertised names modes = true) :
    names.length = modes.length ∧ (∀ raw ∈ names, ∃ s, utf8 raw = some s) ∧
    ∀ n ∈ modes, mode n = true := by
  simpa [advertised,and_assoc,Option.isSome_iff_exists] using ok

-- Inputs are the sorted names of one directory. The proposed intersection
-- only checks these dimensions. Full object parsing is a separate obligation.
def probe (names : List ByteArray) (modes : List Nat) (oid : ByteArray) (parents : Nat) :=
  [advertised names modes,RepoPath.check names,decide (names.length ≤ 65536),
   decide (parents ≤ 16)] ++ gitlink oid

#print axioms width
#print axioms longId
#print axioms alias
#print axioms parents
#print axioms allowed
end Wvn.GitAdmission
