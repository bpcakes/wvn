import ChargedPages
import CoreRevision
/- PS-WIRE-CHK-02. Connect the occurrence-based charge to the stored
   bytes. These lemmas construct actual successful JournalCbor encodings.
   A key-value pair is the two encodings concatenated, with no row tag. -/
namespace Wvn.ColumnBytes
open WireCbor (Data)
open JournalCbor (encodeAt)
open OracleCbor (lead)
open ScopeCharge (Leaf str fileCost dirCost)
open PageAdmission (append dataSize)

def Measured (k : Nat) (x : Data) (n : Nat) :=
  ∃ bs, encodeAt k x = some bs ∧ bs.size = n

def Measures (k : Nat) (xs : List Data) (n : Nat) :=
  ∃ bs, xs.mapM (encodeAt k) = some bs ∧ (bs.map ByteArray.size).sum = n

theorem done : Measures k [] 0 := ⟨[],by simp,by simp⟩

theorem more (first : Measured k x n) (rest : Measures k xs m) :
    Measures k (x::xs) (n+m) := by
  obtain ⟨b,h,u⟩ := first
  obtain ⟨bs,hs,v⟩ := rest
  exact ⟨b::bs,by simp [List.mapM_cons,h,hs],by simp [u,v]⟩

theorem many (len : xs.length ≤ 65536) (ok : Measures k xs n) :
    Measured (k+1) (.array xs) ((lead 4 xs.length).size+n) := by
  obtain ⟨bs,h,u⟩ := ok
  have fit : xs.length ≤ WireCbor.maxArray := len
  refine ⟨bs.foldl (· ++ ·) (lead 4 xs.length),?_,?_⟩
  · simp [encodeAt,guard,fit,h]
  · rw [PageAdmission.array,u]

theorem short (len : xs.length < 24) (ok : Measures k xs n) :
    Measured (k+1) (.array xs) (1+n) := by
  have one : (lead 4 xs.length).size = 1 := by simp [lead,len,dataSize]
  simpa only [one] using many (by omega) ok

theorem nat (ok : n < 2^64) : Measured (k+1) (.nat n) (lead 0 n).size :=
  ⟨_,by simp [encodeAt,WireCbor.encodeAt,ok],rfl⟩

theorem tag (ok : n < 24) : Measured (k+1) (.nat n) 1 := by
  have one : (lead 0 n).size = 1 := by simp [lead,ok,dataSize]
  simpa only [one] using nat (k := k) (n := n) (by omega)

theorem bytes (ok : b.size ≤ 4096) :
    Measured (k+1) (.bytes b) ((lead 2 b.size).size+b.size) := by
  have bound : b.size < 2^64 := by omega
  exact ⟨_,by simp [encodeAt,bound],append _ _⟩

theorem flag (b : Bool) : Measured (k+1) (.flag b) 1 :=
  ⟨_,rfl,by rw [dataSize]; rfl⟩

theorem text (p : String) (ok : p.toUTF8.size ≤ 4096) :
    Measured (k+1) (.text p) (str p.toUTF8.size) := by
  have bound : p.toUTF8.size ≤ WireCbor.maxText := by
    unfold WireCbor.maxText
    omega
  exact ⟨_,by simp only [encodeAt,WireCbor.encodeAt,bound,if_true],append _ _⟩

theorem nonePath : Measured (k+1) .null 1 :=
  ⟨_,rfl,by rw [dataSize]; rfl⟩

theorem castLen (ok : Measured k x n) (eq : n = m) : Measured k x m := eq ▸ ok

theorem digest (ok : alg < 24) (len : b.size ≤ 64) :
    Measured (k+2) (.array [.nat alg,.bytes b]) (2+(lead 2 b.size).size+b.size) := by
  have u := short (by simp) (more (tag (k := k) ok) (more (bytes (b := b) (by omega)) done))
  exact castLen u (by omega)

theorem file (ok : alg < 24) (len : b.size ≤ 64) (exec : Bool) (bound : size < 2^64) :
    Measured (k+4) (.array [.nat 0,.array [.array [.nat alg,.bytes b],.flag exec,.nat size]])
      (Leaf.file b.size size).payload := by
  have payload := short (by simp)
    (more (digest (k := k) ok len) (more (flag exec) (more (nat bound) done)))
  exact castLen (short (by simp) (more (tag (n:=0) (by decide)) (more payload done)))
    (by simp only [Leaf.payload]; omega)

theorem link (len : b.size ≤ 4096) :
    Measured (k+3) (.array [.nat 1,.array [.bytes b]]) (Leaf.link b.size).payload := by
  have payload := short (by simp) (more (bytes (k := k) len) done)
  exact castLen (short (by simp) (more (tag (n:=1) (by decide)) (more payload done)))
    (by simp only [Leaf.payload]; omega)

theorem git (ok : alg < 2) (len : b.size ≤ 32) :
    Measured (k+4) (.array [.nat 2,.array [.array [.nat alg,.bytes b]]]) (Leaf.git b.size).payload := by
  have payload := short (by simp)
    (more (digest (k:=k) (alg:=alg) (b:=b) (by omega) (by omega)) done)
  exact castLen (short (by simp) (more (tag (n:=2) (by decide)) (more payload done)))
    (by simp only [Leaf.payload]; omega)

theorem entry (p : String) (ok : p.toUTF8.size ≤ 4096) (known : Measured 32 v l.payload) :
    CoreRevision.rowBytes (.text p,v) = some (fileCost (p.toUTF8.size,l)) := by
  obtain ⟨x,h,r⟩ := text (k:=31) p ok
  obtain ⟨y,g,s⟩ := known
  simp only [CoreRevision.rowBytes,h,g]
  simp [fileCost,r,s]

def indices (ns : List String) := ns.map fun n => n.toUTF8.size

theorem names (ns : List String) (ok : ∀ s ∈ ns, s.toUTF8.size ≤ 255) :
    Measures (k+1) (ns.map Data.text) ((indices ns).map str).sum := by
  induction ns with
  | nil => exact done
  | cons n ns ih =>
    have bound := ok n (by simp)
    simpa only [indices,List.map_cons,List.sum_cons] using
      more (text (k:=k) n (by omega)) (ih fun s m => ok s (List.mem_cons_of_mem _ m))

theorem listing (path : Measured (k+2) p (if d = 0 then 1 else str d))
    (ns : List String) (len : ns.length ≤ 65536) (ok : ∀ s ∈ ns, s.toUTF8.size ≤ 255) :
    Measured (k+3) (.array [p,.array (ns.map Data.text)]) (dirCost (d,indices ns)) := by
  have children := many (by simpa) (names (k:=k) ns ok)
  exact castLen (short (by simp) (more path (more children done)))
    (by simp only [dirCost,indices,List.length_map]; omega)

#print axioms done
#print axioms more
#print axioms many
#print axioms short
#print axioms nat
#print axioms tag
#print axioms bytes
#print axioms flag
#print axioms text
#print axioms nonePath
#print axioms castLen
#print axioms digest
#print axioms file
#print axioms link
#print axioms git
#print axioms entry
#print axioms names
#print axioms listing

end Wvn.ColumnBytes
