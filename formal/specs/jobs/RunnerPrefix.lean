import ConfiguredCheck
import RootAction

/- PS-MUT-LOG-02, PS-MUT-CHK-01. Read the Runner eligibility subview of
   authenticated commands. Admission, owner uniqueness, permanent key and
   entity non-reuse and disjoint writes are checked by the authority fold.
   A grant or revocation at ordinal n affects cut n+1, never a sibling.
   Dynamic re-use checks both the earlier settlement cut and the new cut. -/
namespace Wvn.RunnerPrefix
open SequenceWire (Digest)
open ReceiptRule (Enrollment)
open WireCbor (Data)

inductive Fact where
  | registered (name platform : String) (assurance : Nat)
  | key (name : String) (signer : Digest)
  | retired (signer : Digest)
  | revoked (name : String)
  | access (repo name : String) (allow : Bool)
  deriving DecidableEq

abbrev Log := List (Nat × Fact)

def retired : Data → List Fact
  | .null => []
  | v => ((Digest.read v).map Fact.retired).toList

def associate (name : String) (k : Data) :=
  ((Digest.read k).map (Fact.key name)).toList

def facts (c : RootAction.Command) : List Fact :=
  match c.tag,c.fields with
  | 6,.array [.text name,k,_,.text p,.nat a] =>
      .registered name p a :: associate name k
  | 4,.array [.array [.nat 2,.text name],extra,old] =>
      (match extra with
       | .array [k,_] => associate name k
       | _ => []) ++ retired old
  | 7,.array [.nat 1,.array [.flag flag,.text repo,.text name]] =>
      [.access repo name flag]
  | 8,.array [.array [.nat 0,k],_] => retired k
  | 8,.array [.array [.nat 2,.array [.text name,_]],_] => [.revoked name]
  | _,_ => []

def extract (i tag : Nat) (bs : ByteArray) : Option Log := do
  let c ← RootAction.body bs tag
  return (facts c).map fun f => (i,f)

def prior (xs : Log) (cut : Nat) := xs.filter (fun row => decide (row.1 < cut))

def seen (xs : Log) (f : Fact) := xs.any (fun row => decide (row.2 = f))

def access (xs : Log) (e : Enrollment) :=
  xs.any fun row =>
    decide (row.2 = Fact.access e.repo e.runner true) &&
      !(xs.any fun later =>
        decide (row.1 ≤ later.1 ∧ later.2 = Fact.access e.repo e.runner false))

def active (xs : Log) (e : Enrollment) :=
  seen xs (.registered e.runner e.platform e.assurance) &&
  seen xs (.key e.runner e.signer) &&
  !(seen xs (.retired e.signer)) &&
  !(seen xs (.revoked e.runner)) &&
  access xs e

def live (xs : Log) (n : Nat) (e : Enrollment) := active (prior xs n) e

def reuse (xs : Log) (i j : Nat) (e : Enrollment) :=
  decide (i < j) && live xs i e && live xs j e

theorem extracted (ok : extract i tag bs = some ys) :
    ∃ c, RootAction.body bs tag = some c ∧
      ys = (facts c).map fun f => (i,f) := by
  simp [extract,Option.bind_eq_some_iff] at ok
  obtain ⟨c,h,rfl⟩ := ok
  exact ⟨c,h,rfl⟩

theorem historical (ok : (i,f) ∈ prior xs n) : (i,f) ∈ xs ∧ i < n := by
  simpa [prior] using ok

theorem stable (xs ys : Log) (n : Nat) (e : Enrollment)
    (late : ∀ row ∈ ys, n ≤ row.1) :
    live (xs ++ ys) n e = live xs n e := by
  have none : prior ys n = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro row h
    obtain ⟨i,f⟩ := row
    exact (Nat.not_lt.mpr (late (i,f) (historical h).1)) (historical h).2
  simp only [live,prior,List.filter_append] at *
  rw [none,List.append_nil]

theorem exactGrant :
    access (prior xs n) e = true ↔
      ∃ i, (i,Fact.access e.repo e.runner true) ∈ xs ∧ i < n ∧
        ∀ j, (j,Fact.access e.repo e.runner false) ∈ xs → j < n → j < i := by
  simp [access,prior,List.any_eq_true]
  constructor
  · rintro ⟨i,f,a,b,rfl,h⟩
    exact ⟨i,a,b,fun j c d => Nat.lt_of_not_ge (fun ge => h j _ c d ge rfl)⟩
  · rintro ⟨i,a,b,h⟩
    exact ⟨i,_,a,b,rfl,by intro j g c d le hg; subst g; exact (Nat.not_lt.mpr le) (h j c d)⟩

theorem known :
    seen (prior xs n) f = true ↔ ∃ i, (i,f) ∈ xs ∧ i < n := by
  simp [seen,prior,List.any_eq_true]

theorem exactCut :
    live xs n e = true ↔
      (∃ i, (i,Fact.registered e.runner e.platform e.assurance) ∈ xs ∧ i < n) ∧
      (∃ i, (i,Fact.key e.runner e.signer) ∈ xs ∧ i < n) ∧
      (∀ i, (i,Fact.retired e.signer) ∈ xs → n ≤ i) ∧
      (∀ i, (i,Fact.revoked e.runner) ∈ xs → n ≤ i) ∧
      (∃ i, (i,Fact.access e.repo e.runner true) ∈ xs ∧ i < n ∧
        ∀ j, (j,Fact.access e.repo e.runner false) ∈ xs → j < n → j < i) := by
  simp [live,active,Bool.eq_false_iff,known,exactGrant,and_assoc]

theorem both (ok : reuse xs i j e = true) :
    i < j ∧ live xs i e = true ∧ live xs j e = true := by
  simpa [reuse,and_assoc] using ok

theorem stop (retire : (n,Fact.retired e.signer) ∈ xs) (before : n < j) :
    reuse xs i j e = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact (Nat.not_le.mpr before) ((exactCut.mp (both ok).2.2).2.2.1 n retire)

/- Join a same-tree decision to both historical authorizations. The caller
   supplies the settlement slot's ordinal and the decision cut alongside
   the authenticated prefix. Same-tree use needs no qualification row. -/
open ConfiguredCheck (Decision claims)
open EvidenceClosure (Reader)
open SignatureBinding (Verify)
open ReceiptCut (Entry)
open ReceiptRule (enrolled)

def sameTree (xs : Log) (i j : Nat) (r : Reader) (v : Verify) (d : Decision) (e : Entry) :=
  (claims r v d e).any fun (s,c) =>
    decide (c.root = d.snapshot.candidate) && reuse xs i j (enrolled s c)

variable {v : Verify}

theorem simultaneous (ok : sameTree xs i j r v d e = true) :
    ∃ s c, claims r v d e = some (s,c) ∧ c.root = d.snapshot.candidate ∧
      i < j ∧ live xs i (enrolled s c) = true ∧ live xs j (enrolled s c) = true := by
  unfold sameTree at ok
  cases h : claims r v d e with
  | none => simp [h] at ok
  | some pair =>
    obtain ⟨s,c⟩ := pair
    simp [h] at ok
    exact ⟨s,c,rfl,ok.1,both ok.2⟩

theorem withdrawn (h : claims r v d e = some (s,c))
    (no : live xs i (enrolled s c) = false ∨ live xs j (enrolled s c) = false) :
    sameTree xs i j r v d e = false := by
  rcases no with deny|deny <;> simp [sameTree,h,reuse,deny]

#print axioms extracted
#print axioms historical
#print axioms stable
#print axioms exactGrant
#print axioms known
#print axioms exactCut
#print axioms both
#print axioms stop
#print axioms simultaneous
#print axioms withdrawn

end Wvn.RunnerPrefix
