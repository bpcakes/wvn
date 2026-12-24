import EnvironmentMatch
import ArchiveLedger

/- PS-MUT-CHK-01 condition 3 during historical replay. The authenticated
   decision directory establishes prior membership. The survivor catalog
   supplies the current bytes, possibly at another physical key. An
   attestation after erasure never proves equality of two clear maps. -/
namespace Wvn.EnvironmentReplay
open EnvironmentMatch (Profile Fields descriptor variables expand)
open EvidenceClosure (Reader opened)
open ArchiveDirectory (Slot Listing admits)
open SequenceWire (Digest)
open HistoricalLookup (fetch)
open LogBounds (M)

structure Cut where
  ordinal : Nat
  slot : Slot
  directory : List Listing
  erased : List (Digest × Nat)

abbrev Env := List (String × String)

def read (r : Reader) (c : Cut) (key : Digest) : Option (Option Env) := do
  guard (c.ordinal < M - 2 ∧ (c.erased.map Prod.fst).Nodup ∧
    c.erased.map Prod.fst = r.removed)
  match ← fetch r.hash r.codec c.slot c.directory r.packs r.removed (key,3) with
  | .present _ => return some (← variables r key)
  | .erased =>
    let n ← c.erased.lookup key
    guard (c.ordinal < n ∧ n < M - 2)
    return none

def openAt (r : Reader) (c : Cut) (id : Digest) : Option (Profile × Option Env) := do
  guard (admits c.slot c.directory (id,12))
  let (profile,key) ← descriptor (← opened r id 12)
  return (profile,← read r c key)

inductive Result where
  | denied | exactId | checked | attested
  deriving DecidableEq

def pair (r : Reader) (c : Cut) (id key : Digest) : Result :=
  if id.alg ≠ key.alg then .denied else
  match openAt r c id,openAt r c key with
  | some (p,x),some (q,y) =>
    if p ≠ q then .denied else
    match x,y with
    | some a,some b => if a = b then .checked else .denied
    | _,_ => .attested
  | _,_ => .denied

def decideAt (r : Reader) (c : Cut) (id : Digest) (allowed : List Digest) : Result :=
  if id ∈ allowed then .exactId
  else if allowed.any (fun key => decide (pair r c id key = .checked)) then .checked
  else if allowed.any (fun key => decide (pair r c id key = .attested)) then .attested
  else .denied

theorem evidence (ok : read r c k = some value) :
    admits c.slot c.directory (k,3) = true ∧ c.erased.map Prod.fst = r.removed ∧
    (c.erased.map Prod.fst).Nodup := by
  simp [read,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,nd,eq⟩,s,hit,_⟩ := ok
  exact ⟨(HistoricalLookup.provenance hit).1,eq,nd⟩

theorem erasedLater (ok : read r c k = some none) :
    k ∈ r.removed ∧ ¬ AuthenticatedFile.indexed r.packs k 3 ∧
      ∃ n, c.erased.lookup k = some n ∧ c.ordinal < n ∧ n < M - 2 := by
  simp [read,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,s,hit,tail⟩ := ok
  cases s with
  | present n => simp [Option.bind_eq_some_iff] at tail
  | erased =>
    obtain ⟨t,_,absent⟩ := HistoricalLookup.erasure hit
    simp [Option.bind_eq_some_iff] at tail
    obtain ⟨n,found,gt,valid⟩ := tail
    exact ⟨t,absent,n,found,gt,by omega⟩

theorem bytes (ok : read r c k = some (some env)) :
    variables r k = some env ∧ k ∉ r.removed := by
  simp [read,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,s,_,tail⟩ := ok
  cases s with
  | present n =>
    simp [Option.bind_eq_some_iff] at tail
    exact ⟨tail,(EnvironmentMatch.clear tail).1⟩
  | erased => simp [Option.bind_eq_some_iff] at tail

theorem fingerprint (ok : openAt r c id' = some (p,x)) :
    admits c.slot c.directory (id',12) = true ∧ ∃ raw k,
      opened r id' 12 = some raw ∧ descriptor raw = some (p,k) ∧ read r c k = some x := by
  simp [openAt,guard,Option.bind_eq_some_iff] at ok
  grind

theorem live (ok : openAt r c id' = some (p,some env)) :
    expand r id' = some ⟨p,env⟩ := by
  obtain ⟨_,raw,k,link,hit,yes⟩ := fingerprint ok
  simp [expand,link,EnvironmentMatch.extract,hit,(bytes yes).1]

theorem checked (ok : pair r c id' key = .checked) :
    id'.alg = key.alg ∧ ∃ f, expand r id' = some f ∧ expand r key = some f := by
  unfold pair at ok
  split at ok
  · contradiction
  next eq =>
    split at ok
    · rename_i p x q y a b
      split at ok
      · contradiction
      next profiles =>
        have same : p = q := Classical.byContradiction profiles
        subst q
        cases x <;> cases y <;> simp at ok
        have left := live a
        have right := live b
        exact ⟨Classical.byContradiction eq,_,left,by grind⟩
    · contradiction

theorem attested (ok : pair r c id' key = .attested) :
    id'.alg = key.alg ∧ ∃ p x y, openAt r c id' = some (p,x) ∧
      openAt r c key = some (p,y) ∧ (x = none ∨ y = none) := by
  unfold pair at ok
  split at ok
  · contradiction
  next eq =>
    split at ok
    · rename_i p x q y a b
      split at ok
      · contradiction
      next profiles =>
        have same : p = q := Classical.byContradiction profiles
        subst q
        refine ⟨Classical.byContradiction eq,p,x,y,a,b,?_⟩
        cases x <;> cases y <;> simp_all <;> split at ok <;> contradiction
    · contradiction

theorem historical (ok : pair r c id' key = .attested) :
    ∃ uid raw profile d n, (uid = id' ∨ uid = key) ∧ opened r uid 12 = some raw ∧
      descriptor raw = some (profile,d) ∧ admits c.slot c.directory (d,3) = true ∧
      d ∈ r.removed ∧ ¬ AuthenticatedFile.indexed r.packs d 3 ∧
      c.erased.lookup d = some n ∧ c.ordinal < n ∧ n < M - 2 := by
  obtain ⟨_,p,x,y,a,b,h⟩ := attested ok
  have erased : ∃ uid, (uid = id' ∨ uid = key) ∧ openAt r c uid = some (p,none) := by
    rcases h with rfl|rfl
    · exact ⟨id',Or.inl rfl,a⟩
    · exact ⟨key,Or.inr rfl,b⟩
  obtain ⟨uid,member,hit⟩ := erased
  obtain ⟨_,raw,d,seen,body,found⟩ := fingerprint hit
  obtain ⟨removed,absent,n,ord,gt,lt⟩ := erasedLater found
  exact ⟨_,_,_,_,_,member,seen,body,(evidence found).1,removed,absent,ord,gt,lt⟩

theorem singleRow (ok : decideAt r c id' allowed ≠ .denied) :
    id' ∈ allowed ∨ ∃ k ∈ allowed, pair r c id' k = .checked ∨ pair r c id' k = .attested := by
  unfold decideAt at ok
  split at ok
  · exact Or.inl (by assumption)
  · right
    split at ok
    · rename_i yes
      obtain ⟨k,mem,hit⟩ := List.any_eq_true.mp yes
      exact ⟨_,mem,Or.inl (of_decide_eq_true hit)⟩
    · split at ok
      · rename_i yes
        obtain ⟨k,mem,hit⟩ := List.any_eq_true.mp yes
        exact ⟨_,mem,Or.inr (of_decide_eq_true hit)⟩
      · contradiction

#print axioms evidence
#print axioms erasedLater
#print axioms bytes
#print axioms fingerprint
#print axioms live
#print axioms checked
#print axioms attested
#print axioms historical
#print axioms singleRow

end Wvn.EnvironmentReplay
