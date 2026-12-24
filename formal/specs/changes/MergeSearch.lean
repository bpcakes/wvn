import SymbolPages

/- PS-WIRE-DER-01 and RFC section 5. Work off-log. A parser supplies
   the stable positions and syntax classifications of an existing
   concrete syntax tree. Check disjoint replacement and preserve the
   original order. Trivia is an unchanged position. An unsupported
   edit requires separate reconciliation. No claim about parser output
   follows from an ABI number alone. -/
namespace Wvn.MergeSearch

structure Region where
  id : Nat
  form : Nat
  parent : Nat
  top : Bool
  wildcard : Bool
  existing : Bool
  original : ByteArray
  left : ByteArray
  right : ByteArray

-- 0 JSON key, 1 TOML table key, 2 Rust fn, 3 Rust impl,
-- 4 Rust use list item, 5 ES/TS named import specifier.
def supported (lang group : Nat) (r : Region) :=
  match lang,r.form with
  | 0,0 | 1,1 => true
  | 2,2 | 2,3 => r.top
  | 2,4 => !r.wildcard
  | 3,5 => r.existing && !r.wildcard && decide (r.parent = group)
  | _,_ => false

def allowed (lang group : Nat) (r : Region) :=
  (decide (r.left = r.original) && decide (r.right = r.original)) ||
    (supported lang group r && decide (r.left = r.original ∨ r.right = r.original))

def pick (r : Region) :=
  (r.id, if r.left = r.original then r.right else r.left)

def merge (abi lang group : Nat) (rs : List Region) : Option (List (Nat × ByteArray)) :=
  if abi = 14 ∧ lang < 4 ∧ (rs.map Region.id).Nodup ∧ rs.all (allowed lang group) = true
    then some (rs.map pick) else none

theorem order (ok : merge abi lang group rs = some out) :
    abi = 14 ∧ lang < 4 ∧ out.map Prod.fst = rs.map Region.id ∧
    (out.map Prod.fst).Nodup ∧ out = rs.map pick ∧ ∀ r ∈ rs, allowed lang group r = true := by
  unfold merge at ok
  split at ok
  · rename_i h
    cases ok
    have same : (rs.map pick).map Prod.fst = rs.map Region.id := by rw [List.map_map]; rfl
    exact ⟨h.1,h.2.1,same,same.symm ▸ h.2.2.1,rfl,List.all_eq_true.mp h.2.2.2⟩
  · contradiction

theorem single (yes : allowed lang group r = true) :
    (r.left = r.original ∨ r.right = r.original) ∧
    (r.left ≠ r.original ∨ r.right ≠ r.original → supported lang group r = true) := by
  simp only [allowed,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  grind

theorem sources (ok : merge abi lang group rs = some out) (m : r ∈ rs) :
    (r.left ≠ r.original → (r.id,r.left) ∈ out ∧ r.right = r.original) ∧
    (r.left = r.original → (r.id,r.right) ∈ out) := by
  obtain ⟨_,_,_,_,rfl,all⟩ := order ok
  have yes := single (all r m)
  constructor
  · intro touched
    exact ⟨List.mem_map.mpr ⟨_,m,by simp [pick,touched]⟩,yes.1.resolve_left touched⟩
  · intro clean
    exact List.mem_map.mpr ⟨_,m,by simp [pick,clean]⟩

def swap (r : Region) := {r with left := r.right,right := r.left}

theorem symmetric (yes : allowed lang group r = true) :
    allowed lang group (swap r) = true ∧ pick (swap r) = pick r := by
  obtain ⟨same,_⟩ := single yes
  have eq : supported lang group (swap r) = supported lang group r := rfl
  simp only [allowed,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,eq] at yes ⊢
  simp only [pick,swap]
  grind

theorem commutes (ok : merge abi lang group rs = some out) :
    merge abi lang group (rs.map swap) = some out := by
  obtain ⟨rfl,lt,ids,unique,rfl,all⟩ := order ok
  rw [ids] at unique
  have valid : (rs.map swap).all (allowed lang group) = true := by
    rw [List.all_eq_true]
    rintro _ m
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp m
    exact (symmetric (all r h)).1
  have keys : (rs.map swap).map Region.id = rs.map Region.id := by rw [List.map_map]; rfl
  rw [merge,if_pos ⟨rfl,lt,keys.symm ▸ unique,valid⟩,List.map_map]
  exact congrArg some (List.map_congr_left fun r h => (symmetric (all r h)).2)

theorem oneImport (ok : merge abi 3 group rs = some out) (m : r ∈ rs)
    (changed : r.left ≠ r.original ∨ r.right ≠ r.original) :
    r.form = 5 ∧ r.parent = group ∧ r.existing = true ∧ r.wildcard = false := by
  have valid := (single ((order ok).2.2.2.2.2 r m)).2 changed
  unfold supported at valid
  split at valid <;> simp_all <;> grind

def maxFile := 67108864

def admit (n : Nat) (binary utf8 : Bool) :=
  decide (n ≤ maxFile) && !binary && utf8

def indexed (raw : ByteArray) (binary : Bool) :=
  admit raw.size binary (WireCbor.utf8 raw).isSome

def grams (xs : List UInt8) :=
  List.zipWith (fun a z => (a,z)) xs (List.zipWith Prod.mk (xs.drop 1) (xs.drop 2))

def triples (raw : ByteArray) (binary : Bool) :=
  if indexed raw binary then grams raw.toList else []

def symbols (raw : ByteArray) (binary : Bool) (xs : List SymbolPages.Key) :=
  if indexed raw binary then xs else []

theorem ignored (h : raw.size > maxFile ∨ binary = true ∨ WireCbor.utf8 raw = none) :
    triples raw binary = [] ∧ symbols raw binary xs = [] := by
  have off : indexed raw binary = false := by
    rcases h with large|bin|invalid
    · simp [indexed,admit,Nat.not_le.mpr large]
    · simp [indexed,admit,bin]
    · simp [indexed,admit,invalid]
  simp [triples,symbols,off]

theorem length (xs : List UInt8) : (grams xs).length = xs.length-2 := by
  simp only [grams,List.length_zipWith,List.length_drop]
  omega

theorem gramAt (xs : List UInt8) (i : Nat) :
    (grams xs)[i]? = some (a,b,c) ↔
      xs[i]? = some a ∧ xs[i+1]? = some b ∧ xs[i+2]? = some c := by
  simp only [grams,List.getElem?_zipWith,List.getElem?_drop,Nat.add_comm 1 i,Nat.add_comm 2 i]
  cases xs[i]? <;> cases xs[i+1]? <;> cases xs[i+2]? <;> simp

theorem utf8 (present : g ∈ triples raw binary) :
    raw.size ≤ maxFile ∧ binary = false ∧ ∃ t, String.fromUTF8? raw = some t ∧ t.toUTF8 = raw := by
  unfold triples at present
  split at present
  · rename_i h
    simp [indexed,admit,Option.isSome_iff_exists] at h
    obtain ⟨⟨size,no⟩,text,read⟩ := h
    exact ⟨size,no,text,WireCbor.roundtrip read⟩
  · contradiction

#print axioms order
#print axioms single
#print axioms sources
#print axioms symmetric
#print axioms commutes
#print axioms oneImport
#print axioms ignored
#print axioms length
#print axioms gramAt
#print axioms utf8

end Wvn.MergeSearch
