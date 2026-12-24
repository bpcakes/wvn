import BisectWire
/- PS-WIRE-LOG-05, PS-PROJ-07. Extract the interval from the committed
   slots immediately after a known good batch tip. Other branches are
   stutters. Each selected window contributes its complete ordered list.
   Identity, authorization and policy resolution are upstream judgments. -/
namespace Wvn.BisectPath
open BisectClosure SequenceWire
open WireCbor (Data)

structure Item where
  revision : Digest
  change : String
  prior : Digest
  tree : Digest
  intent : Digest
  tip : Bool
  deriving DecidableEq

def read : Data → Option Item
  | .array [.text c,_,rev,prev,tree,_,intent,_,.flag tip] =>
    return ⟨← Digest.read rev,c,← Digest.read prev,← Digest.read tree,← Digest.read intent,tip⟩
  | _ => none

def window (p : Path) (d : Data) : Option (List Item) := do
  let tag ← LogSchemas.inspect d
  if tag != 17 then return []
  let .array [.text repo,_,.array [_,.array [.text owner,.text branch,prev,_,_, .array items,_,_,_,_,_,_],
       _,_,_,_,_]] := d | none
  guard (repo = owner)
  if repo != p.repo || branch != p.branch then return []
  let xs ← items.mapM read
  let first ← xs.head?
  guard (Digest.read prev = some first.prior)
  guard (xs.map Item.tip = List.replicate (xs.length-1) false ++ [true])
  return xs

theorem unrelated (dec : LogSchemas.inspect d = some k) (other : k ≠ 17) :
    window p d = some [] := by simp [window,dec,other]

def markers (i : Nat) : List Item → List Nat
  | [] => []
  | x::xs => (if x.tip then [i] else []) ++ markers (i+1) xs

def linked (base : Digest) : List Item → Bool
  | [] => true
  | x::xs => decide (x.prior = base) && linked x.revision xs

theorem firstLink (ok : linked base (x::xs) = true) :
    x.prior = base ∧ linked x.revision xs = true := by simpa [linked] using ok

theorem tipAt (i k : Nat) (xs : List Item) :
    i+k ∈ markers i xs ↔ ∃ x, xs[k]? = some x ∧ x.tip = true := by
  induction xs generalizing i k with
  | nil => simp [markers]
  | cons x xs ih =>
    cases k with
    | zero =>
      have lower : ∀ n, n ∈ markers (i+1) xs → i+1 ≤ n := by
        clear ih
        generalize i+1 = j
        induction xs generalizing j with
        | nil => simp [markers]
        | cons a rest ind =>
          intro n m
          rw [markers,List.mem_append] at m
          rcases m with m|m
          · split at m <;> simp_all
          · have := ind (j+1) n m; omega
      have ne : i ∉ markers (i+1) xs := fun h => by have := lower i h; omega
      cases h : x.tip <;> simp [markers,h,ne]
    | succ k =>
      rw [markers,List.mem_append]
      have eq := ih (i+1) k
      rw [show i+1+k = i+k.succ by omega] at eq
      cases x.tip <;> simp [eq]

def agrees (p : Path) (base : Digest) (xs : List Item) :=
  decide (p.points.head?.map Point.revision = some base ∧
    p.points.tail.map (fun x => (x.revision,x.change)) = xs.map (fun x => (x.revision,x.change)) ∧
    p.tips = 0 :: markers 1 xs) && linked base xs

def extract (p : Path) (base : Digest) (log : List Data) : Option (List Item) := do
  let xs := (← log.mapM (window p)).flatten
  guard (agrees p base xs)
  return xs

theorem positions (ok : extract p base slots = some xs) :
    p.points.head?.map Point.revision = some base ∧
    p.points.tail.map (fun x => (x.revision,x.change)) = xs.map (fun x => (x.revision,x.change)) ∧
    p.tips = 0 :: markers 1 xs ∧ linked base xs = true := by
  simp only [extract,guard,bind,pure,failure,Option.bind_eq_some_iff,
    Option.some.injEq] at ok
  obtain ⟨rows,_,_,g,rfl⟩ := ok
  have found : agrees p base rows.flatten = true := by split at g <;> simp_all
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at found
  obtain ⟨⟨head,points,tips⟩,chain⟩ := found
  exact ⟨head,points,tips,chain⟩

theorem tips (ok : extract p base slots = some xs) :
    1+k ∈ p.tips ↔ ∃ x, xs[k]? = some x ∧ x.tip = true := by
  rw [(positions ok).2.2.1,List.mem_cons,tipAt]
  simp

def check (input prefixBytes session report : ByteArray) : Option Bool := do
  let path ← BisectWire.path (← RecordCbor.decode input)
  let .array [base,.array slots] ← RecordCbor.decode prefixBytes | none
  let _ ← extract path (← Digest.read base) slots
  BisectWire.assess path session report

#print axioms unrelated
#print axioms firstLink
#print axioms tipAt
#print axioms positions
#print axioms tips

end Wvn.BisectPath
