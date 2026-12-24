import PackLifecycle
import RecordCbor

/- PS-WIRE-DEL-01. Model the logical key before joining its unambiguous
   path components and the two LocalPackStore nibble components. Each
   physical delete acts on exactly one immutable incarnation. -/
namespace Wvn.DeleteAuthority
open LogBounds
open RecordCbor

structure Key where
  repo : String
  tree : Bool
  checksum : String
  incarnation : String
  deriving DecidableEq, Repr

def hexDigit (c : Char) := c.isDigit || ('a' ≤ c && c ≤ 'f')

def valid (k : Key) := WireFields.identifier true k.repo &&
  k.checksum.toList.length == 64 && k.checksum.toList.all hexDigit &&
  RecordCbor.fixed k.incarnation

def dir (tree : Bool) := if tree then "trees" else "data"
def ext (tree : Bool) := if tree then ".wtpack" else ".wdpack"

def components (k : Key) :=
  [k.repo, dir k.tree, k.checksum, k.incarnation, ext k.tree]

def directory (owner : String) (tree : Bool) :=
  "packs/" ++ owner ++ "/" ++ dir tree ++ "/"

def physical (k : Key) :=
  directory k.repo k.tree ++ (k.checksum ++ ("-" ++ k.incarnation ++ ext k.tree))

def target (k : Key) : WireCbor.Data :=
  .array [.nat 0,.array [.text k.repo,.nat (if k.tree then 1 else 2),
    .text (physical k),.text k.incarnation]]

def sumAt (repo : String) (tree : Bool) (name : String) : String :=
  String.mk ((name.toList.drop (directory repo tree).toList.length).take 64)

theorem extracted (ok : valid k = true) : sumAt k.repo k.tree (physical k) = k.checksum := by
  have n : k.checksum.toList.length = 64 :=
    eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).2
  have join (x y : String) : (x ++ y).toList = x.toList ++ y.toList := rfl
  simp only [sumAt,physical,join,List.drop_left]
  rw [← n,List.take_left]
  rfl

def localAddress (k : Key) :=
  (LocalNames.stored k.repo,k.tree,k.checksum,k.incarnation)

theorem localSeparation {a b : Key}
    (u : WireCbor.utf8 rawA = some a.repo) (v : WireCbor.utf8 rawB = some b.repo)
    (va : valid a = true) (vb : valid b = true)
    (same : localAddress a = localAddress b) : a = b := by
  simp only [valid,Bool.and_eq_true] at va vb
  simp only [localAddress,Prod.mk.injEq] at same
  have repo := (LocalNames.noAlias u v va.1.1.1 vb.1.1.1 same.1).2
  obtain ⟨_,tree,sum,inc⟩ := same
  cases a; cases b
  simp_all

theorem separateIncarnation (a b : Key) (different : a.incarnation ≠ b.incarnation) :
    components a ≠ components b ∧ localAddress a ≠ localAddress b := by
  simp [components,localAddress,different]

structure Intent where
  key : Key
  attempt : String
  observed : Nat
  authorized : Nat

def body (d : Intent) : WireCbor.Data :=
  .array [.nat 1,target d.key,
    .text d.attempt,.nat d.observed,.nat d.authorized]

def terminal (d : Intent) (outcome completed : Nat) : WireCbor.Data :=
  .array [.nat 1,target d.key,.text d.attempt,.nat outcome,.nat completed]

def checkIntent (d : Intent) :=
  valid d.key && RecordCbor.fixed d.attempt && decide (d.observed ≤ d.authorized ∧ d.authorized < M)

def checkDone (d : Intent) (outcome completed : Nat) :=
  checkIntent d && decide (outcome ≤ 1 ∧ d.authorized ≤ completed ∧ completed < M)

theorem timeOrder (ok : checkDone d r t = true) :
    d.observed ≤ d.authorized ∧ d.authorized ≤ t ∧ t < M ∧ (r = 0 ∨ r = 1) := by
  simp only [checkDone,checkIntent,Bool.and_eq_true,decide_eq_true_eq] at ok
  omega

theorem doneBinding (eq : terminal d a t = terminal e b u) :
    physical d.key = physical e.key ∧ d.attempt = e.attempt ∧ a = b ∧ t = u := by
  simp only [terminal,target] at eq
  grind

abbrev Store (α : Type) := Key → Option α

def remove (s : Store α) (d : Intent) : Store α := fun k =>
  if k = d.key then none else s k

theorem retrySafe (s : Store α) (d : Intent) : remove (remove s d) d = remove s d := by
  funext k
  by_cases eq : k = d.key <;> simp [eq,remove]

theorem fresh (s : Store α) (k : Key) (actions : List Intent)
    (unique : ∀ a ∈ actions, k.incarnation ≠ a.key.incarnation) :
    (actions.foldl remove s) k = s k := by
  induction actions generalizing s with
  | nil => rfl
  | cons a xs ih =>
    have diff : k ≠ a.key := fun eq => unique a List.mem_cons_self (congrArg Key.incarnation eq)
    rw [List.foldl_cons,ih _ (fun b m => unique b (List.mem_cons_of_mem _ m))]
    exact if_neg diff

-- No order of fresh staging, publication and delayed physical outcomes
-- can make a different incarnation vanish. The provider performs exact-key
-- operations. Reusing the same key would invalidate this theorem.
theorem delayedAfterNewPut (old : Intent) (new : Key) (value : α)
    (diff : new.incarnation ≠ old.key.incarnation) (s : Store α) :
    remove (fun k => if k = new then some value else s k) old new = some value := by
  have d : new ≠ old.key := fun e => diff (congrArg Key.incarnation e)
  simp [remove,d]

theorem reuseLoss (old : Intent) (s : Store α) : remove s old old.key = none := by simp [remove]

#print axioms extracted
#print axioms localSeparation
#print axioms separateIncarnation
#print axioms timeOrder
#print axioms doneBinding
#print axioms retrySafe
#print axioms fresh
#print axioms delayedAfterNewPut
#print axioms reuseLoss

end Wvn.DeleteAuthority
