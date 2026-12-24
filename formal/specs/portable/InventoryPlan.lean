import MetaBudget

/- PS-WIRE-REL-01. Validate a proposed greedy slicing in linear time.
   The same order as the published writer is used on each page. Packs
   have priority over redaction records, then RetiredPackRefs. Keep
   the next row of each column even across runs of empty columns. -/
namespace Wvn.InventoryPlan
open MetaBudget (Costs page counts)
open PageAdmission (monotoneHeader)
open ScopePaging (width)

structure Next where
  pack : Option Nat := none
  erased : Option Nat := none
  retired : Option Nat := none

def earlier (xs : List Nat) (x : Option Nat) := xs.head?.orElse (fun _ => x)
def front (x : Costs) (n : Next) : Next :=
  ⟨earlier x.packs n.pack,earlier x.erased n.erased,earlier x.refs n.retired⟩

def nonempty (x : Costs) : Bool :=
  !(x.packs.isEmpty && x.erased.isEmpty && x.refs.isEmpty)

def room (i : Nat) (x : Costs) := decide
  (x.packs.length ≤ width ∧ x.erased.length ≤ width ∧
    x.refs.length ≤ width ∧ page i x ≤ 16777216)

def stop (test : List Nat → Bool) (xs : List Nat) : Option Nat → Bool
  | none => true
  | some n => !(test (xs ++ [n]))

def boundary (i : Nat) (x : Costs) (n : Next) :=
  room i x &&
  stop (fun ys => room i ⟨ys,[],[]⟩) x.packs n.pack &&
  stop (fun ys => room i ⟨x.packs,ys,[]⟩) x.erased n.erased &&
  stop (fun ys => room i ⟨x.packs,x.erased,ys⟩) x.refs n.retired

def step (allowEmpty : Bool) (item : Costs × Nat) (tail : Option Next) : Option Next := do
  let n ← tail
  guard ((allowEmpty || nonempty item.1) && boundary item.2 item.1 n)
  return front item.1 n

def scan (allowEmpty : Bool) (items : List (Costs × Nat)) :=
  items.foldr (step allowEmpty) (some {})

def accepted (xs : List Costs) :=
  decide (1 ≤ xs.length ∧ xs.length ≤ 65536) &&
  (scan (xs.length == 1) xs.zipIdx).isSome

theorem limits (ok : accepted xs = true) :
    1 ≤ xs.length ∧ xs.length ≤ 65536 ∧
    ∃ n, scan (xs.length == 1) xs.zipIdx = some n := by
  simpa [accepted, Option.isSome_iff_exists,and_assoc] using ok

theorem first (ok : scan allow items = some n) :
    n.pack = (items.flatMap (fun x => x.1.packs)).head? ∧
    n.erased = (items.flatMap (fun x => x.1.erased)).head? ∧
    n.retired = (items.flatMap (fun x => x.1.refs)).head? := by
  induction items generalizing n with
  | nil => cases ok; exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    change step allow x (scan allow xs) = some n at ok
    simp [step,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨t,tail,_,rfl⟩ := ok
    obtain ⟨p,e,r⟩ := ih tail
    simp [front,earlier,p,e,r,List.head?_append]

theorem atPage (ok : scan allow (before ++ (x,i)::after) = some n) :
    (allow = true ∨ nonempty x = true) ∧
    ∃ t, scan allow after = some t ∧ boundary i x t = true := by
  induction before generalizing n with
  | nil =>
    change step allow (x,i) (scan allow after) = some n at ok
    simp [step,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨t,tail,⟨a,b⟩,_⟩ := ok
    exact ⟨a,t,tail,b⟩
  | cons h hs ih =>
    change step allow h (scan allow (hs ++ (x,i)::after)) = some n at ok
    simp [step,guard,Option.bind_eq_some_iff] at ok
    exact ih ok.choose_spec.1

theorem measured (ok : boundary i x n = true) :
    MetaBudget.fits i x ∧
    (∀ k, n.pack = some k → room i ⟨x.packs ++ [k],[],[]⟩ = false) ∧
    (∀ k, n.erased = some k → room i ⟨x.packs,x.erased ++ [k],[]⟩ = false) ∧
    (∀ k, n.retired = some k → room i ⟨x.packs,x.erased,x.refs ++ [k]⟩ = false) := by
  simp only [boundary,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨size,p⟩,e⟩,r⟩ := ok
  obtain ⟨a,b,c,lim⟩ := of_decide_eq_true size
  refine ⟨⟨⟨a,b,c⟩,lim⟩,?_,?_,?_⟩
  · intro k eq
    simpa [stop,eq] using p
  · intro k eq
    simpa [stop,eq] using e
  · intro k eq
    simpa [stop,eq] using r

-- Candidate pre-append test. The rosters and the candidates are
-- generated from the same prospective state. This predicate checks
-- each scope directly, without assuming monotonicity of repagination.
def allScopes (repos : List String) (plan : Option String → List Costs) :=
  accepted (plan none) && repos.all (fun r => accepted (plan (some r)))

theorem required : allScopes repos plan = true ↔
    accepted (plan none) = true ∧ ∀ r ∈ repos, accepted (plan (some r)) = true := by
  simp [allScopes]

#print axioms limits
#print axioms first
#print axioms atPage
#print axioms measured
#print axioms required

end Wvn.InventoryPlan
