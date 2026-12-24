import Bonsai
/- §§3.1, 4.2. IDs are canonical paths ordered by their byte order.
   Allow and deny sets are the results of matching the policy patterns.
   Sources, resolved endpoints, descendants and conflict dependencies
   are derived from the published Repository and decoded changes. -/
namespace Wvn.PathDecision
open Bonsai

structure Scope where
  all : Bool
  allow : List Nat
  deny : List Nat

def effective (s : Scope) (p : Nat) :=
  decide ((s.all = true ∨ p ∈ s.allow) ∧ p ∉ s.deny)

def grant (s : Scope) : Authority.Grant :=
  ⟨0,0,0,1,fun _ => True,fun p => s.all = true ∨ p ∈ s.allow,
    fun p => p ∈ s.deny,fun _ => True⟩

theorem readPath (s : Scope) (p : Nat) :
    effective s p = true ↔ Authority.EffectivePath (grant s) p := by
  simp [effective,Authority.EffectivePath,grant]

abbrev Source := (Nat × Nat) × Nat
structure Snapshot where
  read : Scope
  write : Scope
  published : List Nat
  resolved : List (Nat × Nat)
  sources : List Source
  supplied : List Nat
  references : List (Nat × Nat)
  descendants : List (Nat × Nat)
  submodules : Bool

def readable (s : Snapshot) (b : Nat) :=
  s.sources.any fun x =>
    decide (x.1.1 ∈ s.published ∧ s.sources.lookup x.1 = some b) && effective s.read x.1.2

def rights (s : Snapshot) : Rights :=
  ⟨Authority.EffectivePath (grant s.read),Authority.EffectivePath (grant s.write),
   fun x => x ∈ s.published,fun rev p => (rev,p) ∈ s.resolved,fun b => b ∈ s.supplied,
   fun b => readable s b = true,fun i b => (i,b) ∈ s.references,s.submodules = true⟩

def client (s : Snapshot) : Fetch.Client := ⟨⟨grant s.read,0,0,0⟩,0,0⟩
def catalog (s : Snapshot) : Fetch.Catalog :=
  ⟨fun _ r => r ∈ s.published,fun _ r p => s.sources.lookup (r,p),fun _ _ => False⟩

theorem anchored (ok : (rights s).readableSource b) : AtSource (catalog s) (client s) b := by
  simp only [rights,readable,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨r,p⟩,_⟩,_,⟨published,lookup⟩,read⟩ := ok
  exact ⟨r,p,published,lookup,trivial,by change 0 < 1; decide,rfl,rfl,trivial,(readPath _ _).mp read⟩

def both (s : Snapshot) (p : Nat) := effective s.read p && effective s.write p
def available (s : Snapshot) (b : Nat) := decide (b ∈ s.supplied) || readable s b

def usable (s : Snapshot) : FileChange → Bool
  | .upsertFile b _ _ _ lfs => available s b && lfs.toList.all (available s)
  | .upsertConflict base sides =>
    (base.toList ++ sides).all fun i =>
      s.references.all fun x => if x.1 = i then available s x.2 else true
  | .upsertSubmodule _ => s.submodules
  | _ => true

theorem bothIff : both s p = true ↔ Both (rights s) p := by
  simp only [both,Both,Bool.and_eq_true,readPath,rights]

theorem availableIff :
    available s b = true ↔ (rights s).supplied b ∨ (rights s).readableSource b := by
  simp only [available,Bool.or_eq_true,decide_eq_true_eq,rights]

theorem related {xs : List (Nat × Nat)} {k : Nat} {test : Nat → Bool} :
    (xs.all fun x => if x.1 = k then test x.2 else true) = true ↔
      ∀ p, (k,p) ∈ xs → test p = true := by
  rw [List.all_eq_true]
  constructor
  · intro h p present
    simpa using h (k,p) present
  · rintro h ⟨i,p⟩ m
    by_cases same : i = k
    · subst i; simpa using h p m
    · simp [same]

theorem inputs (s : Snapshot) (c : FileChange) : usable s c = true ↔ Inputs (rights s) c := by
  cases c with
  | upsertFile =>
    simp only [usable,Inputs,Bool.and_eq_true,List.all_eq_true,Option.mem_toList,availableIff]
  | upsertConflict base sides =>
    rw [usable,Inputs,List.all_eq_true]
    simp only [List.mem_append,Option.mem_toList]
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro _
    rw [related (test := available s)]
    simp only [availableIff,rights]
  | upsertSubmodule => rfl
  | _ => simp [usable,Inputs]

def inspect (s : Snapshot) (x : Edit) :=
  both s x.1 && usable s x.2 &&
  ((source x.2).toList.all fun c => both s c.fromPath &&
    decide (c.fromRev ∈ s.published ∧ (c.fromRev,c.fromPath) ∈ s.resolved)) &&
  (s.descendants.all fun pair => if pair.1 = x.1 then both s pair.2 else true)

def covers (s : Snapshot) (p q : Nat) := (p,q) ∈ s.descendants
def Complete (s : Snapshot) (x : Edit) :=
  Both (rights s) x.1 ∧ Inputs (rights s) x.2 ∧
  (∀ c, source x.2 = some c → Both (rights s) c.fromPath ∧ (rights s).published c.fromRev ∧
      (rights s).resolves c.fromRev c.fromPath) ∧
  ∀ q, covers s x.1 q → Both (rights s) q

theorem inspectIff : inspect s x = true ↔ Complete s x := by
  unfold inspect
  rw [Bool.and_eq_true,related (test := both s)]
  simp only [Complete,Bool.and_eq_true,inputs,bothIff,List.all_eq_true,
    Option.mem_toList,decide_eq_true_eq,and_assoc]
  rfl

theorem byKey (order : Sorted xs) :
    xs.lookup p = some c ↔ (p,c) ∈ xs := by
  constructor
  · intro h
    obtain ⟨a,b,rfl,_⟩ := List.lookup_eq_some_iff.mp h
    simp
  · intro mem
    obtain ⟨a,b,rfl⟩ := List.append_of_mem mem
    refine List.lookup_eq_some_iff.mpr ⟨a,b,rfl,?_⟩
    intro x h
    have lt := (List.pairwise_append.mp order).2.2 x h (p,c) (by simp)
    exact bne_iff_ne.mpr (Ne.symm (Nat.ne_of_lt lt))

def ordered : List Edit → Bool
  | [] => true
  | x :: xs => (xs.all fun y => decide (x.1 < y.1)) && ordered xs

theorem orderedIff (xs : List Edit) : ordered xs = true ↔ Sorted xs := by
  unfold Sorted
  induction xs <;> simp_all [ordered,List.all_eq_true]

def admit (s : Snapshot) (rev : Nat) (xs : List Edit) :=
  decide (rev ∈ s.published) && ordered xs && xs.all (inspect s)

theorem admission : admit s rev xs = true ↔ Admitted (rights s) rev xs (covers s) := by
  simp only [admit,Bool.and_eq_true,decide_eq_true_eq,orderedIff,List.all_eq_true,inspectIff]
  constructor
  · rintro ⟨⟨pub,order⟩,all⟩
    exact ⟨pub,order,fun p c h => (all _ ((byKey order).mp h)).1,
      fun p c copy h => (all _ ((byKey order).mp h)).2.2.1 copy,
      fun p c h => (all _ ((byKey order).mp h)).2.2.2,
      fun p c h => (all _ ((byKey order).mp h)).2.1⟩
  · intro ok
    refine ⟨⟨ok.published,ok.canonical⟩,?_⟩
    rintro ⟨p,c⟩ h
    have hit := (byKey ok.canonical).mpr h
    exact ⟨ok.target p c hit,ok.bytes p c hit,fun copy => ok.sourcePath p c copy hit,ok.subtree p c hit⟩

def applyAt (s : Snapshot) (rev : Nat) (xs : List Edit) (base : Tree) (p : Nat) :=
  if admit s rev xs then some (splice base xs p) else none

theorem spliceIff : applyAt s rev xs base p = some value ↔
    Admitted (rights s) rev xs (covers s) ∧ splice base xs p = value := by
  simp [applyAt,admission]

theorem untouched (ok : admit s rev xs = true) (no : effective s.read p = false) :
    applyAt s rev xs base p = some (base p) := by
  apply spliceIff.mpr
  have pass := admission.mp ok
  exact ⟨pass,hidden pass base (fun h => Bool.false_ne_true (no.symm.trans ((readPath _ _).mpr h)))⟩

#print axioms readPath
#print axioms anchored
#print axioms bothIff
#print axioms availableIff
#print axioms related
#print axioms inputs
#print axioms inspectIff
#print axioms byKey
#print axioms orderedIff
#print axioms admission
#print axioms spliceIff
#print axioms untouched
end Wvn.PathDecision
