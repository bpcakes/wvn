import LogReplay
/- PS-WIRE-LOG-03, PS-MUT-PUB-01. One Change. Revalidate expected_heads
   at the current log prefix, then remove only parents the new Revision
   actually supersedes. A caller may refresh its expectation without
   silently adopting a concurrent parent. The stored order here is abstract. -/
namespace Wvn.PublicationHeads

structure View where
  heads : List Nat
  evolog : List Nat
  deriving DecidableEq

structure Offer where
  expected : List Nat
  parents : List Nat
  revision : Nat
  reconcile : Bool
  deriving DecidableEq

def initial : View := ⟨[],[]⟩

def compute (v : View) (x : Offer) :=
  x.revision :: v.heads.filter (fun h => !x.parents.contains h)

def admit (v : View) (x : Offer) :=
  decide (x.expected = v.heads ∧ v.heads.length ≤ 16 ∧ x.parents.length ≤ 64 ∧
    x.revision ∉ v.evolog ∧ (compute v x).length ≤ 16) &&
  x.parents.all v.evolog.contains &&
  decide ((x.reconcile = true → 1 < v.heads.length ∧ (∀ p ∈ v.heads, p ∈ x.parents)) ∧
    (x.reconcile = false → (v.heads.filter (fun d => decide (d ∈ x.parents))).length ≤ 1))

def step (v : View) (x : Offer) :=
  if admit v x then some (View.mk (compute v x) (x.revision::v.evolog)) else none

theorem commit (ok : step s x = some t) : admit s x = true ∧
    t.heads = compute s x ∧ t.evolog = x.revision :: s.evolog := by
  unfold step at ok
  split at ok
  · rename_i h; cases ok; exact ⟨h,rfl,rfl⟩
  · contradiction

theorem cas (ok : step s x = some t) :
    x.expected = s.heads ∧ x.revision ∉ s.evolog ∧ 0 < t.heads.length ∧ t.heads.length ≤ 16 := by
  obtain ⟨g,eq,_⟩ := commit ok
  simp only [admit,Bool.and_eq_true,decide_eq_true_eq] at g
  rw [eq]
  exact ⟨g.1.1.1,g.1.1.2.2.2.1,by simp [compute],g.1.1.2.2.2.2⟩

theorem survival (ok : step s x = some t) :
    h ∈ t.heads ↔ h = x.revision ∨ (h ∈ s.heads ∧ h ∉ x.parents) := by
  rw [(commit ok).2.1]
  simp [compute]

theorem consumed (ok : step s x = some t) : t.heads = [x.revision] ↔
    ∀ h ∈ s.heads, h ∈ x.parents := by
  rw [(commit ok).2.1,compute]
  simp [List.filter_eq_nil_iff]

theorem single (ok : step s x = some t) (yes : x.reconcile = true) :
    (∀ p ∈ s.heads, p ∈ x.parents) ∧ t.heads = [x.revision] := by
  have parents := (Bool.and_eq_true_iff.mp (commit ok).1).2
  simp [yes] at parents
  exact ⟨parents.2,(consumed ok).mpr parents.2⟩

theorem ordinary (ok : step s x = some t) (simple : x.reconcile = false) :
    (s.heads.filter (fun d => decide (d ∈ x.parents))).length ≤ 1 := by
  have parents := (Bool.and_eq_true_iff.mp (commit ok).1).2
  exact (of_decide_eq_true parents).2 simple

theorem ordinaryCollapse :
    let a : Offer := ⟨[],[],1,false⟩
    let b : Offer := ⟨[1],[],2,false⟩
    let c : Offer := ⟨[2,1],[1,2],3,false⟩
    let s : View := ⟨[2,1],[2,1]⟩
    let t : View := ⟨[3],[3,2,1]⟩
    LogReplay.replay step initial [a,b] = some s ∧
    step s c = none ∧ step s {c with reconcile := true} = some t := by decide

theorem notForgotten (ok : LogReplay.replay step s es = some t) (m : k ∈ s.evolog) :
    k ∈ t.evolog := by
  induction es generalizing s with
  | nil => cases ok; exact m
  | cons e es ih =>
    obtain ⟨mid,hd,tl⟩ := LogReplay.committedPrefixes step s t (before := [e]) (after := es) ok
    apply ih tl
    rw [(commit (s := s) (x := e) hd).2.2]
    exact .tail _ m

theorem retry :
    let a : Offer := ⟨[],[],1,false⟩
    let b : Offer := ⟨[],[],2,false⟩
    let b' := {b with expected := [1]}
    let c : Offer := ⟨[2,1],[2,1],3,true⟩
    LogReplay.replay step initial [a,b] = none ∧
    LogReplay.replay step initial [a,b'] = some ⟨[2,1],[2,1]⟩ ∧
    LogReplay.replay step initial [a,b',c] = some ⟨[3],[3,2,1]⟩ := by decide

#print axioms commit
#print axioms cas
#print axioms survival
#print axioms consumed
#print axioms single
#print axioms ordinary
#print axioms ordinaryCollapse
#print axioms notForgotten
#print axioms retry

end Wvn.PublicationHeads
