import DeleteRecords

/- PS-MUT-GC-01 and PS-WIRE-DEL-01. The inventory is fixed by the
   redaction cut and a complete prefix scan under the refill fence.
   For an item without an intent, restart must return to the start of
   the work list. Unknown provider results cannot create receipts. -/
namespace Wvn.PurgeInventory
open PurgeRecovery DeleteRecords
open LogReplay (replay)

abbrev Book := Target → Record
def initial (present : Target → Bool) : Book := fun k => ⟨.open,present k⟩
def well (s : Book) := ∀ k, safe (s k)
def ready (ks : List Target) (s : Book) := ∀ k ∈ ks, s k = ⟨.done,false⟩
def pending (ks : List Target) (s : Book) := ks.filter (fun k => decide ((s k).stage ≠ .done))

def replace (s : Book) (k : Target) (v : Record) : Book :=
  fun x => if x = k then v else s x

-- Each transaction may itself be interrupted after any Action,
-- including the first arm of an idempotent retry.
structure Batch where
  target : Target
  actions : List Action

def perform (ks : List Target) (s : Book) (b : Batch) : Option Book := do
  guard (b.target ∈ ks)
  return replace s b.target (← replay step (s b.target) b.actions)

theorem initialSafe (existsAt : Target → Bool) : well (initial existsAt) := by
  intro k
  simp [safe,initial]

theorem projected (ok : perform ks s b = some t) : b.target ∈ ks ∧
    replay step (s b.target) b.actions = some (t b.target) ∧
    ∀ x, x ≠ b.target → t x = s x := by
  simp [perform,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨inside,v,hit,rfl⟩ := ok
  simp [inside,replace,hit]
  grind

theorem single (ok : perform ks s b = some t) (h : well s) : well t := by
  intro k
  obtain ⟨_,applied,unchanged⟩ := projected ok
  by_cases eq : k = b.target
  · rw [eq]; exact durable applied (h _)
  · rw [unchanged k eq]; exact h _

theorem progress (ok : replay (perform ks) s bs = some t) (h : well s) : well t := by
  induction bs generalizing s with
  | nil => cases ok; exact h
  | cons b bs ih =>
    obtain ⟨m,first,last⟩ := LogReplay.committedPrefixes _ s t (before := [b]) (after := bs) ok
    exact ih last (single (b := b) first h)

theorem clean (h : well s) : pending ks s = [] ↔ ready ks s := by
  simp [pending,List.filter_eq_nil_iff,ready]
  constructor
  · intro done k mem
    have d := done k mem
    have a := h k d
    generalize s k = q at *
    cases q
    simp_all
  · intro done k mem
    rw [done k mem]

theorem finalStage (ok : replay step ⟨.done,false⟩ actions = some v) : v = ⟨.done,false⟩ := by
  induction actions with
  | nil => cases ok; rfl
  | cons a xs ih =>
    obtain ⟨m,first,last⟩ := LogReplay.committedPrefixes _ _ v (before := [a]) (after := xs) ok
    have act : step ⟨.done,false⟩ a = some m := first
    cases a <;> simp [step] at act
    exact ih (by rw [act]; exact last)

theorem noRefill (ok : replay (perform ks) s bs = some t) (h : well s)
    (confirmed : s k = ⟨.done,false⟩) : t k = ⟨.done,false⟩ := by
  induction bs generalizing s with
  | nil => cases ok; exact confirmed
  | cons b bs ih =>
    obtain ⟨m,first,last⟩ := LogReplay.committedPrefixes _ s t (before := [b]) (after := bs) ok
    have act : perform ks s b = some m := first
    apply ih last (single act h)
    by_cases eq : k = b.target
    · subst k
      have r := (projected act).2.1
      rw [confirmed] at r
      exact finalStage r
    · rw [(projected act).2.2 _ eq]; exact confirmed

theorem recover (h : well s) (epoch : Nat)
    (subset : ∀ k ∈ work, k ∈ ks) :
    ∃ batches t, replay (perform ks) s batches = some t ∧ ready work t := by
  induction work generalizing s with
  | nil => exact ⟨[],s,rfl,by simp [ready]⟩
  | cons k ks' ih =>
    have inside := subset k List.mem_cons_self
    let cmd : Batch := ⟨k,resume epoch (s k)⟩
    let mid := replace s k ⟨.done,false⟩
    have first : perform ks s cmd = some mid := by
      simp [cmd,mid,perform,guard,inside,completion (h k)]
    have good := single first h
    obtain ⟨tail,t,ok,complete⟩ := ih good (fun k m => subset k (List.mem_cons_of_mem _ m))
    refine ⟨cmd::tail,t,?_,?_⟩
    · change replay (perform ks) s ([cmd] ++ tail) = some t
      rw [LogReplay.append]
      change (perform ks s cmd).bind _ = _
      rw [first]
      exact ok
    · intro x mem
      rcases List.mem_cons.mp mem with rfl|left
      · exact noRefill ok good (by simp [mid,replace])
      · exact complete x left

theorem interruption (started : replay (perform ks) (initial existsAt) prefixBatches = some s)
    (epoch : Nat) :
    ∃ rest t, replay (perform ks) s rest = some t ∧ pending ks t = [] := by
  have good := progress started (initialSafe existsAt)
  obtain ⟨rest,t,out,closed⟩ := recover good epoch (show ∀ k ∈ ks, k ∈ ks from fun _ m => m)
  exact ⟨rest,t,out,(clean (progress out good)).mpr closed⟩

theorem beforeFirst (k : Target) :
    pending [k] (initial (fun _ => true)) = [k] ∧
    (initial (fun _ => true) k).stage ≠ .intent := by simp [pending,initial]

#print axioms initialSafe
#print axioms projected
#print axioms single
#print axioms progress
#print axioms clean
#print axioms finalStage
#print axioms noRefill
#print axioms recover
#print axioms interruption
#print axioms beforeFirst

end Wvn.PurgeInventory
