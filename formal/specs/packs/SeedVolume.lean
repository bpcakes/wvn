import PackLifecycle
import LogSchemas
/- PS-MUT-GC-01. The gate needs two threshold comparisons. Account for
   each newly admitted L0 pack's physical size and one Landing per
   Repository advance. The counter is a projection of accepted history,
   independent of idle time, retries and later pack retirement. -/
namespace Wvn.SeedVolume
open WireCbor (Data)
open LogReplay (replay)

structure Meter where
  landings : Nat
  bytes : Nat
  deriving DecidableEq

def zero : Meter := ⟨0,0⟩
def cap (m : Meter) : Meter := ⟨min 100 m.landings,min 67108864 m.bytes⟩
def room (n : Meter) := 100 ≤ n.landings ∧ 67108864 ≤ n.bytes

-- Test against the remaining gap before doing an addition.
def bump (limit n extra : Nat) :=
  if extra < limit - n then n + extra else limit

def add (s n : Meter) : Meter :=
  ⟨bump 100 s.landings n.landings,bump 67108864 s.bytes n.bytes⟩

inductive Event where
  | traffic (delta : Meter)
  | seed
  deriving DecidableEq

def step (s : Meter) : Event → Option Meter
  | .traffic n => some (add s n)
  | .seed => if PackLifecycle.seed s.landings s.bytes then some zero else none

def absolute (s : Meter) : Event → Option Meter
  | .traffic n => some ⟨s.landings+n.landings,s.bytes+n.bytes⟩
  | .seed => if 100 ≤ s.landings ∧ 67108864 ≤ s.bytes then some zero else none

def size : Data → Option Nat
  | .array [_,_,_,_,_,_,.nat n,_,_,_] => some n
  | _ => none

def inspect (repo : String) : Data → Option Event
  | .array [.text r,.nat 10,.array [_,_,_,_,_,_,_,.array added,_,_,_,_,_]] => do
    let ns ← added.mapM size
    return .traffic ⟨0,if r = repo then ns.sum else 0⟩
  | .array [.text r,.nat 17,_] =>
    return .traffic ⟨if r = repo then 1 else 0,0⟩
  | .array [.text r,.nat 21,.array [.text "sys.packs",_,_,_,.array ns,.array [],_,_]] =>
    return if r = repo && !ns.isEmpty then .seed else .traffic zero
  | _ => return .traffic zero

def entry (repo : String) (raw : ByteArray) : Option Event := do
  let value ← RecordCbor.decode raw
  let _ ← LogSchemas.inspect value
  inspect repo value

theorem sufficient (n : Meter) : PackLifecycle.seed (cap n).landings (cap n).bytes = true ↔ room n := by
  simp only [PackLifecycle.seed,decide_eq_true_eq,LogBounds.M,room,cap]
  omega

theorem gap (actual n extra : Nat) :
    bump actual (min actual n) extra = min actual (n+extra) := by
  unfold bump
  split <;> omega

theorem checked (lt : extra < upper - old) (small : upper < LogBounds.M) :
    LogBounds.canAdd old extra = true ∧ old + extra < upper := by
  rw [LogBounds.exactAdd]
  omega

theorem single (x : Event) : step (cap s) x = (absolute s x).map cap := by
  cases x with
  | traffic m => simp [step,cap,add,gap,absolute]
  | seed =>
    simp only [step,sufficient,absolute,room]
    split <;> rfl

theorem meter (s : Meter) (xs : List Event) :
    replay step (cap s) xs = (replay absolute s xs).map cap := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [show a::xs = [a] ++ xs from rfl,LogReplay.append,LogReplay.append absolute]
    change (step (cap s) a).bind _ = ((absolute s a).bind _).map _
    rw [single]
    cases absolute s a with
    | none => rfl
    | some t => exact ih t

theorem volume (ok : replay step (cap s) (xs ++ [.seed]) = some t) :
    t = zero ∧ ∃ measured, replay absolute s xs = some measured ∧ room measured := by
  rw [LogReplay.append,meter] at ok
  cases h : replay absolute s xs with
  | none => simp [h] at ok
  | some q =>
    rw [h] at ok
    have seed : step (cap q) .seed = some t := ok
    simp [step,sufficient] at seed
    exact ⟨seed.2.symm,q,rfl,seed.1⟩

theorem noImmediateRepeat : replay step zero [.seed] = none := by decide

theorem idle (s : Meter) : ∀ n : Nat, replay step (cap s) (List.replicate n (.traffic zero)) =
    some (cap s) := by
  intro n
  rw [meter]
  have yes : replay absolute s (List.replicate n (.traffic zero)) = some s := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,← List.singleton_append,LogReplay.append]
      exact ih
  rw [yes]; rfl

#print axioms sufficient
#print axioms gap
#print axioms checked
#print axioms single
#print axioms meter
#print axioms volume
#print axioms noImmediateRepeat
#print axioms idle

end Wvn.SeedVolume
