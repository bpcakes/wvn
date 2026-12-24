import ErasureReplay
import PackLifecycle
import DeleteAuthority

/- PS-MUT-GC-01 and PS-WIRE-DEL-01. The abstraction tracks a
   closed set of Pack, checkpoint and cache targets, with one
   durable record per attempt. DeleteRecords checks their bytes. -/
namespace Wvn.PurgeRecovery
open ErasureReplay

def scope (ps checkpoints caches : List Nat) :=
  ps.map Copy.pack ++ checkpoints.map Copy.checkpoint ++ caches.map Copy.cache

theorem includes :
    (Copy.pack p ∈ scope ps db cs ↔ p ∈ ps) ∧
    (Copy.checkpoint d ∈ scope ps db cs ↔ d ∈ db) ∧
    (Copy.cache c ∈ scope ps db cs ↔ c ∈ cs) := by
  simp [scope]

def allDrained (epoch : Nat) (pins : List Nat) :=
  pins.all (fun pin => PackLifecycle.drained epoch (some pin))

theorem reader (ok : allDrained epoch pins = true) (mem : i ∈ pins) : epoch ≤ i :=
  of_decide_eq_true (List.all_eq_true.mp ok _ mem)

inductive Stage where
  | open
  | intent
  | done
  deriving DecidableEq

structure Record where
  stage : Stage
  present : Bool
  deriving DecidableEq

inductive Action where
  | begin (epoch : Nat) (pins : List Nat)
  | delete
  | confirm (result : Nat)
  | crash
  deriving DecidableEq

def step (s : Record) : Action → Option Record
  | .begin epoch pins =>
    if s.stage = .open ∧ allDrained epoch pins = true then some {s with stage := .intent} else none
  | .delete =>
    if s.stage = .intent then some ⟨.intent,false⟩ else none
  | .confirm result =>
    if s.stage = .intent ∧ s.present = false ∧ result ≤ 1 then some ⟨.done,false⟩ else none
  | .crash => some s

def safe (s : Record) := s.stage = .done → s.present = false

theorem advance (ok : step s a = some t) (h : safe s) : safe t := by
  cases a <;> simp [step] at ok
  · obtain ⟨_,rfl⟩ := ok; simp [safe]
  · obtain ⟨_,rfl⟩ := ok; simp [safe]
  · obtain ⟨_,rfl⟩ := ok; simp [safe]
  · exact ok ▸ h

theorem durable (ok : LogReplay.replay step s events = some t) (h : safe s) : safe t := by
  induction events generalizing s with
  | nil => simp [LogReplay.replay] at ok; exact ok ▸ h
  | cons a xs ih =>
    obtain ⟨_,first,last⟩ := LogReplay.committedPrefixes step s t (before := [a]) (after := xs) ok
    exact ih last (advance (a := a) first h)

theorem confirmed (ok : step s (.confirm r) = some t) :
    s.stage = .intent ∧ s.present = false ∧ r ≤ 1 ∧ t = ⟨.done,false⟩ := by
  simp [step] at ok
  exact ⟨ok.1.1,ok.1.2.1,ok.1.2.2,ok.2.symm⟩

def resume (epoch : Nat) (s : Record) : List Action :=
  let finish := [Action.delete,.confirm 1]
  match s.stage with
  | .open => .begin epoch [] :: finish
  | .intent => finish
  | .done => []

theorem completion (ok : safe s) (epoch : Nat) :
    LogReplay.replay step s (resume epoch s) = some ⟨.done,false⟩ := by
  rcases s with ⟨stage,b⟩
  cases stage <;> simp_all [safe,resume,LogReplay.replay,step,allDrained]

theorem interrupted (ok : LogReplay.replay step ⟨.open,b⟩ (xs ++ [.crash]) = some s)
    (epoch : Nat) : LogReplay.replay step s (resume epoch s) = some ⟨.done,false⟩ :=
  completion (durable ok (by simp [safe])) epoch

def clean (book : Copy → Record) (ks : List Copy) := ks.all (fun k => decide ((book k).stage = .done))

theorem acknowledged (ok : clean book (scope ps db cs) = true)
    (well : ∀ k, safe (book k)) (k : Copy) (mem : k ∈ scope ps db cs) :
    (book k).present = false :=
  well k (of_decide_eq_true (List.all_eq_true.mp ok _ mem))

theorem restartBoundary :
    let pending : Record := ⟨.intent,true⟩
    let retired : Record := ⟨.open,true⟩
    step retired (.begin 2 [1]) = none ∧
    step retired (.begin 2 [2]) = some pending ∧
    step pending .crash = some pending ∧
    step pending (.confirm 0) = none ∧
    pending.present = true ∧
    LogReplay.replay step pending [.delete,.crash,.delete,.confirm 1] = some ⟨.done,false⟩ := by decide

#print axioms includes
#print axioms reader
#print axioms advance
#print axioms durable
#print axioms confirmed
#print axioms completion
#print axioms interrupted
#print axioms acknowledged
#print axioms restartBoundary

end Wvn.PurgeRecovery
