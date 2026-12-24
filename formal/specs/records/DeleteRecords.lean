import PurgeRecovery
import CompanionRecords

/- PS-WIRE-DEL-01. Exact object keys are re-derived from the payload
   before issuing a deletion. A terminal receipt identifies one
   target and one attempt, independent of how scans are paged. -/
namespace Wvn.DeleteRecords
open WireCbor (Data)
open LogBounds (M)

inductive Target where
  | pack (k : DeleteAuthority.Key)
  | checkpoint (len : Nat)
  | cache (repo key : String)
  deriving DecidableEq

def name : Target → String
  | .pack k => DeleteAuthority.physical k
  | .checkpoint n => "checkpoints/" ++ toString n ++ ".db.zst"
  | .cache r k => "cache/" ++ r ++ "/" ++ k

def valid : Target → Bool
  | .pack k => DeleteAuthority.valid k
  | .checkpoint n => decide (0 < n ∧ n < M)
  | .cache r k => WireFields.identifier true r && WireFields.identifier false k

def emit : Target → Data
  | .pack k => DeleteAuthority.target k
  | t@(.checkpoint n) => .array [.nat 1,.array [.nat n,.text (name t)]]
  | t@(.cache r k) => .array [.nat 2,.array [.text r,.text k,.text (name t)]]

def bind (t : Target) (actual : String) : Option Target :=
  if valid t ∧ name t = actual then some t else none

def read : Data → Option Target
  | .array [.nat 0,.array [.text r,.nat kind,.text s,.text i]] =>
    if kind = 1 ∨ kind = 2 then
      let tree := decide (kind = 1)
      bind (.pack ⟨r,tree,DeleteAuthority.sumAt r tree s,i⟩) s
    else none
  | .array [.nat 1,.array [.nat n,.text s]] => bind (.checkpoint n) s
  | .array [.nat 2,.array [.text r,.text k,.text s]] => bind (.cache r k) s
  | _ => none

theorem roundTrip (ok : valid t = true) : read (emit t) = some t := by
  cases t with
  | pack k =>
    have sum := DeleteAuthority.extracted (show DeleteAuthority.valid k = true from ok)
    cases k with
    | mk r tree hex i =>
      cases tree <;> simp only at sum <;>
        simp [read,emit,DeleteAuthority.target,sum,bind,ok,name]
  | checkpoint n => simp [read,emit,bind,ok]
  | cache r k => simp [read,emit,bind,ok]

theorem injective (v : valid x = true) (w : valid y = true) (eq : emit x = emit y) :
    x = y := by simpa [roundTrip v,roundTrip w] using congrArg read eq

theorem authentic (ok : read record = some t) : valid t = true ∧ emit t = record := by
  unfold read at ok
  split at ok
  · rename_i r kind s i
    split at ok
    · rename_i h
      rcases h with rfl|rfl <;> simp [bind] at ok <;>
        obtain ⟨⟨good,path⟩,rfl⟩ := ok <;> refine ⟨good,?_⟩ <;>
        simp only [name] at path <;> simp [emit,DeleteAuthority.target,path]
    · contradiction
  · simp [bind] at ok
    obtain ⟨⟨good,path⟩,rfl⟩ := ok
    exact ⟨good,by simp [emit,path]⟩
  · simp [bind] at ok
    obtain ⟨⟨good,path⟩,rfl⟩ := ok
    exact ⟨good,by simp [emit,path]⟩
  · contradiction

structure Attempt where
  target : Target
  id : String
  observed : Nat
  authorized : Nat

def intent (q : Attempt) : Data :=
  .array [.nat 1,emit q.target,.text q.id,.nat q.observed,.nat q.authorized]

def done (q : Attempt) (outcome completed : Nat) : Data :=
  .array [.nat 1,emit q.target,.text q.id,.nat outcome,.nat completed]

def parse : Data → Option Attempt
  | .array [.nat 1,t,.text id,.nat a,.nat b] => do
    guard (RecordCbor.fixed id ∧ a < M ∧ b < M)
    return ⟨← read t,id,a,b⟩
  | _ => none

def confirm (q : Attempt) : Data → Option Nat
  | .array [.nat 1,t,.text id,.nat outcome,.nat finished] => do
    let dest ← read t
    guard (dest = q.target ∧ id = q.id ∧ outcome ≤ 1 ∧ finished < M)
    return outcome
  | _ => none

theorem authorized (ok : parse record = some q) :
    valid q.target = true ∧ RecordCbor.fixed q.id = true ∧
    q.observed < M ∧ q.authorized < M ∧ record = intent q := by
  unfold parse at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨fixed,bounds⟩,_,hit,rfl⟩ := ok
    exact ⟨(authentic hit).1,fixed,bounds.1,bounds.2,by simp [intent,(authentic hit).2]⟩
  · contradiction

theorem exact (ok : confirm q record = some result) :
    valid q.target = true ∧ (result = 0 ∨ result = 1) ∧
    ∃ ms < M, record = done q result ms := by
  unfold confirm at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨t,hit,⟨eq,idEq,outcome,bound⟩,rfl⟩ := ok
    subst t
    exact ⟨(authentic hit).1,by omega,_,bound,by simp [done,(authentic hit).2,idEq]⟩
  · contradiction

theorem issue (v : valid q.target = true) (known : r ≤ 1) (clock : ms < M) :
    confirm q (done q r ms) = some r := by
  simp [confirm,done,roundTrip v,known,clock,guard]

theorem packBinding (d : DeleteAuthority.Intent) :
    let a : Attempt := ⟨.pack d.key,d.attempt,d.observed,d.authorized⟩
    intent a = DeleteAuthority.body d ∧ done a r t = DeleteAuthority.terminal d r t :=
  ⟨rfl,rfl⟩

#print axioms roundTrip
#print axioms injective
#print axioms authentic
#print axioms authorized
#print axioms exact
#print axioms issue
#print axioms packBinding

end Wvn.DeleteRecords
