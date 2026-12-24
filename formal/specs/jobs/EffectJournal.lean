import ColdJob
import FrameSelectors
import LogReplay

/- PS-WIRE-LOG-04, PS-WIRE-CHK-03 and PS-MUT-CHK-01. The input is
   the complete projection onto JobKind 3, with the settlement body
   opened and authenticated at its own cut. Signature, epoch, CheckSpec
   and Runner grants are separate obligations. An RPC response is not a
   durable RecordSettlement. Count every attempt, including old epochs. -/
namespace Wvn.EffectJournal
open WireCbor (Data)
open SequenceWire (Digest)
open EntryMerkle (Hash)
open FrameIndependence (Key Access admit)

structure Ticket where
  repo : String
  job : String
  attempt : Nat
  operation : Digest
  wire : ByteArray
  deriving DecidableEq

def Ticket.identity (a : Ticket) := (a.repo,a.job,a.attempt)
def Ticket.effect (a : Ticket) := (a.repo,a.operation)

def ticket (r : ColdJob.Request) : Option Ticket := do
  let .text repo := r.repo | none
  let .text name := r.name | none
  let .nat n := r.attempt | none
  let .array [_,_,_,_,_,_,_,_,op,_] := r.inputs | none
  guard (r.kind = 3 ∧ RecordCbor.digest op = true)
  return ⟨repo,name,n,← Digest.read op,← JournalCbor.encodeAt 32 (ColdJob.dispatch r)⟩

inductive Event where
  | issue (n : Nat) (a : Ticket)
  | settle (n : Nat) (a : Ticket) (kind : Nat)
  deriving DecidableEq

def read (h : Hash) (n : Nat) (entry : ByteArray) (msg : Option ByteArray) : Option Event := do
  guard (n < LogBounds.M-2)
  let d ← RecordCbor.decode entry
  match ← LogSchemas.inspect d, d, msg with
  | 13,.array [_,_,.array [origin,inputs]],none =>
    let r ← ColdJob.parse origin inputs
    guard (RunnerLease.binds h "wvn-job-req-v1" r.request r.preimage)
    return .issue n (← ticket r)
  | 14,.array [_,_,.array [_,o,.nat k,_,q,_]],some raw =>
    let r ← ColdJob.authorized h o q k (← RecordCbor.decode raw)
    return .settle n (← ticket r) k
  | _,_,_ => none

def closed (a : Ticket) : Event → Bool
  | .settle _ b _ => decide (a = b)
  | _ => false

def fence (a : Ticket) (now : Nat) : Event → Bool
  | .settle n b k => decide (a = b ∧ n < now ∧ k = 3)
  | _ => false

def covered (prior : List Event) (now : Nat) (b : Ticket) : Event → Bool
  | .issue i a => decide (a.identity ≠ b.identity) &&
      (decide (a.effect ≠ b.effect) || (decide (i < now) && prior.any (fence a now)))
  | _ => true

def permitted (prior : List Event) : Event → Bool
  | .issue n b => prior.all (covered prior n b)
  | .settle n a _ =>
    !prior.any (closed a) && prior.any (fun e => match e with
      | .issue i b => decide (i < n ∧ a = b)
      | _ => false)

def step (prior : List Event) (e : Event) :=
  if permitted prior e then some (e::prior) else none

def replay := LogReplay.replay step

theorem issuedOnce (ok : step xs (.issue n b) = some ys)
    (prior : Event.issue i a ∈ xs) : a.identity ≠ b.identity := by
  simp [step,permitted] at ok
  have yes := ok.1 _ prior
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1

theorem replacement (ok : step xs (.issue n b) = some ys)
    (prior : Event.issue i a ∈ xs) (same : a.effect = b.effect) :
    i < n ∧ ∃ j < n, Event.settle j a 3 ∈ xs := by
  simp [step,permitted] at ok
  have yes := ok.1 _ prior
  simp [covered,same] at yes
  obtain ⟨_,lt,e,mem,hit⟩ := yes
  cases e with
  | issue => contradiction
  | settle j t k =>
    simp [fence] at hit
    obtain ⟨rfl,earlier,rfl⟩ := hit
    exact ⟨lt,_,earlier,mem⟩

theorem confirmed (ok : step xs (.settle n a k) = some ys) :
    (∃ i < n, Event.issue i a ∈ xs) ∧ ∀ j l, Event.settle j a l ∉ xs := by
  simp [step,permitted] at ok
  obtain ⟨⟨fresh,event,mem,matchRow⟩,_⟩ := ok
  refine ⟨?_,fun j l prior => ?_⟩
  · cases event with
    | settle => contradiction
    | issue i b =>
      simp at matchRow
      obtain ⟨lt,rfl⟩ := matchRow
      exact ⟨i,lt,mem⟩
  · have no := fresh _ prior
    simp [closed] at no

theorem retryAtSameCut (a b : Ticket) (same : a.effect = b.effect) :
    step [Event.issue n a] (.issue n b) = none := by
  simp [step,permitted,covered,same]

theorem noSubstitution (a b : Ticket) (same : a.effect = b.effect) (different : k ≠ 3) :
    step [.settle j a k,.issue i a] (.issue n b) = none := by
  simp [step,permitted,covered,same,fence,different]

theorem remembers (ok : replay s es = some t) (m : e ∈ s) : e ∈ t := by
  induction es generalizing s with
  | nil =>
    have h : s = t := Option.some.inj ok
    exact h ▸ m
  | cons a xs ih =>
    rw [show a::xs = [a] ++ xs by rfl, replay, LogReplay.append] at ok
    obtain ⟨u,h,k⟩ := Option.bind_eq_some_iff.mp ok
    have hu : step s a = some u := h
    simp [step] at hu
    exact ih k (by rw [← hu.2]; simp [m])

theorem afterRestart (ok : replay [.issue i a] es = some xs)
    (retry : step xs (.issue n b) = some ys) (same : a.effect = b.effect) :
    ∃ j < n, Event.settle j a 3 ∈ xs :=
  (replacement retry (remembers (e:=.issue i a) ok (by simp)) same).2

-- The two RepoJob writes do not intersect even though the operation
-- may be identical. A sponsor reservation also misses an actor write.
theorem conflictAcrossAttempts :
    admit [⟨[],[.repoJob "r" 3 "deploy" 91,.repoExternalOp "r" [1,2]]⟩,
           ⟨[],[.repoJob "r" 3 "deploy" 92,.repoExternalOp "r" [1,2]]⟩] = false :=
  by decide

theorem moduleKeys :
    admit [⟨[],WorkAccess.moduleKeys (some "r") "sys.task" "q" "actor" "k"⟩,
           ⟨[],[.repoSeq "r" "s",.idem (some "r") "actor" "k"]⟩] = false ∧
    admit [⟨[],WorkAccess.moduleKeys (some "r") "sys.task" "q" "actor" "k"⟩,
           ⟨[],[.repoSeq "r" "s",.idem (some "r") "root" "k"]⟩] = true :=
  by decide

#print axioms issuedOnce
#print axioms replacement
#print axioms confirmed
#print axioms retryAtSameCut
#print axioms noSubstitution
#print axioms remembers
#print axioms afterRestart
#print axioms conflictAcrossAttempts
#print axioms moduleKeys

end Wvn.EffectJournal
