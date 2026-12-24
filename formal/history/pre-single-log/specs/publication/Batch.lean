import Publication
/- §3.1 Write-Actor refinement. Separate the private transaction from
   durable state visible to readers. Store, streaming and client actions
   are permitted only on a connection with no SQLite transaction open.
   The projection tracks publication inputs. Other operations need their
   own state transformers when modeled in a heterogeneous batch. -/
namespace Wvn.Batch
open Publication

structure State where
  durable : DB
  working : DB
  queue : List Input
  openTx : Bool

def idle (s : DB) : State := ⟨s,s,[],false⟩

inductive Tag where
  | beginTx | apply | commit | abort | store | client | stream | reply
  deriving DecidableEq

def externalIO (a : Tag) :=
  a = .store ∨ a = .client ∨ a = .stream ∨ a = .reply

inductive Transition : State → Tag → State → Prop where
  | beginTx {s : State} (unlocked : s.openTx = false) :
      Transition s .beginTx ⟨s.durable,s.durable,[],true⟩
  | apply {s : State} (a : Input) (locked : s.openTx = true) (room : s.queue.length < 32) :
      Transition s .apply {s with working := (decide s.working a).1, queue := s.queue ++ [a]}
  | commit {s : State} (locked : s.openTx = true) : Transition s .commit (idle s.working)
  | abort (s : State) : Transition s .abort (idle s.durable)
  | io {s : State} (kind : Tag) (io : externalIO kind) (unlocked : s.openTx = false) :
      Transition s kind s

inductive Trace (original : DB) : State → List Input → Prop where
  | start : Trace original (idle original) []
  | next {s t a xs} (prior : Trace original s xs) (move : Transition s a t) :
      Trace original t (if a = .commit then xs ++ s.queue else xs)

variable {s t : State} {a : Tag} {xs : List Input} {d : DB}

theorem noLockedIO (m : Transition s a t) (io : externalIO a) :
    s.openTx = false ∧ t.openTx = false := by
  cases m with
  | io _ _ unlocked => exact ⟨unlocked,unlocked⟩
  | _ => simp [externalIO] at io

theorem serialDurability (h : Trace d s xs) :
    s.durable = fold d xs ∧ s.working = fold s.durable s.queue ∧ s.queue.length ≤ 32 := by
  induction h with
  | start => exact ⟨rfl,rfl,Nat.zero_le _⟩
  | @next s t tag xs _ m ih =>
    obtain ⟨durable,working,bound⟩ := ih
    cases m with
    | beginTx => exact ⟨durable,rfl,Nat.zero_le _⟩
    | apply input _ room =>
      refine ⟨durable,?_,?_⟩
      · change (decide s.working input).1 = fold s.durable (s.queue ++ [input])
        rw [serial,working]
        rfl
      · change (s.queue ++ [input]).length ≤ 32
        rw [List.length_append]
        exact room
    | commit _ =>
      refine ⟨?_,rfl,Nat.zero_le _⟩
      change s.working = fold d (xs ++ s.queue)
      rw [serial,← durable,working]
    | abort => exact ⟨durable,rfl,Nat.zero_le _⟩
    | io =>
      have diff : tag ≠ .commit := by
        intro eq
        subst tag
        simp [externalIO] at *
      rw [if_neg diff]
      exact ⟨durable,working,bound⟩

theorem durableReply (h : Trace d s xs) (send : Transition s .reply t) :
    s.openTx = false ∧ s.durable = fold d xs :=
  ⟨(noLockedIO send (.inr (.inr (.inr rfl)))).1, (serialDurability h).1⟩

-- Counts come from off-lock decoding. This projection covers a submission
-- and one branch policy per item. It does not bound the cost of a lookup.
structure Counts where
  packs : Nat
  members : Nat
  checks : Nat
  artifactMembers : Nat

def fits (x : Counts) : Prop :=
  x.packs ≤ 16 ∧ x.members ≤ 65536 ∧ x.checks ≤ 128 ∧ x.artifactMembers ≤ 4096

def preflight (x : Counts) : Bool :=
  x.packs ≤ 16 && x.members ≤ 65536 && x.checks ≤ 128 && x.artifactMembers ≤ 4096

theorem limits (x : Counts) : preflight x = true ↔ fits x := by
  simp [preflight,fits,and_assoc]

theorem boundary :
    preflight ⟨16,65536,128,4096⟩ = true ∧ preflight ⟨16,65536,128,4097⟩ = false ∧ preflight ⟨17,65536,128,0⟩ = false ∧
    preflight ⟨16,65537,128,0⟩ = false ∧ preflight ⟨16,65536,129,0⟩ = false := by
  decide

def total (measure : Counts → Nat) : List Counts → Nat
  | [] => 0
  | a :: xs => measure a + total measure xs

theorem submitted (items : List Counts) (accepted : ∀ i ∈ items, preflight i = true) :
    total Counts.packs items ≤ 16 * items.length ∧
    total Counts.members items ≤ 65536 * items.length ∧
    total Counts.checks items ≤ 128 * items.length ∧
    total Counts.artifactMembers items ≤ 4096 * items.length := by
  induction items with
  | nil => simp [total]
  | cons a rest ih =>
    obtain ⟨p,m,c,a1⟩ := (limits a).mp (accepted a (.head _))
    obtain ⟨ps,ms,cs,a2⟩ := ih (fun i h => accepted i (.tail _ h))
    simp only [total,List.length_cons]
    omega

theorem batchBound (h : Trace d s xs) (items : List Counts)
    (accepted : ∀ i ∈ items, preflight i = true) (same : items.length = s.queue.length) :
    total Counts.packs items ≤ 512 ∧ total Counts.members items ≤ 2097152 ∧
    total Counts.checks items ≤ 4096 ∧ total Counts.artifactMembers items ≤ 131072 := by
  have room := (serialDurability h).2.2
  obtain ⟨p,m,c,a1⟩ := submitted items accepted
  omega

theorem artifactCap {a : Counts} (oversized : 4096 < a.artifactMembers) :
    preflight a = false := by
  simp [preflight,Nat.not_le.mpr oversized]

#print axioms noLockedIO
#print axioms serialDurability
#print axioms durableReply
#print axioms limits
#print axioms boundary
#print axioms submitted
#print axioms batchBound
#print axioms artifactCap
end Wvn.Batch
