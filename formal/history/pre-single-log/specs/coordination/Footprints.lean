import Revocation
/- sharded MUT-00. Numbers denote distinct interned values *within* the
   corresponding identifier sort. A Repository footprint is local to
   the single shard named by its frame. -/
namespace Wvn.Footprints
open JournalFrame

export Wvn.Revocation (Subject)

inductive Control where
  | roster (repo : Nat)
  | rosterAll
  | principal (actor : Nat)
  | role (repo : Option Nat) (actor role : Nat)
  | signer (repo key : Nat)
  | runner (id : Nat)
  | kek (key : Nat)
  | clock
  | backup (id : Nat)
  | revoke (op : Nat)
  | openSet
  | adminSet
  | restore
  | globalId (id : Nat)
  | globalKey (key : Nat)
  | issuer (key : Nat)
  | token (id : Nat)
  | actorIdem (actor idem : Nat)
  deriving DecidableEq

inductive Repo where
  | denial (subj : Subject)
  | barrier
  | tip (branch : Nat)
  | hold (branch : Nat)
  | change (id : Nat)
  | queue (branch : Nat)
  | taint (digest : Nat)
  | taintAll
  | actorIdem (actor idem : Nat)
  | seqKey (name key : Nat) -- weaker regression control only
  | seqHigh (name : Nat)
  | claimTask (task : Nat)
  | claimEvent (event : Nat)
  | format1 (ext gen : Nat)
  | release (id : Nat)
  | track (name : Nat)
  | irreversible (env : Option Nat) (domain key : Nat)
  | job (kind job attempt : Nat)
  | effect (dep step release : Nat)
  | scopeQual (check digest platform tier : Nat)
  | pack (key : Nat)
  deriving DecidableEq

inductive Key where
  | ctl (k : Control)
  | repo (k : Repo)
  deriving DecidableEq

def covers : Key → Key → Bool
  | .ctl .restore,.ctl _ => true
  | .repo .taintAll,.repo (.taint _) => true
  | .ctl .rosterAll,.ctl (.roster _) => true
  | .repo .barrier,.repo _ => true
  | _,_ => false

def clash (a b : Key) := decide (a = b) || covers a b || covers b a

theorem symmetric (a b : Key) : clash a b = clash b a := by
  simp [clash,eq_comm,Bool.or_comm,Bool.or_left_comm,Bool.or_assoc]

theorem same (a : Key) : clash a a = true := by simp [clash]

theorem roster : clash (.ctl .rosterAll) (.ctl (.roster r)) = true ∧
    clash (.ctl (.roster r)) (.ctl .rosterAll) = true := by simp [clash,covers]

theorem barrier : clash (.repo .barrier) (.repo k) = true ∧
    clash (.repo k) (.repo .barrier) = true := by simp [clash,covers]

theorem controlBarrier : clash (.ctl .restore) (.ctl k) = true ∧
    clash (.ctl k) (.ctl .restore) = true := by simp [clash,covers]

theorem taintEpoch : clash (.repo .taintAll) (.repo (.taint d)) = true ∧
    clash (.repo (.taint d)) (.repo .taintAll) = true := by simp [clash,covers]

theorem separate : clash (.ctl a) (.repo b) = false := by
  simp [clash,covers]

structure SetPair where
  reads : List Key
  writes : List Key

def touches (a : SetPair) := a.reads ++ a.writes
abbrev Avoid (a b : SetPair) := ∀ x ∈ a.writes, ∀ y ∈ touches b, clash x y = false
abbrev Independent (a b : SetPair) := Avoid a b ∧ Avoid b a

def unrelated (a b : SetPair) := decide (Independent a b)

def isolated : List SetPair → Bool
  | [] => true
  | x :: xs => xs.all (unrelated x) && isolated xs

theorem allPairs : isolated xs = true ↔ xs.Pairwise Independent := by
  induction xs with
  | nil => simp [isolated]
  | cons a xs ih => simp [isolated,unrelated,List.all_eq_true,ih]

theorem atIndices (clean : isolated xs = true) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) (diff : i ≠ j) : Avoid xs[i] xs[j] := by
  have pair := List.pairwise_iff_getElem.mp (allPairs.mp clean)
  rcases Nat.lt_or_gt_of_ne diff with lt|gt
  · exact (pair i j hi hj lt).1
  · exact (pair j i hj hi gt).2

theorem sharedWrite {a b : SetPair} (h : k ∈ a.writes) (g : k ∈ b.writes) :
    ¬Independent a b := fun ok => Ne.symm Bool.false_ne_true ((same k).symm.trans
      (ok.1 k h k (List.mem_append_right _ g)))

theorem relied {a b : SetPair} (h : k ∈ a.writes) (g : k ∈ b.reads) :
    ¬Independent a b := fun ok => Ne.symm Bool.false_ne_true ((same k).symm.trans
      (ok.1 k h k (List.mem_append_left _ g)))

-- Relate the typed check to the existing pointwise patch theorem for
-- arbitrary alias-free internings. Wildcards are checked before erasure.
def erase (code : Key → Nat) (s : Shard) (n : Nat) (p : SetPair) : Entry SetPair :=
  ⟨p,s,n,fun k => k ∈ p.reads.map code,fun k => k ∈ p.writes.map code⟩

theorem project {code : Key → Nat} (faithful : ∀ x y, code x = code y → x = y)
    (ok : Independent a b) :
    JournalFrame.Independent (erase code s n a) (erase code s n b) := by
  simp only [JournalFrame.Independent,erase,List.mem_map]
  intro k
  constructor
  · rintro ⟨x,hit,rfl⟩
    constructor
    · rintro ⟨y,h,eq⟩
      exact sharedWrite hit ((faithful _ _ eq) ▸ h) ok
    · rintro ⟨y,h,eq⟩
      exact relied hit ((faithful _ _ eq) ▸ h) ok
  · rintro ⟨x,hit,rfl⟩ ⟨y,h,eq⟩
    exact relied hit ((faithful _ _ eq) ▸ h) (And.symm ok)

theorem frame {code : Key → Nat} (faithful : ∀ x y, code x = code y → x = y)
    (h : isolated xs = true) :
    (xs.map (erase code s n)).Pairwise JournalFrame.Independent := by
  rw [List.pairwise_map]
  exact (allPairs.mp h).imp (fun ok => project faithful ok)

def beginOp (op : Nat) : SetPair := ⟨[],[.ctl (.revoke op),.ctl .openSet]⟩

def finalizeOp (op : Nat) (identity : Control) : SetPair :=
  ⟨[.ctl .rosterAll,.ctl (.revoke op)],[.ctl (.revoke op),.ctl .openSet,.ctl identity]⟩

theorem oneRevokeWriter {a b : SetPair} (left : Key.ctl .openSet ∈ a.writes)
    (right : Key.ctl .openSet ∈ b.writes) : unrelated a b = false := by
  simp [unrelated,sharedWrite left right]

theorem mixed (a b : Nat) (who : Control) : unrelated (beginOp a) (finalizeOp b who) = false :=
  oneRevokeWriter (by simp [beginOp]) (by simp [finalizeOp])

def sync (s : Subject) : SetPair := ⟨[],[.repo (.denial s)]⟩
def abort (b : Nat) : SetPair := ⟨[],[.repo (.hold b)]⟩

def landing (b : Nat) (sponsors signers scopes : List Nat) (qual : List (Nat × Nat × Nat × Nat))
    (window retract packs : List Nat) : SetPair :=
  ⟨[.repo (.tip b)] ++ sponsors.map (fun p => .repo (.denial (.sponsor p))) ++
      signers.map (fun k => .repo (.denial (.signer k))) ++ scopes.map (fun d => .repo (.taint d)) ++
      qual.map (fun (c,d,p,t) => .repo (.scopeQual c d p t)),
    [.repo (.tip b),.repo (.hold b),.repo (.queue b)] ++
      window.map (fun c => .repo (.change c)) ++ retract.map (fun d => .repo (.taint d)) ++
      packs.map (fun k => .repo (.pack k))⟩

theorem noCoFrame (reliedOn : (s = Revocation.Subject.sponsor p ∧ p ∈ sponsors) ∨
    (s = Revocation.Subject.signer k ∧ k ∈ signers)) :
    ¬ Independent (sync s) (landing b sponsors signers scopes qual window retract packs) := by
  apply relied (k := Key.repo (.denial s)) (by simp [sync])
  rcases reliedOn with ⟨rfl,h⟩|⟨rfl,h⟩ <;> simp [landing,h]

theorem abortConflict :
    ¬ Independent (abort b) (landing b sponsors signers scopes qual window retract packs) :=
  sharedWrite (k := Key.repo (.hold b)) (by simp [abort]) (by simp [landing])

#print axioms symmetric
#print axioms same
#print axioms roster
#print axioms barrier
#print axioms controlBarrier
#print axioms taintEpoch
#print axioms separate
#print axioms allPairs
#print axioms atIndices
#print axioms sharedWrite
#print axioms relied
#print axioms project
#print axioms frame
#print axioms oneRevokeWriter
#print axioms mixed
#print axioms noCoFrame
#print axioms abortConflict
end Wvn.Footprints
