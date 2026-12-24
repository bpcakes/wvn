/-
§3.1. One immutable Pack key, quantified over all keys in StorageSafety.
The Write-Actor serializes the start/end of I/O, never the I/O itself.
A confirmed owner is a particular live incarnation, including its expiry.
The reservation for deletion survives restart until every issued delete
has drained. A timeout is not evidence that a delete has drained.
-/
namespace Wvn.Physical

structure Cell where
  bytes : Prop                 -- complete and verified at this immutable key
  active : Prop                -- in the current active catalog
  held : Prop                  -- union of reader/backup/handle protections
  pending : Nat → Prop
  confirmed : Nat → Prop
  deleting : Prop

def entitled (c : Cell) := c.active ∨ c.held ∨ ∃ n, c.confirmed n

structure Safe (c : Cell) : Prop where
  durable : entitled c → c.bytes
  excluded : entitled c → ¬ c.deleting
  owned : ∀ i, c.confirmed i → c.pending i
  reserved : ∀ i, c.pending i → ¬ c.deleting

def release (c : Cell) (i : Nat) : Cell :=
  { c with pending := fun j => c.pending j ∧ j ≠ i
           confirmed := fun j => c.confirmed j ∧ j ≠ i }

-- Releasing one owner cannot drop the reservation or evidence of another.
theorem distinctOwners (c : Cell) {i j : Nat} (diff : j ≠ i) :
    ((release c i).pending j ↔ c.pending j) ∧
    ((release c i).confirmed j ↔ c.confirmed j) := by
  simp [release, diff]

inductive Move : Cell → Cell → Prop where
  | hold (c) : Move c c
  | reserve {c : Cell} (i : Nat) (clear : ¬ c.deleting) :
      Move c {c with pending := fun j => c.pending j ∨ j = i}
  | put {c : Cell} (i : Nat) (valid : c.pending i) :
      Move c {c with bytes := True, confirmed := fun j => c.confirmed j ∨ j = i}
  | latePut {c : Cell} : Move c {c with bytes := True}
  | expire {c : Cell} (i : Nat) : Move c (release c i)
  | activate {c : Cell} (i : Nat) (ok : c.confirmed i) :
      Move c {release c i with active := True}
  | retire {c : Cell} : Move c {c with active := False}
  | pin {c : Cell} (current : c.active) : Move c {c with held := True}
  | unpin {c : Cell} : Move c {c with held := False}
  | claimDelete {c : Cell} (idle : ¬c.deleting) (off : ¬ c.active)
      (free : ¬ c.held) (unclaimed : ∀ i, ¬ c.pending i) :
      Move c {c with deleting := True}
  | deleteIO {c : Cell} (claimed : c.deleting) : Move c {c with bytes := False}
  | drained {c : Cell} (claimed : c.deleting) : Move c {c with deleting := False}
  | recover {c : Cell} (useKey keepHeld : Prop) (source : useKey → c.held)
      (subset : keepHeld → c.held) :
      Move c {c with active := useKey, held := keepHeld, confirmed := fun _ => False, pending := fun _ => False}

variable {c d : Cell}

theorem preserved (s : Safe c) (step : Move c d) : Safe d := by
  cases step with
  | hold => exact s
  | reserve i clear =>
    exact ⟨s.durable, s.excluded, fun j h => .inl (s.owned j h),
      fun j h => h.elim (s.reserved j) (fun _ => clear)⟩
  | put i valid =>
    have clear := s.reserved i valid
    refine ⟨fun _ => True.intro, fun _ => clear, ?_, s.reserved⟩
    rintro j (h | eq)
    · exact s.owned j h
    · exact eq.symm ▸ valid
  | latePut => exact ⟨fun _ => True.intro, s.excluded, s.owned, s.reserved⟩
  | expire i =>
    have keep : entitled (release c i) → entitled c := by
      rintro (active | held | ⟨j, h, _⟩)
      · exact .inl active
      · exact .inr (.inl held)
      · exact .inr (.inr ⟨j, h⟩)
    exact ⟨fun h => s.durable (keep h), fun h => s.excluded (keep h),
      fun j h => ⟨s.owned j h.1, h.2⟩, fun j h => s.reserved j h.1⟩
  | activate i ok =>
    have prior : entitled c := .inr (.inr ⟨i, ok⟩)
    exact ⟨fun _ => s.durable prior, fun _ => s.excluded prior,
      fun j h => ⟨s.owned j h.1, h.2⟩, fun j h => s.reserved j h.1⟩
  | retire =>
    have keep : entitled {c with active := False} → entitled c :=
      fun h => h.elim False.elim Or.inr
    exact ⟨fun h => s.durable (keep h), fun h => s.excluded (keep h), s.owned, s.reserved⟩
  | pin current =>
    exact ⟨fun _ => s.durable (.inl current), fun _ => s.excluded (.inl current),
      s.owned, s.reserved⟩
  | unpin =>
    have keep : entitled {c with held := False} → entitled c := by
      rintro (a | bad | confirmed)
      · exact .inl a
      · exact False.elim bad
      · exact .inr (.inr confirmed)
    exact ⟨fun h => s.durable (keep h), fun h => s.excluded (keep h), s.owned, s.reserved⟩
  | claimDelete _ off free unclaimed =>
    have impossible : ¬ entitled c := by
      rintro (a | b | ⟨i, h⟩)
      · exact off a
      · exact free b
      · exact unclaimed i (s.owned i h)
    exact ⟨s.durable, fun h => False.elim (impossible h), s.owned,
      fun i h => False.elim (unclaimed i h)⟩
  | deleteIO claimed =>
    exact ⟨fun h => s.excluded h claimed, s.excluded, s.owned, s.reserved⟩
  | drained => exact ⟨s.durable, fun _ => id, s.owned, fun _ _ => id⟩
  | recover useKey keepHeld source subset =>
    have keep : entitled {c with active := useKey, held := keepHeld, confirmed := fun _ => False, pending := fun _ => False} → entitled c := by
      rintro (a | b | ⟨_, h⟩)
      · exact .inr (.inl (source a))
      · exact .inr (.inl (subset b))
      · exact False.elim h
    exact ⟨fun h => s.durable (keep h), fun h => s.excluded (keep h),
      fun _ h => False.elim h, fun _ h => False.elim h⟩

-- A reader taking an active-only snapshot at e cannot lose a referenced
-- Pack retired at r >= e while its original pin is valid.
structure Pin where
  epoch : Nat
  expires : Nat

def ReapAt (pins : Pin → Prop) (now retired : Nat) :=
  ∀ x, pins x → now < x.expires → retired < x.epoch

theorem protectedReader {pins : Pin → Prop} {x : Pin} {now snap retired : Nat}
    (issued : pins x) (valid : now < x.expires) (before : x.epoch ≤ snap)
    (after : snap ≤ retired) : ¬ ReapAt pins now retired :=
  fun allowed => Nat.not_lt_of_ge (Nat.le_trans before after) (allowed x issued valid)

theorem noRevival {expires now later : Nat} (lapsed : expires ≤ now)
    (forward : now ≤ later) : ¬ later < expires :=
  Nat.not_lt_of_ge (Nat.le_trans lapsed forward)

#print axioms distinctOwners
#print axioms preserved
#print axioms protectedReader
#print axioms noRevival
end Wvn.Physical
