import LogReplay
import SequenceWire

/- PS-CORE-04. The journal must never allocate an entity, enrolled key,
   Release or incarnation twice, even if an old owner or Pack has retired.
   A token can be presented many times with the same canonical claims.
   A group can occur in multiple slots at exactly one journal ordinal.
   This index concerns the authenticated full log. It cannot observe an
   off-log issuance which was never presented to the journal. -/
namespace Wvn.IdentityHistory
open SequenceWire (Digest)
open LogReplay (replay)

inductive Label
  | entity (name : String)
  | key (id : Digest)
  | token (id : List UInt8)
  | release (id : String)
  | group (id : String)
  | pack (incarnation : String)
  deriving DecidableEq

inductive Birth
  | allocation
  | presented (claims : ByteArray)
  | groupAt (ordinal : Nat)
  deriving DecidableEq

abbrev Event := Label × Birth
abbrev History := List Event

def allocate (k : Label) : Event := (k,.allocation)
def presented (id : List UInt8) (bs : ByteArray) : Event := (.token id,.presented bs)
def landing (id : String) (n : Nat) : Event := (.group id,.groupAt n)

def agrees (x y : Event) : Prop :=
  x.1 ≠ y.1 ∨ (x.2 ≠ .allocation ∧ x.2 = y.2)

instance (x y : Event) : Decidable (agrees x y) := by unfold agrees; infer_instance

def step (h : History) (x : Event) : Option History :=
  if h.all (fun y => decide (agrees x y)) then some (x::h) else none

theorem applyOne (ok : step h e = some t) : t = e::h ∧ ∀ x ∈ h, agrees e x := by
  unfold step at ok
  split at ok
  · rename_i all
    exact ⟨(Option.some.inj ok).symm, by simpa using all⟩
  · contradiction

theorem accepted (ok : replay step s rows = some t) :
    t = rows.reverse ++ s ∧ (s.Pairwise agrees → t.Pairwise agrees) := by
  induction rows generalizing s with
  | nil =>
    have eq : some s = some t := ok
    cases eq
    simp
  | cons e es ih =>
    obtain ⟨a,one,rest⟩ := LogReplay.committedPrefixes step s t (before := [e]) ok
    change step s e = some a at one
    obtain ⟨rfl,all⟩ := applyOne one
    obtain ⟨rfl,keep⟩ := ih rest
    refine ⟨by simp,fun good => keep ?_⟩
    exact List.pairwise_cons.mpr ⟨all,good⟩

theorem irrevocable (ok : replay step s rows = some t) (m : e ∈ s) : e ∈ t := by
  rw [(accepted ok).1]
  exact List.mem_append_right _ m

theorem observed (ok : replay step s rows = some t) (m : e ∈ rows) : e ∈ t := by
  rw [(accepted ok).1]
  exact List.mem_append_left _ (List.mem_reverse.mpr m)

theorem arbitraryCuts (ok : replay step s (xs ++ x::ys) = some t) (mem : y ∈ xs) :
    agrees x y := by
  obtain ⟨u,first,tail⟩ := LogReplay.committedPrefixes step s t ok
  obtain ⟨v,next,_⟩ := LogReplay.committedPrefixes step u t (before := [x]) tail
  exact (applyOne (show step u x = some v from next)).2 y (observed first mem)

theorem neverAgain (old : e ∈ xs) (same : e.1 = k) :
    replay step s (xs ++ allocate k :: ys) = none := by
  cases h : replay step s (xs ++ allocate k :: ys) with
  | none => rfl
  | some t => simpa [agrees,allocate,same] using arbitraryCuts h old

theorem acrossRestart (ok : replay step s rows = some t) (old : allocate k ∈ s) :
    step t (allocate k) = none := by
  have prior := irrevocable ok old
  cases h : step t (allocate k) with
  | none => rfl
  | some u => simpa [agrees,allocate] using (applyOne h).2 _ prior

theorem sameClaims {id : List UInt8} (old : presented id a ∈ xs)
    (ok : replay step s (xs ++ presented id b :: ys) = some t) : b = a := by
  simpa [agrees,presented] using arbitraryCuts ok old

theorem coFramed {id : String} (old : landing id i ∈ xs)
    (ok : replay step s (xs ++ landing id j :: ys) = some t) : j = i := by
  simpa [agrees,landing] using arbitraryCuts ok old

theorem compatible (h : History) (good : (xs.reverse ++ h).Pairwise agrees) :
    replay step h xs = some (xs.reverse ++ h) := by
  induction xs generalizing h with
  | nil => simp [replay]
  | cons e es ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at good ⊢
    have tail := (List.pairwise_append.mp good).2.1
    have one : step h e = some (e::h) := by
      have ok : h.all (fun y => decide (agrees e y)) = true := by
        simpa only [List.all_eq_true,decide_eq_true_eq] using (List.pairwise_cons.mp tail).1
      simp only [step,ok,if_true]
    have split := LogReplay.append step h [e] es
    change replay step h (e::es) = (step h e).bind _ at split
    rw [split,one]
    exact ih _ good

theorem exact (xs : History) :
    (replay step [] xs).isSome = true ↔ xs.reverse.Pairwise agrees := by
  constructor
  · intro ok
    obtain ⟨t,run⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨rfl,proof⟩ := accepted run
    simpa using proof (by simp)
  · intro good
    rw [compatible (xs := xs) [] (by simpa using good)]
    rfl

#print axioms applyOne
#print axioms accepted
#print axioms irrevocable
#print axioms observed
#print axioms arbitraryCuts
#print axioms neverAgain
#print axioms acrossRestart
#print axioms sameClaims
#print axioms coFramed
#print axioms compatible
#print axioms exact

end Wvn.IdentityHistory
