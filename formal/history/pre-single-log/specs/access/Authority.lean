/-
§§1, 3.1, 4, 8. Functional authorization. Locations are normalized logical
paths, including both endpoints of a move, with a Repository and an
operation. Resolving paths, authenticating the caller, validating signatures
and deriving the footprint are trusted prerequisites. Timing is excluded.
-/
namespace Wvn.Authority

structure Place where
  repo : Nat
  path : Nat
  deriving DecidableEq

structure Grant where
  repo : Nat
  actor : Nat
  sponsor : Nat
  expires : Nat
  verb : Nat → Prop
  allow : Nat → Prop
  deny : Nat → Prop
  valid : Nat → Prop

def EffectivePath (g : Grant) (path : Nat) := g.allow path ∧ ¬g.deny path
def Restricted (g : Grant) := ¬∀ p, EffectivePath g p

theorem allowOnly (g : Grant) (p : Nat) (outside : ¬g.allow p) : Restricted g :=
  fun full => outside (full p).1

def May (g : Grant) (atTime actor op : Nat) (p : Place) :=
  g.valid atTime ∧ atTime < g.expires ∧ actor = g.actor ∧ p.repo = g.repo ∧
  g.verb op ∧ EffectivePath g p.path

-- Every link is checked at the same instant. Requiring ancestor validity
-- models revocation of a sponsor's authority.
inductive Delegated (root : Grant) : Grant → Prop where
  | self : Delegated root root
  | child {parent : Grant} (prev : Delegated root parent) (g : Grant)
      (sameRepo : g.repo = parent.repo) (sponsor : g.sponsor = parent.sponsor)
      (time : g.expires ≤ parent.expires) (live : ∀ t, g.valid t → parent.valid t)
      (verbs : ∀ v, g.verb v → parent.verb v)
      (paths : ∀ p, g.allow p → parent.allow p)
      (deny : ∀ p, parent.deny p → g.deny p)
      (strict : ∃ t op p, May parent t parent.actor op p ∧ ¬May g t g.actor op p) :
      Delegated root g

theorem attenuated {root g : Grant} (chain : Delegated root g)
    {t op : Nat} {p : Place} (ok : May g t g.actor op p) :
    g.sponsor = root.sponsor ∧ May root t root.actor op p := by
  induction chain with
  | self => exact ⟨rfl,ok⟩
  | child _ _ repo sponsor time live verbs paths deny _ ih =>
    obtain ⟨valid,now,_,belongs,verb,allow,refused⟩ := ok
    have ancestor := ih ⟨live t valid,Nat.lt_of_lt_of_le now time,rfl,belongs.trans repo,
      verbs _ verb, paths _ allow, fun h => refused (deny _ h)⟩
    exact ⟨sponsor.trans ancestor.1,ancestor.2⟩

variable {V : Type}
abbrev DB (V : Type) := Place → Option V

open Classical in
noncomputable def view (s : DB V) (permitted : Place → Prop) : DB V :=
  fun p => if permitted p then s p else none

def reusable (s : DB V) (permitted : Place → Prop) (b : V) :=
  ∃ p, view s permitted p = some b

-- Includes negative answers from the reuse query, even if a different
-- Repository contains the same content under its own physical key.
theorem indistinguishable {s t : DB V} {allowed : Place → Prop}
    (same : ∀ p, allowed p → s p = t p) :
    view s allowed = view t allowed ∧
    ∀ b, reusable s allowed b ↔ reusable t allowed b := by
  have eq : view s allowed = view t allowed := by
    funext p
    by_cases valid : allowed p
    · simp [view, valid, same p valid]
    · simp [view, valid]
  exact ⟨eq,fun _ => by simp [reusable,eq]⟩

def Change (s t : DB V) (g : Grant) (now actor op : Nat) :=
  ∀ p, s p ≠ t p → May g now actor op p

theorem unaffected {s t : DB V} {g : Grant} {now actor op : Nat}
    (accepted : Change s t g now actor op) {p : Place}
    (outside : p.repo ≠ g.repo ∨ g.deny p.path ∨ g.expires ≤ now) : s p = t p := by
  apply Classical.byContradiction
  intro changed
  obtain ⟨_,valid,_,repo,_,_,deny⟩ := accepted p changed
  rcases outside with other | excluded | expired
  · exact other repo
  · exact deny excluded
  · exact Nat.not_lt_of_ge expired valid

-- Wire events omit credentials and signed locations by construction.
-- The daemon can coalesce a miss into a single internal read. Both hit
-- and miss trim the response independently for every subscriber.
inductive Principal where
  | daemon | cli | slot | runner
  deriving DecidableEq

inductive Event where
  | request (caller : Principal)
  | objectIO (caller : Principal)
  | stream (toClient : Principal) (included : Place → Prop)

def Permitted (allowed : Principal → Place → Prop) : Event → Prop
  | .request _ => True
  | .objectIO who => who = .daemon
  | .stream who included => ∀ p, included p → allowed who p

structure Fetch where
  actor : Principal
  cold : Bool
  frames : Place → Prop

def wire (allowed : Principal → Place → Prop) (q : Fetch) : List Event :=
  [.request q.actor] ++ (if q.cold then [.objectIO .daemon] else []) ++
  [.stream q.actor (fun p => q.frames p ∧ allowed q.actor p)]

theorem serverOnly (allowed : Principal → Place → Prop) (requests : List Fetch) :
    ∀ e, e ∈ requests.flatMap (wire allowed) → Permitted allowed e := by
  intro event member
  obtain ⟨q,_,h⟩ := List.mem_flatMap.mp member
  cases cold : q.cold <;> simp [wire, cold] at h
  · rcases h with rfl | rfl
    · exact True.intro
    · exact fun _ hit => hit.2
  · rcases h with rfl | rfl | rfl
    · exact True.intro
    · exact rfl
    · exact fun _ hit => hit.2

#print axioms allowOnly
#print axioms attenuated
#print axioms indistinguishable
#print axioms unaffected
#print axioms serverOnly
end Wvn.Authority
