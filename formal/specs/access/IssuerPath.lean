import CallerGrant

/- PS-MUT-00 and PS-WIRE-TOK-01. Read a TokenIssuer owner for
   each enrolled signer. For a holder-only child the closest enrolled
   ancestor gives the very same set of keys as omitting that optional
   lookup. Every issuer and holder key is still read separately. -/
namespace Wvn.IssuerPath
open DelegatedGrant (Grant)
open CallerEvidence (Registry access)
open FrameIndependence (Key)

def propagate (r : Registry) (s : String) : List Grant → List String
  | [] => []
  | g::gs =>
    let next := (r g.issuer).getD s
    next :: propagate r next gs

def assign (r : Registry) : List Grant → Option (List String)
  | [] => none
  | g::gs => do
    let first ← r g.issuer
    return first :: propagate r first gs

theorem reach (gs : List Grant) (s : String) :
    who ∈ s :: propagate r s gs ↔ who = s ∨ ∃ g ∈ gs, r g.issuer = some who := by
  induction gs generalizing s with
  | nil => simp [propagate]
  | cons g gs ih =>
    rw [propagate,List.mem_cons,ih]
    simp only [List.mem_cons]
    cases h : r g.issuer <;> simp only [Option.getD_some,Option.getD_none] <;> grind

theorem exact (ok : assign r gs = some resolved) :
    resolved.length = gs.length ∧
    ∀ who, who ∈ resolved ↔ ∃ g ∈ gs, r g.issuer = some who := by
  cases gs with
  | nil => contradiction
  | cons g gs =>
    simp [assign,Option.bind_eq_some_iff] at ok
    obtain ⟨s,root,rfl⟩ := ok
    have length (xs : List Grant) (n : String) : (propagate r n xs).length = xs.length := by
      induction xs generalizing n with
      | nil => rfl
      | cons a xs ih => simp [propagate,ih]
    constructor
    · simp [length]
    · intro who
      rw [reach]
      simp only [List.mem_cons]
      grind

theorem dependencies (ok : assign r gs = some resolved) :
    (Key.keyOwner 1 who) ∈ access r gs ↔ who ∈ resolved := by
  rw [(exact ok).2]
  simp only [access,List.mem_flatMap,CallerEvidence.actorReads,CallerEvidence.ownerReads,
    CallerEvidence.localReads,List.mem_append,List.mem_cons,List.mem_map]
  simp [CheckedFrame.key]

theorem total (ok : CallerGrant.delegated c v q rows rules sig = some (.delegated gs)) :
    ∃ owners, assign (CallerGrant.resolve c) gs = some owners ∧
      owners.length = gs.length ∧ ∀ who, who ∈ owners ↔
        Key.keyOwner 1 who ∈ CallerGrant.reads c q (.delegated gs) := by
  obtain ⟨parsed,g,_,_,last,_,allowed,_⟩ := CallerGrant.ancestry ok
  cases gs with
  | nil => contradiction
  | cons first gs =>
    have root := (DelegationCut.exactAncestors (xs := []) (g := first) (ys := gs) allowed).2
    have enrolled : first.issuer ∈ c.cut.live.issuers := by simpa [DelegationCut.edge] using root
    simp [CallerGrant.tokens,guard,Option.bind_eq_some_iff] at parsed
    obtain ⟨_,_,_,known,_⟩ := parsed
    simp [CallerGrant.rooted,enrolled] at known
    obtain ⟨id,bound⟩ := Option.isSome_iff_exists.mp known
    have resolved : assign (CallerGrant.resolve c) (first :: gs) =
        some (id :: propagate (CallerGrant.resolve c) id gs) := by simp [assign,bound]
    refine ⟨_,resolved,(exact resolved).1,fun who => ?_⟩
    simpa [CallerGrant.reads,RoleMatrix.reads,RoleMatrix.required] using
      (dependencies (who := who) resolved).symm

theorem fenced (ok : assign r gs = some resolved) (member : who ∈ resolved) :
    FrameIndependence.admit [⟨[],[.keyOwner 1 who]⟩,⟨access r gs,writes⟩] = false := by
  obtain ⟨g,inChain,owner⟩ := (exact ok).2 who |>.mp member
  exact CallerEvidence.issuerRevocation inChain owner

theorem holderOnly (r : Registry) (head child : Grant) (root : r head.issuer = some owner)
    (external : r child.issuer = none) :
    assign r [head,child] = some [owner,owner] := by simp [assign,root,propagate,external]

#print axioms reach
#print axioms exact
#print axioms dependencies
#print axioms total
#print axioms fenced
#print axioms holderOnly

end Wvn.IssuerPath
