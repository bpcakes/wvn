import DelegatedGrant

/- PS-WIRE-TOK-01 and PS-MUT-00. The chain is presented root to leaf.
   At the requested Repository, check the opened path rules
   at every edge. Path languages are unions of segment-prefix cones. -/
namespace Wvn.DelegationCut
open FrameIndependence (Key)
open GrantAncestry (TokenId)
open DelegatedGrant (Grant record)
open RepositoryAccess (Path)

structure Snapshot where
  now : Nat
  issuers : List SequenceWire.Digest
  sponsors : List (String × Nat)
  revoked : List TokenId
  holders : List SequenceWire.Digest
  seeds : DelegatedGrant.Settings
  tokHash : EntryMerkle.Hash
  enrolled : List (String × Nat × String)
  deniedActors : List String

structure Request where
  actor : String
  sponsor : String
  kind : Nat
  verb : Nat
  repo : String
  touched : List Path

def resolver (chain : List Grant) : GrantAncestry.Resolver :=
  fun i => (chain.find? (fun g => g.id == i)).map record

-- Enrollment is permanent. Keep the roster separate from live Sponsor
-- grants so a revoked Human cannot be reinterpreted as a fresh handle.
def represents (s : Snapshot) (g : Grant) : Bool :=
  decide (g.actor ∉ s.deniedActors ∧ g.sponsor ∉ s.deniedActors) &&
    (decide (g.actor = g.sponsor) || s.enrolled.all fun row =>
      decide (row.1 = g.actor → row.2 = (2,g.sponsor)))

def bound (s : Snapshot) (q : Request) (g : Grant) :=
  represents s g && (g.repos.any (DelegatedGrant.scope s.tokHash s.seeds g.root q.repo g.lanes) &&
  DelegatedGrant.holderKey s.tokHash g &&
  g.holder.all fun kid => decide (kid ∈ s.holders))

theorem scopeBound (ok : bound s q g = true) :
    (∃ d ∈ g.repos, DelegatedGrant.scope s.tokHash s.seeds g.root q.repo g.lanes d = true) ∧
    DelegatedGrant.holderKey s.tokHash g = true ∧
    ∀ k, g.holder = some k → k ∈ s.holders := by
  unfold bound at ok
  simpa [Option.all_eq_true,and_assoc] using (Bool.and_eq_true_iff.mp ok).2

def valid (s : Snapshot) (q : Request) (g : Grant) :=
  decide (g.sponsor = q.sponsor ∧ g.kind = q.kind ∧ g.kind ≤ 1 ∧
          (g.sponsor,g.kind) ∈ s.sponsors ∧ (g.issuer ∈ s.issuers ∨ g.issuer ∈ s.holders) ∧
          q.verb ≤ 10 ∧ g.verbs.testBit q.verb = true ∧
          g.start ≤ s.now ∧ s.now < g.expiry ∧ g.id ∉ s.revoked ∧ bound s q g = true) &&
  (if q.verb = 0 then decide (q.touched = []) else RepositoryAccess.mutates q.touched g.lanes)

def below (xs ys : List Path) : Bool :=
  xs.all fun x => ys.any fun y => y.isPrefixOf x

def attenuates (p g : Grant) : Bool :=
  decide (g.sponsor = p.sponsor ∧ g.kind = p.kind ∧ p.start ≤ g.start ∧ g.expiry ≤ p.expiry) &&
  (List.range 11).all (fun i => decide (g.verbs.testBit i = true → p.verbs.testBit i = true)) &&
  below g.lanes.allow p.lanes.allow && below p.lanes.deny g.lanes.deny

def edge (s : Snapshot) (p : Option Grant) (g : Grant) : Bool :=
  match p with
  | none => decide (g.issuer ∈ s.issuers)
  | some last => attenuates last g && decide (g.issuer ∈ s.issuers ∨
      (last.holder = some g.issuer ∧ g.issuer ∈ s.holders))

def links (s : Snapshot) (seen : List Grant) : List Grant → Bool
  | [] => true
  | g::gs => decide (g.ancestors = seen.map Grant.id) &&
    edge s seen.getLast? g && links s (seen ++ [g]) gs

def approve (s : Snapshot) (q : Request) (chain : List Grant) : Bool :=
  match chain.getLast? with
  | none => false
  | some g =>
    decide (q.actor = g.actor ∧
      GrantAncestry.walk (resolver chain) 8 (record g) = some (chain.reverse.map record)) &&
    links s [] chain && chain.all (valid s q)

def reads (chain : List Grant) : List Key :=
  chain.flatMap fun g => [Key.principal g.sponsor,.principal g.actor,.globalKey (record g).issuer,.tokenChain g.id]

theorem inspect (ok : approve s q chain = true) :
    (∃ head, chain.getLast? = some head ∧ q.actor = head.actor ∧
      GrantAncestry.walk (resolver chain) 8 (record head) = some (chain.reverse.map record)) ∧
    links s [] chain = true ∧ ∀ g ∈ chain, valid s q g = true := by
  unfold approve at ok
  split at ok
  · contradiction
  · rename_i g hit
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    exact ⟨⟨g,hit,ok.1.1⟩,ok.1.2,ok.2⟩

theorem finiteEvidence (ok : approve s q chain = true) :
    chain.length ≤ 9 ∧ (chain.map Grant.id).Nodup ∧ ∃ g ∈ chain, g.parent = none := by
  obtain ⟨⟨_,_,_,walk⟩,_⟩ := inspect ok
  obtain ⟨_,len,unique,last⟩ := GrantAncestry.bounded walk
  obtain ⟨root,mem,absent⟩ := last
  obtain ⟨g,link,rfl⟩ := List.mem_map.mp mem
  rw [List.map_map,List.map_reverse,(List.reverse_perm _).nodup_iff] at unique
  exact ⟨by simpa using len,unique,g,by simpa using link,absent⟩

theorem atSplit (xs : List Grant) (ok : links s pre (xs ++ g :: ys) = true) :
    g.ancestors = (pre ++ xs).map Grant.id ∧ edge s (pre ++ xs).getLast? g = true := by
  induction xs generalizing pre with
  | nil => simp [links] at ok ⊢; exact ⟨ok.1.1,ok.1.2⟩
  | cons x xs ih =>
    simp only [List.cons_append,links,Bool.and_eq_true] at ok
    simpa using ih ok.2

theorem exactAncestors (ok : approve s q (xs ++ g :: ys) = true) :
    g.ancestors = xs.map Grant.id ∧ edge s xs.getLast? g = true := by
  simpa using atSplit xs (inspect ok).2.1

theorem child (ok : approve s q (xs ++ p :: g :: ys) = true) :
    attenuates p g = true ∧ (g.issuer ∈ s.issuers ∨
      (p.holder = some g.issuer ∧ g.issuer ∈ s.holders)) := by
  have h := (exactAncestors (xs := xs ++ [p]) (g := g) (ys := ys)
    (s := s) (q := q) (by simpa using ok)).2
  simpa [edge] using h

theorem nested (ok : below xs ys = true) (m : x ∈ xs) :
    ∃ y ∈ ys, y <+: x := by
  simpa using List.all_eq_true.mp ok x m

theorem pathSubset (ok : attenuates p g = true)
    (childOK : RepositoryAccess.write path g.lanes = true) :
    RepositoryAccess.write path p.lanes = true := by
  obtain ⟨⟨_,a⟩,b⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  obtain ⟨⟨x,m,h⟩,deny⟩ := RepositoryAccess.writeIff.mp childOK
  obtain ⟨y,mem,sub⟩ := nested a m
  refine RepositoryAccess.writeIff.mpr ⟨⟨y,mem,sub.trans h⟩,?_⟩
  intro d dm belowD
  obtain ⟨z,zm,pref⟩ := nested b dm
  exact deny z zm (pref.trans belowD)

theorem rightsSubset (ok : attenuates p g = true) (bit : i < 11) :
    (g.verbs.testBit i = true → p.verbs.testBit i = true) ∧
      p.start ≤ g.start ∧ g.expiry ≤ p.expiry := by
  simp only [attenuates,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨_,_,b,e⟩,mask⟩,_⟩,_⟩ := ok
  exact ⟨mask i (List.mem_range.mpr bit),b,e⟩

theorem allLinks (ok : approve s q chain = true) (m : g ∈ chain) :
    g.sponsor = q.sponsor ∧ g.kind = q.kind ∧ g.kind ≤ 1 ∧
      (g.sponsor,g.kind) ∈ s.sponsors ∧ (g.issuer ∈ s.issuers ∨ g.issuer ∈ s.holders) ∧
      q.verb ≤ 10 ∧ g.verbs.testBit q.verb = true ∧
      g.start ≤ s.now ∧ s.now < g.expiry ∧ g.id ∉ s.revoked ∧ bound s q g = true :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ((inspect ok).2.2 g m)).1

theorem agentOnly (ok : approve s q chain = true) (m : g ∈ chain)
    (other : g.actor ≠ g.sponsor) (found : (g.actor,kind,owner) ∈ s.enrolled) :
    kind = 2 ∧ owner = g.sponsor := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,limit⟩ := allLinks ok m
  have yes := (Bool.and_eq_true_iff.mp limit).1
  simp [represents,other,List.all_eq_true] at yes
  exact (yes.2 _ _ _ found).resolve_left (fun h => h rfl)

theorem noImpersonation (m : g ∈ chain) (other : g.actor ≠ g.sponsor)
    (found : (g.actor,kind,owner) ∈ s.enrolled) (root : kind < 2 ∨ owner ≠ g.sponsor) :
    approve s q chain = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨rfl,rfl⟩ := agentOnly ok m other found
  simp at root

theorem liveActors (ok : approve s q chain = true) (m : g ∈ chain) :
    g.actor ∉ s.deniedActors ∧ g.sponsor ∉ s.deniedActors := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,limit⟩ := allLinks ok m
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp limit).1).1

-- The check covers T_0 and every intermediate holder, even when the
-- subject has never appeared in the permanent enrollment registry.
theorem actorRevoked (m : g ∈ chain) (denied : g.actor ∈ s.deniedActors) :
    approve s q chain = false :=
  Bool.eq_false_iff.mpr fun ok => (liveActors ok m).1 denied

theorem noRevoked (m : g ∈ chain) (revoked : g.id ∈ s.revoked) : approve s q chain = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_,_,_,_,_,_,_,_,_,notRevoked,_⟩ := allLinks h m
  exact notRevoked revoked

theorem noWidening (ok : approve s q chain = true) (notRead : q.verb ≠ 0)
    (link : g ∈ chain) (item : path ∈ q.touched) :
    (∃ a ∈ g.lanes.allow, a <+: path) ∧ (∀ d ∈ g.lanes.deny, ¬ d <+: path) := by
  have lanes := (Bool.and_eq_true_iff.mp ((inspect ok).2.2 g link)).2
  rw [if_neg notRead] at lanes
  exact RepositoryAccess.writeIff.mp (List.all_eq_true.mp lanes path item)

theorem dependencies {chain : List Grant} (link : g ∈ chain) :
    Key.principal g.sponsor ∈ reads chain ∧ Key.principal g.actor ∈ reads chain ∧
    Key.globalKey (record g).issuer ∈ reads chain ∧ Key.tokenChain g.id ∈ reads chain := by
  refine ⟨List.mem_flatMap.mpr ⟨g,link,by simp⟩,List.mem_flatMap.mpr ⟨g,link,by simp⟩,
    List.mem_flatMap.mpr ⟨g,link,by simp⟩,
    List.mem_flatMap.mpr ⟨g,link,by simp⟩⟩

theorem cannotRevoke {chain : List Grant} (link : g ∈ chain)
    (deny : k = Key.principal g.sponsor ∨ k = .principal g.actor ∨ k = .globalKey (record g).issuer ∨ k = .tokenChain g.id) :
    FrameIndependence.admit [⟨[],[k]⟩,⟨reads chain,writes⟩] = false := by
  obtain ⟨a,b,c,d⟩ := dependencies link
  have hit : k ∈ reads chain := by rcases deny with rfl | rfl | rfl | rfl <;> assumption
  apply Bool.eq_false_iff.mpr
  intro ok
  exact FrameIndependence.pairConflict (k := k) ok (by simp) (.inl hit)

#print axioms scopeBound
#print axioms inspect
#print axioms finiteEvidence
#print axioms atSplit
#print axioms exactAncestors
#print axioms child
#print axioms nested
#print axioms pathSubset
#print axioms rightsSubset
#print axioms allLinks
#print axioms agentOnly
#print axioms noImpersonation
#print axioms liveActors
#print axioms actorRevoked
#print axioms noRevoked
#print axioms noWidening
#print axioms dependencies
#print axioms cannotRevoke

end Wvn.DelegationCut
