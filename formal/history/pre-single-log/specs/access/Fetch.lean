import Bundles
/- §4.2. Paths in a SkeletonManifest are absolute within one published
   Repository root. A mixed directory is rebuilt from visible leaves.
   Encoding, signature verification and token uniqueness are assumptions. -/
namespace Wvn.Fetch
open Bundles

structure Client where
  who : Recipient
  tokenId : Nat
  repo : Nat

def HasFullRepoRead (c : Client) := entire c.who c.repo
def IsReadRestricted (c : Client) := ¬HasFullRepoRead c
def effective (c : Client) (p : Nat) := can c.who c.repo p

structure Catalog where
  published : Nat → Nat → Prop
  lookup : Nat → Nat → Nat → Option Nat
  stored : Nat → Nat → Prop

structure Leaf where
  path : Nat
  digest : Nat
  deriving DecidableEq

structure Anchored (db : Catalog) (c : Client) (root : Nat) (below : Nat → Prop)
    (entries : List Leaf) : Prop where
  validRoot : db.published c.repo root
  exact : ∀ p b, (Leaf.mk p b) ∈ entries ↔ below p ∧ db.lookup c.repo root p = some b

def Complete (c : Client) (xs : List Leaf) := ∀ x ∈ xs, effective c x.path

open Classical in
noncomputable def projected (c : Client) (xs : List Leaf) :=
  xs.filter (fun x => decide (effective c x.path))

inductive Response where
  | raw (xs : List Leaf)
  | rebuilt (xs : List Leaf)

def copyable (c : Client) (xs : List Leaf) :=
  Complete c xs ∧ (xs ≠ [] ∨ HasFullRepoRead c)

open Classical in
noncomputable def fetchTrees (c : Client) (xs : List Leaf) :=
  if copyable c xs then Response.raw xs else .rebuilt (projected c xs)

variable {c : Client} {db : Catalog} {xs : List Leaf}

theorem raw (c : Client) (xs : List Leaf) :
    fetchTrees c xs = .raw xs ↔ copyable c xs := by
  classical
  by_cases all : copyable c xs <;> simp [fetchTrees,all]

theorem zeroCopy (full : HasFullRepoRead c) :
    fetchTrees c xs = .raw xs := (raw _ _).mpr ⟨fun x _ => full x.path,.inr full⟩

theorem empty (limited : IsReadRestricted c) : fetchTrees c [] = .rebuilt [] := by
  simp [fetchTrees,copyable,projected,show ¬HasFullRepoRead c from limited]

theorem mixed (member : x ∈ xs) (deny : ¬effective c x.path) :
    fetchTrees c xs = .rebuilt (projected c xs) ∧ x ∉ projected c xs := by
  have someHidden : ¬Complete c xs := fun h => deny (h _ member)
  simp [fetchTrees,copyable,projected,someHidden,deny]

theorem verifiedPath (basis : Anchored db c root below xs) (x : Leaf) :
    x ∈ projected c xs ↔
      (below x.path ∧ db.lookup c.repo root x.path = some x.digest) ∧ effective c x.path := by
  cases x
  simp [projected,basis.exact]

theorem hiddenDigest (left right : List Leaf) (p a b : Nat) (deny : ¬effective c p) :
    projected c (left ++ ⟨p,a⟩ :: right) = projected c (left ++ ⟨p,b⟩ :: right) := by
  simp [projected,deny]

structure BlobReadTicket where
  tokenId : Nat
  repo : Nat
  publishedRootRev : Nat
  authorizedPath : Nat
  blob : Nat
  expiresAt : Nat

-- Issuance evidence authenticates the complete signed payload. Use
-- rechecks the exact signed path and the current grant and Sponsor.
structure Minted (db : Catalog) (c : Client) (root path : Nat) (t : BlobReadTicket) : Prop where
  rootField : t.publishedRootRev = root
  pathField : t.authorizedPath = path
  checked : db.published c.repo root
  resolved : db.lookup c.repo root path = some t.blob
  readable : effective c path
  token : t.tokenId = c.tokenId
  repo : t.repo = c.repo
  future : c.who.atTime < t.expiresAt

inductive Route where
  | byId
  | anchored (root path : Nat)
  | issued (t : BlobReadTicket)

inductive Authorized (db : Catalog) (c : Client) (b : Nat) : Route → Prop where
  | direct (full : HasFullRepoRead c) (inside : db.stored c.repo b) : Authorized db c b .byId
  | path (root p : Nat) (basis : db.published c.repo root)
      (exact : db.lookup c.repo root p = some b) (now : effective c p) :
      Authorized db c b (.anchored root p)
  | issued (t : BlobReadTicket) (mint : Client) (root p : Nat)
      (provenance : Minted db mint root p t) (same : t.tokenId = c.tokenId)
      (repo : t.repo = c.repo) (exact : t.blob = b)
      (live : c.who.atTime < t.expiresAt) (now : effective c p) :
      Authorized db c b (.issued t)

theorem noBareId (restricted : IsReadRestricted c) : ¬Authorized db c b .byId := by
  intro allowed
  cases allowed with
  | direct full _ => exact restricted full

theorem noSubtreeRoot (unanchored : ¬db.published c.repo root) :
    ¬Authorized db c b (.anchored root p) := by
  intro allowed
  cases allowed with
  | path _ _ checked _ _ => exact unanchored checked

theorem recipient (ok : Authorized db c b (.issued t)) :
    t.tokenId = c.tokenId ∧ t.repo = c.repo ∧ t.blob = b ∧ c.who.atTime < t.expiresAt := by
  cases ok with
  | issued _ _ _ _ _ same repo exact live _ => exact ⟨same,repo,exact,live⟩

theorem signedPath (ok : Authorized db c b (.issued t)) :
    db.published t.repo t.publishedRootRev ∧
    db.lookup t.repo t.publishedRootRev t.authorizedPath = some b ∧
    effective c t.authorizedPath ∧ c.who.atTime < min c.who.grant.expires t.expiresAt := by
  cases ok with
  | issued t mint r p proof _ _ same live now =>
    rw [proof.rootField,proof.pathField,proof.repo,←same]
    exact ⟨proof.checked,proof.resolved,now,Nat.lt_min.mpr ⟨now.2.1,live⟩⟩

theorem withdrawn {t : BlobReadTicket} (denied : ¬effective c t.authorizedPath) :
    ¬Authorized db c b (.issued t) := fun ok => denied (signedPath ok).2.2.1

theorem currentPath (ok : Authorized db c b route) (limited : IsReadRestricted c) :
    ∃ root p, db.published c.repo root ∧ db.lookup c.repo root p = some b ∧ effective c p := by
  cases ok with
  | direct full _ => exact False.elim (limited full)
  | path r p checked same now => exact ⟨r,p,checked,same,now⟩
  | issued t mint r p proof _ repo same _ now =>
    have eq := proof.repo.symm.trans repo
    exact ⟨r,p,eq ▸ proof.checked,by rw [←eq,←same]; exact proof.resolved,now⟩

theorem expired (late : t.expiresAt ≤ c.who.atTime) : ¬Authorized db c b (.issued t) :=
  fun ok => Nat.not_lt_of_ge late (recipient ok).2.2.2

theorem revoked (stop : ¬c.who.grant.valid c.who.atTime) : ¬Authorized db c b route := by
  intro allowed
  cases allowed with
  | direct full _ => exact stop (full 0).1
  | path _ _ _ _ now => exact stop now.1
  | issued _ _ _ _ _ _ _ _ _ now => exact stop now.1

def Served (db : Catalog) (c : Client) (b : Nat) (route : Route) (edge : Bool) :=
  Authorized db c b route ∧ (edge = true → HasFullRepoRead c)

theorem serverOnly (restricted : IsReadRestricted c) : ¬Served db c b route true :=
  fun ok => restricted (ok.2 rfl)

-- fetchTrees only selects a representation. Sending even an empty
-- result needs a live grant and the correct route. For restricted reads,
-- authorize the requested prefix as well as exposed leaf identities.
def contents : Response → List Leaf
  | .raw entries | .rebuilt entries => entries

theorem visible (c : Client) (xs : List Leaf) :
    contents (fetchTrees c xs) = projected c xs := by
  classical
  by_cases all : copyable c xs
  · rw [(raw _ _).mpr all,contents]
    exact (List.filter_eq_self.mpr fun x h => decide_eq_true (all.1 x h)).symm
  · simp [fetchTrees,all,contents]

inductive TreeRequest where
  | byId (tree : Nat)
  | below (root path : Nat)

inductive DeliverTree (db : Catalog) (c : Client) (xs : List Leaf)
    (under : Nat → Nat → Prop) (edge : Bool) : TreeRequest → Prop where
  | full (tree : Nat) (all : HasFullRepoRead c) (stored : db.stored c.repo tree)
      (contents : ∀ p b, (Leaf.mk p b) ∈ xs ↔ db.lookup c.repo tree p = some b) :
      DeliverTree db c xs under edge (.byId tree)
  | limited (root path : Nat) (direct : edge = false) (permitted : effective c path)
      (basis : Anchored db c root (under path) xs) :
      DeliverTree db c xs under edge (.below root path)

theorem contentsExact (ok : DeliverTree db c xs under edge (.below root path)) (x : Leaf) :
    x ∈ contents (fetchTrees c xs) ↔
      (under path x.path ∧ db.lookup c.repo root x.path = some x.digest) ∧ effective c x.path := by
  cases ok with
  | limited _ _ _ _ basis => rw [visible,verifiedPath basis]

theorem noEmptyBypass (ok : DeliverTree db c xs under edge route) :
    c.who.grant.valid c.who.atTime ∧ c.who.atTime < c.who.grant.expires := by
  cases ok with
  | full _ all _ _ => exact ⟨(all 0).1,(all 0).2.1⟩
  | limited _ _ _ p _ => exact ⟨p.1,p.2.1⟩

theorem restrictedRoute (ok : DeliverTree db c xs under edge route) (limited : IsReadRestricted c) :
    edge = false ∧ ∃ root path, route = .below root path ∧ db.published c.repo root ∧
      effective c path := by
  cases ok with
  | full _ all _ _ => exact False.elim (limited all)
  | limited root path direct permit basis => exact ⟨direct,root,path,rfl,basis.validRoot,permit⟩

theorem omitHidden (left right : List Leaf) (p b : Nat) (deny : ¬effective c p) :
    contents (fetchTrees c (left ++ ⟨p,b⟩ :: right)) =
    contents (fetchTrees c (left ++ right)) := by
  simp [visible,projected,deny]

structure Dictionary where
  repo : Nat
  depth : Nat
  paths : List Nat

def dictionaryOk (c : Client) (d : Dictionary) :=
  d.repo = c.repo ∧ d.depth = 0 ∧ ∀ p ∈ d.paths, effective c p

def rawFrame (c : Client) (xs : List Leaf) (dictionary : Option Dictionary) :=
  copyable c xs ∧ ∀ d, dictionary = some d → dictionaryOk c d

theorem cannotCopy (limited : IsReadRestricted c) (ok : rawFrame c xs dictionary) :
    xs ≠ [] ∧ Complete c xs ∧
      ∀ d, dictionary = some d → d.repo = c.repo ∧ d.depth = 0 ∧ ∀ p ∈ d.paths, effective c p :=
  ⟨ok.1.2.resolve_right limited,ok.1.1,ok.2⟩

theorem deniedDictionary {d : Dictionary} (p : Nat) (used : p ∈ d.paths) (hidden : ¬effective c p) :
    ¬rawFrame c xs (some d) := fun ok => hidden ((ok.2 d rfl).2.2 _ used)

#print axioms raw
#print axioms zeroCopy
#print axioms empty
#print axioms mixed
#print axioms verifiedPath
#print axioms hiddenDigest
#print axioms noBareId
#print axioms noSubtreeRoot
#print axioms recipient
#print axioms signedPath
#print axioms withdrawn
#print axioms currentPath
#print axioms expired
#print axioms revoked
#print axioms serverOnly
#print axioms visible
#print axioms contentsExact
#print axioms noEmptyBypass
#print axioms restrictedRoute
#print axioms omitHidden
#print axioms cannotCopy
#print axioms deniedDictionary
end Wvn.Fetch
