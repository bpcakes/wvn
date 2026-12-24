import PrincipalKeys
import FrameIndependence
/- PS-WIRE-TOK-01 and PS-MUT-00. This walker projects signed ancestor
   arrays onto last-parent links. DelegationCut independently checks
   exact prefix equality for every signed link. -/
namespace Wvn.GrantAncestry
open FrameIndependence

abbrev TokenId := List UInt8
structure Token where
  id : TokenId
  parent : Option TokenId
  sponsor : String
  kind : PrincipalKeys.Kind
  issuer : List UInt8
  verified : Bool
  start : Nat
  expiry : Nat
  repos : List String
  read : Bool
  deriving DecidableEq

abbrev Resolver := TokenId → Option Token

def walk (resolve : Resolver) : Nat → Token → Option (List Token)
  | 0,t => if t.parent.isNone then some [t] else none
  | fuel+1,t => match t.parent with
    | none => some [t]
    | some id => do
      let p ← resolve id
      guard (p.id = id)
      let rest ← walk resolve fuel p
      guard (t.id ∉ rest.map Token.id)
      return t::rest

theorem walkStep {id : TokenId} {t : Token} (edge : t.parent = some id)
    (ok : walk resolve (fuel+1) t = some xs) :
    ∃ p tail, resolve id = some p ∧ p.id = id ∧ walk resolve fuel p = some tail ∧
      t.id ∉ tail.map Token.id ∧ xs = t::tail := by
  simp [walk,edge,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨p,h,hit,tail,r,new,eq⟩ := ok
  exact ⟨p,tail,h,hit,r,by simpa using new,eq.symm⟩

theorem bounded (ok : walk resolve fuel t = some xs) :
    xs.head? = some t ∧ xs.length ≤ fuel+1 ∧ (xs.map Token.id).Nodup ∧
    ∃ root ∈ xs, root.parent = none := by
  induction fuel generalizing t xs with
  | zero =>
    simp [walk] at ok
    obtain ⟨edge,rfl⟩ := ok
    simp [edge]
  | succ k ih =>
    cases e : t.parent with
    | none =>
      simp [walk,e] at ok
      subst xs
      simp [e]
    | some id =>
      obtain ⟨p,tail,_,_,hp,fresh,rfl⟩ := walkStep e ok
      obtain ⟨_,le,nd,root,mem,z⟩ := ih hp
      exact ⟨rfl,Nat.succ_le_succ le,by simpa using And.intro fresh nd,
        root,List.mem_cons_of_mem _ mem,z⟩

def good (revoked : List TokenId) (now : Nat) (r : String) (t : Token) :=
  t.verified && t.read && decide (t.start ≤ now ∧ now < t.expiry ∧ r ∈ t.repos ∧ t.id ∉ revoked)

def permit (resolve : Resolver) (revoked : List TokenId) (now : Nat) (r : String) (t : Token) :=
  match walk resolve 8 t with
  | none => false
  | some xs => xs.all (good revoked now r)

theorem cascade (chain : walk resolve 8 t = some xs) (link : parent ∈ xs)
    (denied : parent.id ∈ revoked) : permit resolve revoked now r t = false := by
  apply Bool.eq_false_iff.mpr
  rw [permit,chain]
  intro yes
  have v := List.all_eq_true.mp yes parent link
  simp [good,denied] at v

theorem missingParent {t : Token} {resolve : Resolver} (p : t.parent = some pid) (absent : resolve pid = none) :
    permit resolve revoked now r t = false := by
  simp [permit,walk,p,absent]

theorem repoBound (ok : permit resolve revoked now r t = true) :
    r ∈ t.repos ∧ t.read = true ∧ t.start ≤ now ∧ now < t.expiry ∧ t.id ∉ revoked := by
  unfold permit at ok
  split at ok
  · contradiction
  · rename_i xs chain
    have mem : t ∈ xs := List.mem_of_mem_head? ((bounded chain).1)
    have h := List.all_eq_true.mp ok t mem
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.2.2.2.1,h.1.2,h.2.1,h.2.2.1,h.2.2.2.2⟩

def grant (t : Token) (xs : List Token) : List Key :=
  [.principal t.sponsor,.globalKey t.issuer] ++ xs.map fun k => .tokenChain k.id

theorem conflicts {ancestor : Token} (m : ancestor ∈ xs) :
    admit [⟨[],[.tokenChain ancestor.id]⟩,⟨grant t xs,other⟩] = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have h : Key.tokenChain ancestor.id ∈ grant t xs :=
    List.mem_append_right _ (List.mem_map.mpr ⟨ancestor,m,rfl⟩)
  exact pairConflict ok (by simp) (.inl h)

def sample (i : UInt8) (p : Option TokenId) : Token :=
  ⟨List.replicate 16 i,p,"principal",.human,[],true,0,500,["acme"],true⟩

def root := sample 1 none
def middle := sample 2 (some root.id)
def child := sample 3 (some middle.id)
def lookup (id : TokenId) : Option Token :=
  if id = root.id then some root else if id = middle.id then some middle else none

theorem delegated :
    permit lookup [] 100 "acme" child = true ∧
    permit lookup [root.id] 100 "acme" child = false ∧
    permit lookup [] 100 "payroll" child = false ∧
    permit (fun _ => none) [] 100 "acme" child = false := by decide

-- A child token plus the denial list alone cannot reconstruct transitive
-- parent links if no parent claims have been retained.
def alternate (id : TokenId) : Option Token :=
  if id = middle.id then some {middle with parent := none} else none

theorem parentEvidenceRequired (decideFromChild : Token → List TokenId → Bool) :
    ¬ (∀ resolve, decideFromChild child [root.id] =
        permit resolve [root.id] 100 "acme" child) := by
  intro complete
  have eq := (complete lookup).symm.trans (complete alternate)
  have diff : permit lookup [root.id] 100 "acme" child ≠
      permit alternate [root.id] 100 "acme" child := by decide
  exact diff eq

#print axioms walkStep
#print axioms bounded
#print axioms cascade
#print axioms missingParent
#print axioms repoBound
#print axioms conflicts
#print axioms delegated
#print axioms parentEvidenceRequired

end Wvn.GrantAncestry
