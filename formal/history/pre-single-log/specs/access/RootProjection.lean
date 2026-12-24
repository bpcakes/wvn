import TokenWire
import FrameKeys
/- sharded WIRE-CTL-01..06 and sharded WIRE-TOK-01. Executable authority
   projection of singleton, already authenticated control entries.
   The caller supplies command signature validity and the Repository's
   projected denials. Planner, ledger and frame checks are separate. -/
namespace Wvn.RootProjection
open WireCbor WireAtoms Footprints Capabilities

structure Root where
  id : Nat
  kind : PrincipalKind
  key : ByteArray

structure State where
  roots : List Root
  agents : List (Nat × Nat)
  issuers : List Nat
  roles : List (Option Nat × Nat × Nat)
  roster : List Nat
  names : List Nat
  keys : List Nat

def genesis (payload : Data) : Option State := do
  let .array [.text root,.nat kind,.bytes auth,.text iss,.bytes pk] := payload | none
  guard (FrameWire.genesis payload = true)
  let r := name root
  let k := octets pk
  let who : Root := ⟨r,← TokenWire.principal kind,auth⟩
  return ⟨[who],[],[k],[(none,r,0)],[],[r,name iss],[octets auth,k]⟩

def rootAt (s : State) (a : Nat) := s.roots.find? (fun r => decide (r.id = a))
def global (s : State) (a : Nat) := (rootAt s a).isSome && decide ((none,a,0) ∈ s.roles)

theorem bootstrap (ok : genesis (.array [.text r,.nat kind,.bytes k,.text i,.bytes pk]) = some s) :
    global s (name r) = true ∧ s.issuers = [octets pk] ∧ s.roster = [] ∧
    name r ≠ name i ∧ octets k ≠ octets pk ∧
    (rootAt s (name r)).map Root.key = some k := by
  simp [genesis,FrameWire.genesis,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_,_,different,_,_,distinct⟩,_,_,rfl⟩ := ok
  refine ⟨by simp [global,rootAt],rfl,rfl,?_,?_,by simp [rootAt]⟩
  · exact fun h => different (names _ _ h)
  · exact fun h => distinct (WireAtoms.bytes _ _ h)

def fresh (s : State) (who : Nat) (key : Option Nat) : Option State := do
  guard (who ∉ s.names ∧ ∀ k ∈ key.toList, k ∉ s.keys)
  return {s with names := who::s.names,keys := key.toList ++ s.keys}

theorem permanent {id : Nat} (ok : fresh s id key = some t) : id ∉ s.names ∧ id ∈ t.names ∧
    (∀ i ∈ s.names, i ∈ t.names) ∧ (∀ k ∈ s.keys, k ∈ t.keys) ∧
    (∀ k, key = some k → k ∉ s.keys ∧ k ∈ t.keys) := by
  simp [fresh,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨new,unused⟩,rfl⟩ := ok
  refine ⟨new,.head _,fun i h => .tail _ h,fun k h => List.mem_append_right _ h,?_⟩
  intro k hit
  exact ⟨unused k hit,List.mem_append_left _ (by simp [hit])⟩

def grant (s : State) (tag : Nat) (repo : Option Nat) (a id role : Nat) : Option State := do
  guard ((rootAt s a).isSome ∧ (repo.toList.all (· ∈ s.roster)) ∧
    (global s a ∨ (role ≥ 2 ∧ (repo,a,1) ∈ s.roles)) ∧
    ((rootAt s id).isSome ∨ (s.agents.lookup id).isSome))
  let key := (repo,id,role)
  let next := {s with roles := if tag = 5 then key :: s.roles else s.roles.filter (· != key)}
  guard (next.roots.any fun r => global next r.id)
  return next

theorem preserves {id : Nat} (ok : grant s tag repo a id role = some t) :
    t.names = s.names ∧ t.keys = s.keys ∧ ∃ r ∈ t.roots, global t r.id = true := by
  simp [grant,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,yes,rfl⟩ := ok
  exact ⟨rfl,rfl,yes⟩

def action (s : State) : Nat → Data → Option State
  | 1,.array [.text repo,.text a] => do
    guard (global s (name a) ∧ s.roster.length < 65535)
    let t ← fresh s (name repo) none
    return {t with roster := name repo :: s.roster}
  | 2,.array [.text id,.nat kind,.text root,auth,.text a,_,_] => do
    guard (global s (name a))
    if kind = 2 then
      guard ((rootAt s (name root)).isSome)
      let t ← fresh s (name id) none
      return {t with agents := (name id,name root) :: s.agents}
    else
      let .bytes key := auth | none
      let t ← fresh s (name id) (some (octets key))
      let r : Root := ⟨name id,← TokenWire.principal kind,key⟩
      return {t with roots := r :: s.roots}
  | 3,.array [.text id,.bytes key,.text a,_,_] => do
    guard (global s (name a))
    let t ← fresh s (name id) (some (octets key))
    return {t with issuers := octets key :: s.issuers}
  | 4,.array [.bytes key,.text runner,.text repo,_,_,_,_,.text a,_,_] => do
    guard (global s (name a) ∧ name repo ∈ s.roster)
    fresh s (name runner) (some (octets key))
  | tag,.array [scope,.text id,.nat role,.text a,_,_] => do
    guard (tag = 5 ∨ tag = 6)
    grant s tag (FrameKeys.nameField scope) (name a) (name id) role
  | _,_ => none

def project (first : ByteArray) (inputs : List (ByteArray × Bool)) : Option State := do
  let .array [.nat 0,body] ← ProtocolCbor.read first | none
  let s ← genesis body
  inputs.foldlM (fun t entry => do
    let .array [.nat tag,payload] ← ProtocolCbor.read entry.1 | none
    guard (entry.2 ∧ FrameWire.control 1 0 tag payload)
    action t tag payload) s

def live (s : State) (denied : List Subject) : TokenWire.Live where
  ids := name
  registry a := if .sponsor a ∈ denied then none else (rootAt s a).map Root.kind
  sponsored actor sponsor :=
    decide (actor = sponsor ∨ (name actor,name sponsor) ∈ s.agents)
  issuer pk := decide (octets pk ∈ s.issuers ∧ .issuer (octets pk) ∉ denied)
  active token := decide (.token (octets token) ∉ denied)

def accept (verify : TokenWire.Verify) (s : State) (denied : List Subject) (t : Nat)
    (raw : ByteArray) : Option TokenWire.Claims := do
  let c ← TokenWire.accept verify (live s denied) t raw
  guard (name c.repo ∈ s.roster)
  return c

theorem grounded (ok : accept verify s denied t raw = some c) :
    name c.repo ∈ s.roster ∧ octets c.issuer ∈ s.issuers ∧
    Revocation.Subject.issuer (octets c.issuer) ∉ denied ∧ Revocation.Subject.token (octets c.token) ∉ denied ∧
    Revocation.Subject.sponsor (name c.sponsor) ∉ denied ∧
    (rootAt s (name c.sponsor)).map Root.kind = some c.kind ∧
    (c.actor = c.sponsor ∨ (name c.actor,name c.sponsor) ∈ s.agents) := by
  simp [accept,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨token,repo⟩ := ok
  obtain ⟨_,issuer,root,agent,active,_⟩ := TokenWire.grants token
  simp only [live,decide_eq_true_eq] at issuer root agent active
  split at root
  · contradiction
  · exact ⟨repo,issuer.1,issuer.2,active,by assumption,root,agent⟩

#print axioms bootstrap
#print axioms permanent
#print axioms preserves
#print axioms grounded
end Wvn.RootProjection
