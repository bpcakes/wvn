import Reachability
import PolicyWire
import ApprovalDecision
/- sharded WIRE-POL-01. The LockNode tuple lacks an edge key. Pass a
   separate assignment to expose this remaining choice. Same text
   labels do not imply identical Nodes or identical dependency Edges. -/
namespace Wvn.LockBinding
open WireCbor

inductive Package where
  | workspace (name version manifest : String)
  | external (name version uri pin : String)
  deriving DecidableEq

def Package.localNode : Package → Bool
  | .workspace .. => true
  | .external .. => false

def isHex (c : Char) := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def fullOid (pin : String) :=
  decide (pin.length = 40 ∨ pin.length = 64) && pin.toList.all isHex

-- A conservative interpretation for registry+ and git+ sources.
-- Unsupported URI families and multiple fragments cannot justify a pin.
def pinned (uri pin : String) :=
  if uri.startsWith "git+" then
    match uri.splitOn "#" with
    | [repo,oid] => decide (4 < repo.length ∧ oid = pin) && fullOid oid
    | _ => false
  else uri.startsWith "registry+" && decide (9 < uri.length ∧ pin ≠ "")

theorem git (scheme : uri.startsWith "git+" = true) (ok : pinned uri pin = true) :
    (pin.length = 40 ∨ pin.length = 64) ∧ (∀ c ∈ pin.toList, isHex c = true) ∧
    ∃ repo, uri.splitOn "#" = [repo,pin] := by
  simp only [pinned,scheme,if_true] at ok
  split at ok
  · rename_i repo oid pair
    simp [fullOid] at ok
    obtain ⟨⟨_,rfl⟩,width,digits⟩ := ok
    exact ⟨width,digits,_,pair⟩
  · contradiction

theorem checksum (ok : pinned uri pin = true) : pin ≠ "" := by
  by_cases scheme : uri.startsWith "git+" = true
  · have length := (git scheme ok).1
    rintro rfl
    simp at length
  · simp [pinned,scheme] at ok
    exact ok.2.2

def package : Data → Option Package
  | .array [.nat 0,.array [.text n,.text v,.text p]] => some (.workspace n v p)
  | .array [.nat 1,.array [.text n,.text v,.text u,.text h]] =>
    if pinned u h then some (.external n v u h) else none
  | _ => none

structure Arrow where
  src : String
  dst : String
  kind : Nat
  deriving DecidableEq

def arrow : Data → Option Arrow
  | .array [.text a,.text b,.nat k] => some ⟨a,b,k⟩
  | _ => none

def key : Data → Option String
  | .text t => some t
  | _ => none

structure Input where
  format : Nat
  packages : List Package
  arrows : List Arrow
  live : List String

def parse (raw : ByteArray) : Option Input := do
  let d ← ProtocolCbor.read raw
  guard (PolicyWire.graph d)
  let .array [_,.nat k,.array nodes,.array arrows,.array live] := d | none
  return ⟨k,← nodes.mapM package,← arrows.mapM arrow,← live.mapM key⟩

theorem shape (ok : parse raw = some x) :
    ∃ d, ProtocolCbor.Canonical raw d ∧ PolicyWire.graph d = true := by
  unfold parse at ok
  cases h : ProtocolCbor.read raw with
  | none => simp [h] at ok
  | some d =>
    refine ⟨d,ProtocolCbor.exact.mp h,?_⟩
    cases t : PolicyWire.graph d with
    | true => rfl
    | false => simp [h,t,guard,failure] at ok

abbrev Bindings := List (String × Package)

def find (table : Bindings) (name : String) := (table.find? fun x => decide (x.1 = name)).map Prod.snd

inductive Item where
  | pkg (p : Package)
  | dep (a b : Package) (kind : Nat)
  deriving DecidableEq

def dependency (table : Bindings) (e : Arrow) : Option Item := do
  return .dep (← find table e.src) (← find table e.dst) e.kind

def links (g : Input) := g.arrows.map fun e => (e.src,e.dst)

def eligible (g : Input) (keys roots : List String) : Bool :=
  let table := keys.zip g.packages
  decide (keys.length = g.packages.length ∧ keys.Nodup ∧ roots.Nodup ∧
    g.packages.Nodup ∧ g.arrows.Nodup) &&
  keys.all (fun k => WireFields.text 1 512 (.text k)) &&
  roots.all (fun k => (find table k).any Package.localNode) &&
  g.arrows.all (fun a => decide (a.src ∈ keys ∧ a.dst ∈ keys)) &&
  Reachability.verify (links g) roots g.live

theorem exact (ok : eligible g keys roots = true) :
    keys.Nodup ∧ g.live.Nodup ∧ ∀ x, x ∈ g.live ↔ Reachability.reachable (links g) roots x := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1.2.1,Reachability.exact ok.2⟩

theorem edgeIdentity (ok : dependency table e = some item) :
    ∃ a b, find table e.src = some a ∧ find table e.dst = some b ∧ item = .dep a b e.kind := by
  simp [dependency,Option.bind_eq_some_iff] at ok
  obtain ⟨a,l,b,r,rfl⟩ := ok
  exact ⟨_,_,l,r,rfl⟩

theorem sameEdge
    (left : dependency table e = some item) (right : dependency table' f = some item) :
    find table e.src = find table' f.src ∧ find table e.dst = find table' f.dst ∧ e.kind = f.kind := by
  obtain ⟨a,b,l,r,rfl⟩ := edgeIdentity left
  obtain ⟨x,y,u,v,eq⟩ := edgeIdentity right
  simp only [Item.dep.injEq] at eq
  simp [l,r,u,v,eq]

-- Two different source bindings satisfy the same reachability check.
-- The edge lands on a different immutable version in each case.
def fixture : Input := ⟨0,[.workspace "app" "1" "Cargo.toml",
  .external "lib" "1" "registry+index" "a",.external "lib" "2" "registry+index" "b"],
  [⟨"app","selected",0⟩],["app","selected"]⟩

theorem underdetermined :
    eligible fixture ["app","selected","other"] ["app"] = true ∧
    eligible fixture ["app","other","selected"] ["app"] = true ∧
    dependency (["app","selected","other"].zip fixture.packages) ⟨"app","selected",0⟩ ≠
    dependency (["app","other","selected"].zip fixture.packages) ⟨"app","selected",0⟩ := by
  decide

#print axioms git
#print axioms checksum
#print axioms shape
#print axioms exact
#print axioms edgeIdentity
#print axioms sameEdge
#print axioms underdetermined
end Wvn.LockBinding
