import OperatorWire
import Sponsor
/- sharded WIRE-TOK-02 and sharded MUT-POL-02. Check an actual list of signed
   commands at one decision time. The owner role set is taken from the
   base policy. The candidate must supply every required Check separately. -/
namespace Wvn.OwnerVotes
open WireCbor WireAtoms Capabilities

structure Root where
  sponsor : String
  kind : PrincipalKind
  live : Bool
  roles : List Nat
  key : ByteArray

structure Cut where
  roots : List Root
  roles : List Nat
  threshold : Nat
  generation : Nat
  now : Nat
  expected : ByteArray

def root : Data → Option Root
  | .array [.text s,.nat k,.flag active,.array es,.bytes key] => do
    guard (WireFields.identifier true s = true ∧ key.size = 32)
    let roles ← es.mapM fun v => do
      let .nat n := v | none
      guard (n ≤ 5)
      return n
    return ⟨s,← TokenWire.principal k,active,roles,key⟩
  | _ => none

def parse : Data → Option Cut
  | .array [.array xs,.array rs,.nat q,.nat g,.nat n,.bytes expected] => do
    let ids ← xs.mapM root
    let roles ← rs.mapM fun v => do
      let .nat role := v | none
      guard (role ≤ 5)
      return role
    let body ← ProtocolCbor.read expected
    guard ((ids.map Root.sponsor).Nodup ∧ (ids.map Root.key).Nodup ∧
      0 < roles.length ∧ roles.length ≤ 6 ∧ roles.Nodup ∧
      0 < q ∧ q ≤ 64 ∧ WireFields.positive g = true ∧ n < JournalFrame.maxSQL ∧
      OperatorWire.waiver body = true)
    return ⟨ids,roles,q,g,n,expected⟩
  | _ => none

def lookup (s : Cut) (a : Nat) :=
  s.roots.find? (fun r => decide (name r.sponsor = a) && r.live)

def registry (s : Cut) : Registry := fun a => (lookup s a).map Root.kind

def key (s : Cut) (a : String) := (lookup s (name a)).map Root.key

def owners (s : Cut) :=
  (s.roots.filter fun r => r.live && r.roles.any (fun n => decide (n ∈ s.roles))).map
    (fun r => name r.sponsor)

abbrev Input := ByteArray × WireSettlement.Verify

def vote (s : Cut) (i : Input) : Option Nat := do
  let (c,_) ← OperatorWire.authenticate i.2 (key s) s.generation s.now i.1
  let bytes ← encodeAt 16 c.body
  guard (c.tag = 20 ∧ bytes = s.expected)
  return name c.sponsor

def attested (s : Cut) (votes : List Input) (a : Nat) :=
  ∃ i ∈ votes, vote s i = some a

theorem signed (ok : vote s i = some a) :
    ∃ c msg, OperatorWire.authenticate i.2 (key s) s.generation s.now i.1 = some (c,msg) ∧
      c.tag = 20 ∧ encodeAt 16 c.body = some s.expected ∧ a = name c.sponsor ∧
      c.generation = s.generation ∧ c.issued ≤ s.now ∧ s.now < c.expires := by
  simp [vote,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨c,⟨msg,auth⟩,bs,enc,⟨t,rfl⟩,rfl⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,g,start,stop,_⟩ := OperatorWire.binding auth
  exact ⟨c,msg,auth,t,enc,rfl,g,start,stop⟩

def human (s : Cut) (xs : List Nat) := xs.any (fun a => decide (registry s a = some .Human))

def qualifies (s : Cut) (voters : List Nat) :=
  decide (0 < s.threshold ∧ s.threshold ≤ voters.length ∧ voters.length ≤ 64 ∧ voters.Nodup ∧
    ∀ a ∈ voters, a ∈ owners s ∧ registry s a ≠ none) &&
  (!human s (owners s) || human s voters)

def validate (s : Cut) (votes : List Input) : Option (List Nat) := do
  let voters ← votes.mapM (vote s)
  guard (qualifies s voters)
  return voters

theorem recorded (ok : votes.mapM (vote s) = some voters) (hit : a ∈ voters) :
    attested s votes a := by
  induction votes generalizing voters with
  | nil => cases Option.some.inj ok; contradiction
  | cons i votes ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨n,h,xs,rest,rfl⟩ := ok
    rcases List.mem_cons.mp hit with rfl | mem
    · exact ⟨i,.head _,h⟩
    · obtain ⟨j,m,c⟩ := ih rest mem
      exact ⟨j,.tail _ m,c⟩

theorem quorum (ok : validate s votes = some voters) :
    Sponsor.PolicyQuorum (registry s) (owners s) s.threshold (attested s votes) voters := by
  simp [validate,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨all,eligible⟩ := ok
  simp only [qualifies,Bool.and_eq_true,decide_eq_true_eq] at eligible
  obtain ⟨⟨pos,size,_,unique,h⟩,anyHuman⟩ := eligible
  refine ⟨⟨pos,size,unique,fun a e => ⟨(h a e).1,(h a e).2,recorded all e⟩⟩,?_⟩
  intro live
  have yes : human s (owners s) = true := by simpa [human] using live
  rw [yes] at anyHuman
  simpa [human] using anyHuman

theorem rechecked (ok : validate s votes = some voters) (hit : a ∈ voters) :
    ∃ i ∈ votes, ∃ c msg,
      OperatorWire.authenticate i.2 (key s) s.generation s.now i.1 = some (c,msg) ∧
      c.tag = 20 ∧ encodeAt 16 c.body = some s.expected ∧ a = name c.sponsor ∧
      c.generation = s.generation ∧ c.issued ≤ s.now ∧ s.now < c.expires := by
  obtain ⟨i,e,h⟩ := ((quorum ok).eligible a hit).2.2
  exact ⟨i,e,signed h⟩

#print axioms signed
#print axioms recorded
#print axioms quorum
#print axioms rechecked
end Wvn.OwnerVotes
