import DeliveryHistory
import ReviewGrant
/- Closed control prefix for the supplemental example. The signed
   CreateRepository request and SealBackup bytes are separate premises.
   For tags 2 and 5 this *tests* a particular body layout. Only tag 4
   currently has a complete connected enrollment example in the RFC. -/
namespace Wvn.ExampleControl
open WireCbor WireSettlement RootProjection

structure Row where
  time : Nat
  tag : Nat
  payload : Data

def singleton (wire : ByteArray) : Option Row := do
  let .array [_,.array [.nat 0,_],_,_,.nat 1,.nat t,.array [.array [.nat tag,payload]]]
    ← PrefixExample.narrow wire | none
  return ⟨t,tag,payload⟩

def lookup (s : State) (a : String) : Option ByteArray := do
  let r ← rootAt s (WireAtoms.name a)
  guard (global s r.id)
  return r.key

def signedFields (c : OperatorWire.Command) (h : ByteArray) : Option Data := do
  let .array fields := c.body | none
  return .array (fields ++ [.text c.sponsor,.text c.idem,.bytes h])

def step (d : PrefixExample.Digest) (verify : Verify) (s : State) (r : Row)
    (cmd : ByteArray) : Option State := do
  let (c,msg) ← OperatorWire.authenticate verify (lookup s) 1 r.time cmd
  let fields ← signedFields c (d msg)
  let want ← encodeAt 16 fields
  let got ← encodeAt 16 r.payload
  guard ((c.tag = 2 ∨ c.tag = 4 ∨ c.tag = 5) ∧ c.tag = r.tag ∧ want = got)
  action s r.tag r.payload

theorem command (ok : step d verify s r cmd = some t) :
    ∃ c msg fields raw, OperatorWire.authenticate verify (lookup s) 1 r.time cmd = some (c,msg) ∧
      c.tag = r.tag ∧ signedFields c (d msg) = some fields ∧
      encodeAt 16 fields = some raw ∧ encodeAt 16 r.payload = some raw ∧
      action s r.tag r.payload = some t := by
  simp [step,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨c,msg,request,_,body,_,expected,_,stored,⟨_,tag,rfl⟩,yes⟩ := ok
  exact ⟨_,_,_,_,request,tag,body,expected,stored,yes⟩

structure Cut where
  db : State
  repo : String
  signer : ByteArray
  runner : String
  platform : String
  tier : Nat
  enrolled : Nat
  last : Nat
  ceiling : Nat

def project (d : PrefixExample.Digest) (verify : Verify) (rows cmds : List ByteArray) : Option Cut := do
  guard (PrefixExample.check d none 0 none rows)
  let [g,c,b,e,p,r] ← rows.mapM singleton | none
  let [enroll,principal,role] := cmds | none
  guard (g.tag = 0 ∧ c.tag = 1 ∧ b.tag = 9 ∧ e.tag = 4 ∧ p.tag = 2 ∧ r.tag = 5 ∧
    g.time ≤ c.time ∧ c.time ≤ b.time ∧ b.time ≤ e.time ∧ e.time ≤ p.time ∧
    p.time ≤ r.time ∧ r.time ≤ g.time + 60000)
  let initial ← genesis g.payload
  let created ← action initial 1 c.payload
  let afterEnrollment ← step d verify created e enroll
  let afterRoot ← step d verify afterEnrollment p principal
  let complete ← step d verify afterRoot r role
  let .array [.bytes signer,.text runner,.text repo,.text platform,.nat tier,_,_,_,_,_] := e.payload | none
  return ⟨complete,repo,signer,runner,platform,tier,e.time,r.time,g.time+60000⟩

theorem authority (ok : project d verify rows cmds = some cut) :
    PrefixExample.Chain d none 0 none rows ∧
    ∃ s1 s2 s3 r1 r2 r3 a b c, cmds = [a,b,c] ∧
      step d verify s1 r1 a = some s2 ∧ step d verify s2 r2 b = some s3 ∧
      step d verify s3 r3 c = some cut.db ∧ r1.tag = 4 ∧ r2.tag = 2 ∧ r3.tag = 5 ∧
      r1.time = cut.enrolled ∧ r3.time = cut.last ∧ cut.last ≤ cut.ceiling := by
  simp [project,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨chain,_,_,more⟩ := ok
  refine ⟨PrefixExample.contiguous.mp chain,?_⟩
  split at more <;> try contradiction
  split at more <;> try contradiction
  rename_i a b c
  simp [Option.bind_eq_some_iff] at more
  obtain ⟨⟨_,_,_,x,y,z,_,_,_,_,_,lt⟩,_,_,_,_,_,first,_,second,_,last,shape⟩ := more
  split at shape <;> try contradiction
  cases Option.some.inj shape
  exact ⟨_,_,_,_,_,_,a,b,c,rfl,first,second,last,x,y,z,rfl,rfl,lt⟩

def assigned (c : Cut) (job : Origin) :=
  decide (job.repo = c.repo ∧ job.signer = c.signer ∧ job.runner = c.runner ∧ job.generation = 1)

def belongs (c : Cut) (x : ReceiptWire.Receipt) :=
  decide (x.repo = c.repo ∧ x.signer = c.signer ∧ x.platform = c.platform ∧
    x.assurance = c.tier ∧ c.enrolled ≤ x.started ∧ x.settled ≤ c.ceiling)

theorem matching (ok : belongs c x = true) :
    x.repo = c.repo ∧ x.signer = c.signer ∧ x.platform = c.platform ∧
    x.assurance = c.tier ∧ c.enrolled ≤ x.started ∧ x.settled ≤ c.ceiling :=
  of_decide_eq_true ok

#print axioms command
#print axioms authority
#print axioms matching
end Wvn.ExampleControl
