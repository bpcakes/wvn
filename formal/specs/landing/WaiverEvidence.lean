import PolicyConfiguration
import RootAction
import FilteredLanding
import FirstLanding
/- PS-WIRE-TOK-02 and PS-MUT-LAND-01. The resolver is supplied a
   prefix roster of active policy owners and keys, regardless of which
   owners voted. A live Human owner constrains every signer. Exceptions may cover
   local base and qualified Required consumer checks. A same-named
   candidate check or another consumer remains independently mandatory. -/
namespace Wvn.WaiverEvidence
open WireCbor (Data)
open SequenceWire (Digest)
open SignatureBinding (Verify)
open EntryMerkle (Hash evaluate)
open PolicyConfiguration (Config)

structure Owner where
  name : String
  human : Bool
  roles : List Nat
  keys : List (Digest × Data)

structure Cut where
  epoch : Nat
  now : Nat
  repo : String
  branch : String
  tip : Option Digest
  first : Digest
  last : Digest
  revision : Digest
  live : List Owner

def owner (cfg : Config) (o : Owner) := o.roles.any (fun i => decide (i ∈ cfg.roles))

def humanRequired (cfg : Config) (c : Cut) :=
  c.live.any fun o => o.human && owner cfg o

def payload (c : Cut) (ids targets reason : Data) :=
  Data.array [.text c.repo,.text c.branch,(c.tip.map Digest.wire).getD .null,c.first.wire,
    c.last.wire,c.revision.wire,ids,targets,reason]

def asSigner (c : Cut) (o : Owner) (k : Digest × Data) : RootAction.Signer :=
  ⟨o.name,0,k.1,k.2,true,false,[],[(c.repo,c.branch)]⟩

def authorizes (h : Hash) (v : Verify) (c : Cut) (expected : Data)
    (raw : ByteArray) (kid : Digest) (sig : Data) (o : Owner) :=
  o.keys.any fun pair =>
    (RootAction.inspect h v (asSigner c o pair) c.epoch c.now 17 raw kid sig).any fun cmd =>
      RecordEquality.same 32 expected cmd.fields

def voter (h : Hash) (v : Verify) (cfg : Config) (c : Cut) (expected : Data) :
    Data → Option Owner
  | .array [.bytes raw,key,sig] => do
    let kid ← Digest.read key
    c.live.find? fun o => owner cfg o && (!humanRequired cfg c || o.human) &&
      authorizes h v c expected raw kid sig o
  | _ => none

def bound (cfg : Config) (vs : List Owner) :=
  decide (cfg.quorum ≤ vs.length ∧ (vs.map Owner.name).Nodup)

def requiredFor (cfg : Config) (branch : String) : Option (List String) := do
  let .array [_,_,_,_,_,_,_,_,_,.array ids,_] ← FirstLanding.resolved cfg branch | none
  ids.mapM PolicyConfiguration.str

def required (cfg : Config) (c : Cut) := requiredFor cfg c.branch

def consumers (cfg : Config) : Option (List FilteredLanding.Rule) := do
  let .array [_,_,_,_,_,_,_,.array rows,_] := cfg.others | none
  rows.mapM FilteredLanding.rule

abbrev Qualified := FilteredLanding.Qualified

def usable (cfg dest : Config) (c : Cut) (ids : List String)
    (targets : List Qualified) : Bool :=
  (required cfg c).any fun base =>
  (consumers dest).any fun downstream =>
    decide (ids.Nodup ∧ targets.Nodup ∧ ids ⊆ base) &&
    targets.all fun t => downstream.any fun d =>
      d.required && decide (t.1 = d.target ∧ t.2 ∈ d.checks)

def inspect (h : Hash) (v : Verify) (cfg dest : Config) (c : Cut) (d : Data) : Option (List Owner) := do
  guard (LogSchemas.exceptions d)
  let .array [.array ids,.array targets,.array votes,msg] := d | none
  let base ← ids.mapM PolicyConfiguration.str
  let other ← targets.mapM FilteredLanding.qualified
  guard (usable cfg dest c base other)
  let expected := payload c (.array ids) (.array targets) msg
  let vs ← votes.mapM (voter h v cfg c expected)
  guard (bound cfg vs)
  return vs

def accepted (h : Hash) (v : Verify) (c : Cut) (first last raw : ByteArray) :=
  ((PolicyConfiguration.read first).any fun cfg =>
    (PolicyConfiguration.read last).any fun dest =>
    decide (evaluate h c.first.alg (MemberInput.message "wvn-policy-v1" first) = some c.first ∧
      evaluate h c.last.alg (MemberInput.message "wvn-policy-v1" last) = some c.last) &&
    (RecordCbor.decode raw).any fun data => (inspect h v cfg dest c data).isSome)

variable {h : Hash} {v : Verify}
theorem grant (ok : voter h v cfg c fields vote = some o) :
    o ∈ c.live ∧ owner cfg o = true ∧ (humanRequired cfg c = true → o.human = true) ∧
      ∃ raw key sig kid, vote = .array [.bytes raw,key,sig] ∧ Digest.read key = some kid ∧
        authorizes h v c fields raw kid sig o = true := by
  unfold voter at ok
  split at ok
  · simp [Option.bind_eq_some_iff] at ok
    obtain ⟨kid,read,hit⟩ := ok
    have auth := List.find?_some hit
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at auth
    exact ⟨List.mem_of_find?_eq_some hit,auth.1.1,by grind,_,_,_,_,rfl,read,auth.2⟩
  · contradiction

theorem signed (ok : authorizes h v c expected bs kid sig o = true) :
    ∃ pair ∈ o.keys, ∃ cmd, RootAction.inspect h v (asSigner c o pair)
      c.epoch c.now 17 bs kid sig = some cmd ∧ cmd.fields = expected ∧
      cmd.sponsor = o.name ∧ cmd.start ≤ c.now ∧ c.now < cmd.expiry := by
  simp only [authorizes,List.any_eq_true,Option.any_eq_true] at ok
  obtain ⟨pair,m,cmd,hit,agree⟩ := ok
  obtain ⟨_,_,_,_,_,name,start,finish,_⟩ := RootAction.qualified hit
  exact ⟨pair,m,cmd,hit,(RecordEquality.equal agree).symm,name,start,finish⟩

theorem duties (ok : usable cfg dest c ids others = true) (m : k ∈ ids) :
    ∃ base, required cfg c = some base ∧ k ∈ base := by
  simp only [usable,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨base,hit,_,_,⟨_,_,sub⟩,_⟩ := ok
  exact ⟨base,hit,sub m⟩

theorem qualified (ok : usable cfg dest c ids others = true) (m : (b,k) ∈ others) :
    ∃ ds, consumers dest = some ds ∧
      ∃ d ∈ ds, d.required = true ∧ b = d.target ∧ k ∈ d.checks := by
  simp only [usable,Option.any_eq_true,Bool.and_eq_true,List.all_eq_true,
    List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,_,ds,read,_,all⟩ := ok
  exact ⟨ds,read,all _ m⟩

theorem advisoryOnly (ok : usable cfg dest c ids others = true)
    (dst : consumers dest = some ds)
    (advisory : ∀ rule ∈ ds, b = rule.target → k ∈ rule.checks → rule.required = false) :
    (b,k) ∉ others := by
  intro hit
  obtain ⟨rules,h,d,m,yes,same,member⟩ := qualified ok hit
  rw [dst] at h
  cases h
  exact absurd (advisory d m same member) (by simp [yes])

theorem scope (ok : inspect h v cfg dest c
    (.array [.array ids,.array targets,.array votes,msg]) = some vs) :
    ∃ base others, ids.mapM PolicyConfiguration.str = some base ∧
      targets.mapM FilteredLanding.qualified = some others ∧
      usable cfg dest c base others = true ∧
      votes.mapM (voter h v cfg c (payload c (.array ids) (.array targets) msg)) = some vs := by
  simp [inspect,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,base,atBase,other,atOther,approved,verified,_⟩ := ok
  exact ⟨base,other,atBase,atOther,approved,verified⟩

theorem distinct (ok : bound cfg vs = true) :
    cfg.quorum ≤ vs.length ∧ (vs.map Owner.name).Nodup := of_decide_eq_true ok

theorem quorum (ok : inspect h v cfg dest c data = some vs) :
    bound cfg vs = true ∧ ∀ o ∈ vs,
      o ∈ c.live ∧ owner cfg o = true ∧ (humanRequired cfg c = true → o.human = true) := by
  simp [inspect,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,body⟩ := ok
  split at body
  · simp [Option.bind_eq_some_iff] at body
    obtain ⟨_,_,_,_,_,rows,yes⟩ := body
    refine ⟨yes,?_⟩
    intro o m
    obtain ⟨_,_,hit⟩ := EvidenceClosure.allOutputs rows m
    obtain ⟨live,owns,req,_⟩ := grant hit
    exact ⟨live,owns,req⟩
  · contradiction

#print axioms grant
#print axioms signed
#print axioms duties
#print axioms qualified
#print axioms scope
#print axioms advisoryOnly
#print axioms distinct
#print axioms quorum

end Wvn.WaiverEvidence
