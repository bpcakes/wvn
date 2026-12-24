import FirstLanding
import TreeSplice

/- PS-MUT-PUB-01 and PS-WIRE-POL-02. Resolve both reserved paths
   from the authenticated flattened Trees. The live TOML compiler is
   outside replay. Replay checks its output, its presence across edits,
   and byte equality of the two independently named policy members. -/
namespace Wvn.BonsaiCommit
open TreeSplice (Leaves)
open EvidenceClosure (Reader opened)
open WireCbor (Data)
open SequenceWire (Digest)
open MemberInput (message identify)

def path (name : String) := [".wvn",name]

-- The reserved path cannot itself be a directory. A non-directory
-- .wvn has no child at either path.
def find (xs : Leaves) (name : String) : Option (Option Data) := do
  let p := path name
  guard (!(xs.any fun z => p.isPrefixOf z.1 && decide (z.1 ≠ p)))
  return xs.lookup p

def blob : Option Data → Option (Option Digest)
  | none => some none
  | some (.array [.nat 0,.array [d,ref,.flag false,.flag false,.nat n]]) => do
    guard (n ≤ 262144 ∧ RecordEquality.same 32 d ref = true)
    return some (← Digest.read d)
  | _ => none

def ids (xs : Leaves) : Option (Option Digest × Option Digest) := do
  return (← blob (← find xs "policy.toml"),← blob (← find xs "policy.cbor"))

def check (r : Reader) (alg : Nat) (leaf : Data) (d : Digest) : Option Digest := do
  let bytes ← opened r d 3
  guard (FirstLanding.compiled r.hash alg bytes leaf)
  let index ← identify r.hash alg 13 bytes
  let raw ← opened r index 13
  guard (raw = bytes)
  let cfg ← PolicyConfiguration.read bytes
  guard (PolicyConfiguration.linked cfg)
  return index

theorem dual (ok : check r alg leaf d = some k) :
    ∃ bytes cfg, opened r d 3 = some bytes ∧ opened r k 13 = some bytes ∧
      FirstLanding.compiled r.hash alg bytes leaf = true ∧ k.alg = alg ∧
      r.hash alg (message "wvn-policy-v1" bytes) = some k.bytes ∧
      PolicyConfiguration.read bytes = some cfg ∧ PolicyConfiguration.linked cfg = true := by
  simp [check,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨bytes,read,valid,idx,tag,raw,hit,equal,cfg,parsed,linked,rfl⟩ := ok
  obtain ⟨same,_,msg,pre,actual⟩ := MemberInput.exactInput tag
  obtain ⟨rfl,_⟩ := MemberInput.standalone (domain := "wvn-policy-v1")
    (test := CompanionRecords.policy) (raw := bytes) pre
  exact ⟨bytes,cfg,read,equal ▸ hit,valid,same,actual,parsed,linked⟩

def policy (r : Reader) (alg : Nat) (before after : Leaves) : Option (Option Digest) := do
  let a ← ids before
  let b ← ids after
  guard (FirstLanding.edit a.1 b.1 a.2 b.2)
  match b.2 with
  | none => return none
  | some d =>
    let some leaf ← find after "policy.cbor" | none
    return some (← check r alg leaf d)

-- A Wip checkpoint can contain a draft source with no compiled file.
-- A compiled file already present still has to open in both roles.
def checkpoint (r : Reader) (alg : Nat) (after : Leaves) : Option (Option Digest) := do
  let (_,compiled) ← ids after
  match compiled with
  | none => return none
  | some d =>
    let some leaf ← find after "policy.cbor" | none
    return some (← check r alg leaf d)

def publication (r : Reader) (alg : Nat) (before after : Leaves) (draft : Bool) :=
  if draft then checkpoint r alg after else do
    let (src,prior) ← ids before
    -- A draft with no previously compiled source has no prior binding
    -- to preserve. Its successor must satisfy the strict source rule.
    policy r alg (if src.isSome && prior.isNone then [] else before) after

theorem deterministic (ok : policy r alg before after = some p)
    (old : ids before = some a) (fresh : ids after = some b)
    (source : a.1.isSome ∨ b.1.isSome) : a.2 ≠ b.2 → a.1 ≠ b.1 := by
  apply FirstLanding.deterministic _ source
  apply Classical.byContradiction
  intro absent
  simp [policy,guard,old,fresh,absent,Option.bind_eq_some_iff] at ok

theorem bootstrap (ok : policy r alg before after = some none) :
    ids after = some (none,none) := by
  simp [policy,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨a,b,_,c,d,fresh,test,res⟩ := ok
  cases d with
  | none =>
    have t := (of_decide_eq_true test).1
    cases c <;> simp_all
  | some _ =>
    simp [Option.bind_eq_some_iff] at res
    obtain ⟨z,_,test⟩ := res
    cases z <;> simp [Option.bind_eq_some_iff] at test

theorem draftOnly (ok : publication r alg before after draft = some none)
    (source : ids after = some (some text,none)) : draft = true := by
  cases draft with
  | true => rfl
  | false =>
    simp [publication,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,yes⟩ := ok
    have h := bootstrap yes
    simp [source] at h

theorem bytesAt (ok : policy r alg before after = some (some p)) :
    ∃ t d leaf, ids after = some (t,some d) ∧ find after "policy.cbor" = some (some leaf) ∧
      blob (some leaf) = some (some d) ∧ check r alg leaf d = some p := by
  simp [policy,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨a,b,_,c,d,fresh,_,res⟩ := ok
  cases d with
  | none => simp at res
  | some y =>
    simp [Option.bind_eq_some_iff] at res
    obtain ⟨z,hit,h⟩ := res
    cases z with
    | none => simp at h
    | some leaf =>
      simp [Option.bind_eq_some_iff] at h
      refine ⟨_,_,_,fresh,hit,?_,h⟩
      simp [ids,hit,Option.bind_eq_some_iff] at fresh
      obtain ⟨_,_,_,good⟩ := fresh
      exact good

theorem indexed (ok : policy r alg before after = some (some p)) :
    ∃ t d leaf bytes cfg,
      ids after = some (t,some d) ∧ find after "policy.cbor" = some (some leaf) ∧
      opened r d 3 = some bytes ∧ opened r p 13 = some bytes ∧
      bytes.size ≤ 262144 ∧ d.alg = alg ∧ r.hash alg bytes = some d.bytes ∧
      p.alg = alg ∧ r.hash alg (message "wvn-policy-v1" bytes) = some p.bytes ∧
      PolicyConfiguration.read bytes = some cfg ∧ PolicyConfiguration.linked cfg = true := by
  obtain ⟨t,d,leaf,afterId,found,file,valid⟩ := bytesAt ok
  obtain ⟨bs,cfg,read,idx,regular,a,b,parsed,linked⟩ := dual valid
  obtain ⟨_,_,_,x,rfl,_,bound,hit,_,ad,plain⟩ := FirstLanding.regular regular
  simp [blob,hit,guard,Option.bind_eq_some_iff] at file
  obtain ⟨_,rfl⟩ := file
  exact ⟨_,_,_,_,_,afterId,found,read,idx,bound,ad,plain,a,b,parsed,linked⟩

#print axioms draftOnly
#print axioms dual
#print axioms deterministic
#print axioms bootstrap
#print axioms bytesAt
#print axioms indexed

end Wvn.BonsaiCommit
