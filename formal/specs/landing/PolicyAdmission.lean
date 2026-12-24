import PolicyDocument
import SubmitJoin

/- PS-MUT-PUB-01. Only live admission invokes TOML syntax parsing.
   Both inputs to the comparison are opened in the very Repository
   catalog used for the PublishRevision. -/
namespace Wvn.PolicyAdmission
open EvidenceClosure (Reader opened)
open TreeSplice (Leaves)
open WireCbor (Data)
open SequenceWire (Digest)
open SignatureBinding (Verify)

abbrev Parse := ByteArray → Option Data

def compare (parse : Parse) (r : Reader) (alg : Nat) (after : Leaves)
    (source policy : Digest) : Option Unit := do
  let some leaf ← BonsaiCommit.find after "policy.toml" | none
  let text ← opened r source 3
  guard (FirstLanding.compiled r.hash alg text leaf)
  let doc ← parse text
  let compiled ← opened r policy 13
  guard (PolicyDocument.agrees r.hash (fun d => opened r d 11) compiled doc)

def validate (parse : Parse) (r : Reader) (alg : Nat) (after : Leaves) (p : Option Digest) :=
  (BonsaiCommit.ids after).any fun
    | (none,_) => true
    | (some src,some _) => p.any fun d => (compare parse r alg after src d).isSome
    | _ => false

def commit (parse : Parse) (r : Reader) (alg : Nat) (before after : Leaves) :
    Option (Option Digest) := do
  let p ← BonsaiCommit.policy r alg before after
  guard (validate parse r alg after p)
  return p

-- The original publication may have been a draft. Approval, Enqueue
-- and landing always check the selected live bytes again.
def exempt (tag origin status : Nat) :=
  decide (tag = 10 ∧ origin = 0 ∧ status = 0)

def useAt (parse : Parse) (r : Reader) (alg : Nat) (before after : Leaves)
    (tag origin status : Nat) : Option (Option Digest) := do
  guard (tag ∈ [10,12,16,17] ∧ origin ≤ 6 ∧ status ≤ 2)
  let d := exempt tag origin status
  let p ← BonsaiCommit.publication r alg before after d
  guard (d || validate parse r alg after p)
  return p

theorem fresh (ok : useAt parse r alg before after tag origin status = some p)
    (later : tag = 12 ∨ tag = 16 ∨ tag = 17) :
    validate parse r alg after p = true := by
  have h : exempt tag origin status = false := by simp [exempt]; omega
  simp [useAt,h,guard,Option.bind_eq_some_iff] at ok
  exact ok.2.2

theorem onlyDraft (ok : useAt parse r alg before after tag origin status = some p)
    (bad : validate parse r alg after p = false) :
    tag = 10 ∧ origin = 0 ∧ status = 0 := by
  simp [useAt,guard,Option.bind_eq_some_iff,bad,exempt] at ok
  exact ok.2.2

def issue (parse : Parse) (i : SubmitCatalog.Inputs) (c : SubmitJoin.Context)
    (v : Verify) (req entry : ByteArray) : Option (List DelegatedGrant.Grant) := do
  let e ← SubmitJoin.resolve i c req entry
  let s ← SubmitCatalog.slot entry
  guard (SubmitJoin.draft e.header.origin entry ||
    validate parse e.active s.roots.tree.alg e.after e.policy)
  SubmitJoin.issue i c v req entry

variable {v : Verify}

theorem published (ok : issue parse i c v req raw = some gs) :
    SubmitJoin.issue i c v req raw = some gs ∧
    ∃ e s, SubmitJoin.resolve i c req raw = some e ∧ SubmitCatalog.slot raw = some s ∧
      (SubmitJoin.draft e.header.origin raw = true ∨
        validate parse e.active s.roots.tree.alg e.after e.policy = true) := by
  simp [issue,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨e,found,s,read,test,yes⟩ := ok
  refine ⟨yes,e,s,found,read,?_⟩
  cases h : SubmitJoin.draft e.header.origin raw with
  | true => exact .inl rfl
  | false => exact .inr (test h)

theorem mandatory (ok : validate parse r alg after p = true)
    (file : BonsaiCommit.ids after = some (some src,d)) :
    ∃ index leaf text doc bs, p = some index ∧
      BonsaiCommit.find after "policy.toml" = some (some leaf) ∧ opened r src 3 = some text ∧
      FirstLanding.compiled r.hash alg text leaf = true ∧ parse text = some doc ∧
      opened r index 13 = some bs ∧ PolicyDocument.agrees r.hash (fun k => opened r k 11) bs doc = true := by
  cases d with
  | none => simp [validate,file] at ok
  | some d =>
    simp [validate,file,Option.any_eq_true,Option.isSome_iff_exists] at ok
    obtain ⟨index,h,_,good⟩ := ok
    simp [compare,guard,Option.bind_eq_some_iff] at good
    obtain ⟨_,slot,rest⟩ := good
    split at rest
    · simp [Option.bind_eq_some_iff] at rest
      obtain ⟨_,text,regular,_,source,_,auth,yes⟩ := rest
      exact ⟨_,_,_,_,_,h,slot,text,regular,source,auth,yes⟩
    · contradiction

theorem wire (ok : commit parse r alg before after = some (some p))
    (file : BonsaiCommit.ids after = some (some src,d)) :
    ∃ blob text doc compiled, d = some blob ∧ opened r src 3 = some text ∧
      parse text = some doc ∧ opened r blob 3 = some compiled ∧ opened r p 13 = some compiled ∧
      PolicyDocument.agrees r.hash (fun k => opened r k 11) compiled doc = true := by
  simp [commit,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨base,yes⟩ := ok
  obtain ⟨_,_,_,_,_,h,_,read,_,syntax',auth,match'⟩ := mandatory yes file
  obtain ⟨_,_,_,_,_,ids,_,raw,key,_⟩ := BonsaiCommit.indexed base
  rw [file] at ids
  cases h
  rw [key] at auth
  cases auth
  exact ⟨_,_,_,_,(Prod.mk.inj (Option.some.inj ids)).2,read,syntax',raw,key,match'⟩

#print axioms fresh
#print axioms onlyDraft
#print axioms published
#print axioms mandatory
#print axioms wire

end Wvn.PolicyAdmission
