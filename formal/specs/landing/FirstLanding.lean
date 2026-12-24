import ApprovalAuthority
import PolicyConfiguration
/- PS-WIRE-POL-02 and PS-MUT-LAND-01. The first landing still has a base
   policy even though expected_tip and b_policy_digest are null. Evaluate
   the two policy premises separately from signature and Receipt validity.
   The roles argument comes from the authenticated pre-frame authority. -/
namespace Wvn.FirstLanding
open WireCbor (Data)
open SequenceWire (Digest)
open PolicyConfiguration (Config lookup branchChecks)
open EntryMerkle (Hash)

def permits (a b : Config) (roles : List Nat) :=
  PolicyConfiguration.exception a b || a.roles.any (fun n => decide (n ∈ roles))

theorem ownerRequired (ok : permits a b roles = true)
    (changed : PolicyConfiguration.exception a b = false) : ∃ n ∈ a.roles, n ∈ roles := by
  simpa [permits,changed,List.any_eq_true] using ok

theorem many (many : a.checks.length+1 < b.checks.length) :
    PolicyConfiguration.exception a b = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  have add := PolicyConfiguration.add (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp allowed).2).1 (by omega)
  omega

theorem firstOwner (base : a.roles = [0]) (manyChecks : a.checks.length+1 < b.checks.length) :
    permits a b roles = true ↔ 0 ∈ roles := by
  simp [permits,base,many manyChecks]

structure Direct where
  branch : String
  policy : Digest
  root : Digest
  sponsor : String

-- The selectors deliberately cover only a single direct, first landing.
-- The signer was verified by ApprovalAuthority against this revision.
def read (bs : ByteArray) : Option Direct := do
  let value ← RecordCbor.decode bs
  guard (LogSchemas.inspect value = some 17)
  let .array [.text repo,_,.array [_,.array [_,.text branch,.null,.null,policy,.array [item],
        _,_,_,_,.null,.null],_,_,_,_,_]] := value | none
  let .array [.text change,.array [.bytes vote,_,_],rev,.null,root,.null,_,_,.flag true] := item | none
  let a ← ApprovalAuthority.parse (← RecordCbor.decode vote)
  guard (a.repo = repo ∧ a.change = change ∧ a.base = none ∧
    Digest.read rev = some a.rev ∧ Digest.read root = some a.root)
  return ⟨branch,← Digest.read policy,a.root,a.sponsor⟩

def entry (h : Hash) (root : Digest) (raw : ByteArray) (name : String) : Option (Option Data) := do
  guard (MemberInput.identify h root.alg 1 raw = some root)
  let some (.array [_,_,_,.array rows]) := RecordCbor.decode raw | none
  return rows.findSome? fun row => match row with
    | .array [.text n,leaf] => if n = name then some leaf else none
    | _ => none

def compiled (h : Hash) (alg : Nat) (candidate : ByteArray) : Data → Bool
  | .array [.nat 0,.array [blob,storage,.flag false,.flag false,.nat bytes]] =>
    (Digest.read blob).any fun d =>
      decide (bytes = candidate.size ∧ bytes ≤ 262144 ∧ d.alg = alg ∧
        Digest.read storage = some d ∧ MemberInput.identify h alg 3 candidate = some d)
  | _ => false

theorem regular (ok : compiled h alg offered leaf = true) :
    ∃ b s n d, leaf = .array [.nat 0,.array [b,s,.flag false,.flag false,.nat n]] ∧
      n = offered.size ∧ offered.size ≤ 262144 ∧ Digest.read b = some d ∧
      Digest.read s = some d ∧ d.alg = alg ∧ h alg offered = some d.bytes := by
  unfold compiled at ok
  split at ok
  · simp only [Option.any_eq_true,decide_eq_true_eq] at ok
    obtain ⟨d,r,rfl,cap,a,t,i⟩ := ok
    exact ⟨_,_,_,d,rfl,rfl,cap,r,t,a,MemberInput.dataRaw i (.inl rfl)⟩
  · contradiction

def source (h : Hash) (root : Digest) (raw : ByteArray) (child : Option ByteArray)
    (candidate : ByteArray) : Option Bool := do
  match ← entry h root raw ".wvn", child with
  | none,none => return false
  | some (.array [.nat 2,.array [d,_,_]]),some bytes =>
    let dir ← Digest.read d
    guard (dir.alg = root.alg)
    match ← entry h dir bytes "policy.cbor" with
    | none =>
      guard ((← entry h dir bytes "policy.toml").isNone)
      return false
    | some leaf =>
      guard (compiled h root.alg candidate leaf)
      return true
  | some (.array [.nat k,_]),none =>
    guard (k ≠ 2)
    return false
  | _,_ => none

-- Digest equality is semantic. A changed source may compile to the
-- previous bytes, for instance after a comment-only change.
def edit (oldText newText oldPolicy newPolicy : Option Digest) :=
  decide ((newText.isSome → newPolicy.isSome) ∧
    ((oldText.isSome ∨ newText.isSome) → oldPolicy ≠ newPolicy → oldText ≠ newText))

theorem commentOnly (old new compiled : Digest) :
    edit (some old) (some new) (some compiled) (some compiled) = true := by simp [edit]

theorem deterministic (yes : edit a b x y = true) (text : a.isSome ∨ b.isSome) :
    x ≠ y → a ≠ b := (of_decide_eq_true yes).2 text

theorem bare (x y : Option Digest) : edit none none x y = true := by simp [edit]

theorem noTextOnly (t : Digest) : edit a (some t) x none = false := by simp [edit]

def branchTemplate : Data :=
  .array [.flag false,.flag false,.nat 8,.nat 4,.nat 0,.array [.nat 0,.nat 1,.nat 2],
    .flag false,.flag false,.array [],.array [],.array []]

def defaults (p : Config) (_branch : String) : Option Bool :=
  some (p.checks.isEmpty && RecordEquality.same 32 p.others
    (.array [.nat 1,.array [.nat 0],.nat 1,.array [],.array [],.map [],.map [],.array [],.array []]) &&
    RecordEquality.same 32 (.map p.branches) (.map [(.text "main",branchTemplate)]))

theorem fixedBootstrap (ok : defaults p branch = some true) :
    p.checks = [] ∧ p.branches = [(.text "main",branchTemplate)] ∧
    p.others = .array [.nat 1,.array [.nat 0],.nat 1,.array [],.array [],.map [],
      .map [],.array [],.array []] := by
  simp [defaults] at ok
  exact ⟨ok.1.1,Data.map.inj (RecordEquality.equal ok.2),RecordEquality.equal ok.1.2⟩

-- Only the exact BootstrapPolicy permits an implicit branch. The
-- check also applies to the policy at the origin of a new fork.
def resolved (c : Config) (branch : String) : Option Data :=
  match lookup c.branches branch with
  | some value => some value
  | none => if defaults c branch = some true then some branchTemplate else none

theorem configured (found : lookup c.branches branch = some value) :
    resolved c branch = some value := by simp [resolved,found]

theorem fallback (noneAt : lookup c.branches branch = none) :
    resolved c branch = some row ↔ defaults c branch = some true ∧ row = branchTemplate := by
  simp [resolved,noneAt,eq_comm]

theorem absent (noneAt : lookup c.branches branch = none) (real : defaults c branch ≠ some true) :
    resolved c branch = none := by simp [resolved,noneAt,real]

structure Result where
  hasSource : Bool
  defaultsOk : Bool
  exception : Bool
  approval : Bool

def assess (h : Hash) (raw tree : ByteArray) (child : Option ByteArray)
    (base candidate : ByteArray) (roles : List (String × Nat)) : Option Result := do
  let d ← read raw
  let present ← source h d.root tree child candidate
  guard (d.root.alg = d.policy.alg ∧ (present = false → candidate = base))
  guard (MemberInput.identify h d.policy.alg 13 candidate = some d.policy)
  let a ← PolicyConfiguration.read base
  let b ← PolicyConfiguration.read candidate
  guard ((← defaults a d.branch) ∧ PolicyConfiguration.linked a ∧ PolicyConfiguration.linked b)
  let valid ← defaults b d.branch
  let allowed := roles.filterMap fun (who,r) => if who = d.sponsor then some r else none
  return ⟨present,present || valid,PolicyConfiguration.exception a b,permits a b allowed⟩

theorem anchored (ok : assess h raw tree child base candidate roles = some result) :
    ∃ d, read raw = some d ∧ source h d.root tree child candidate = some result.hasSource ∧
      d.root.alg = d.policy.alg ∧ (result.hasSource = false → candidate = base) ∧
      MemberInput.identify h d.policy.alg 13 candidate = some d.policy := by
  simp only [assess,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨d,h,p,src,_,cfg,_,bound,_,_,_,_,_,_,_,_,_,_,out⟩ := ok
  cases Option.some.inj out
  refine ⟨d,h,src,?_,?_,by split at bound <;> first | assumption | contradiction⟩
  · split at cfg <;> first | exact And.left (by assumption) | contradiction
  · split at cfg <;> first | exact And.right (by assumption) | contradiction

#print axioms ownerRequired
#print axioms many
#print axioms firstOwner
#print axioms regular
#print axioms commentOnly
#print axioms deterministic
#print axioms bare
#print axioms noTextOnly
#print axioms fixedBootstrap
#print axioms configured
#print axioms fallback
#print axioms absent
#print axioms anchored

end Wvn.FirstLanding
