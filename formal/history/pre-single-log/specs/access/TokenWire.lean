import WireFields
import Capabilities
import RepoPath
/- sharded WIRE-TOK-01. The four path lists are checked individually.
   Their interpretation as effective command rights is a separate premise. -/
namespace Wvn.TokenWire
open WireCbor WireFields Capabilities

def principal : Nat → Option PrincipalKind
  | 0 => some .Human
  | 1 => some .Fleet
  | _ => none

def runtime : Data → Option (Option Agent)
  | .null => some none
  | .text "codex" => some (some .codex)
  | .text "claude" => some (some .claude)
  | .text "agy" => some (some .agy)
  | _ => none

-- None is the sole root rule [null]. An empty array grants no paths.
-- The inner representation therefore never conflates "" with null.
abbrev Rules := Option (List ByteArray)

def rules : Data → Option Rules
  | .array [.null] => some none
  | x => (strings x).map some

theorem nullOnly : rules d = some none ↔ d = .array [.null] := by
  fun_cases rules d
  · exact iff_of_true rfl rfl
  · simp_all

theorem rootSamples : rules (.array []) = some (some []) ∧
    rules (.array [.null,.text "p"]) = none ∧ rules (.array [.null,.null]) = none := by
  decide

structure Claims where
  token : ByteArray
  issuer : ByteArray
  actor : String
  kind : PrincipalKind
  sponsor : String
  agent : Option Agent
  thread : String
  repo : String
  verbs : Nat
  readAllow : Rules
  readDeny : Rules
  writeAllow : Rules
  writeDeny : Rules
  environments : List ByteArray
  tier : Nat
  issued : Nat
  expires : Nat

def fields : Data → Option Claims
  | .array [.nat 1,.bytes t,.bytes i,.text a,.nat k,.text s,r,.text h,.text repo,.nat v,
            ra,rd,wa,wd,env,.nat tier,.nat start,.nat stop] => do
    guard (sorted 64 segmentId env = true)
    return ⟨t,i,a,← principal k,s,← runtime r,h,repo,v,← rules ra,← rules rd,
      ← rules wa,← rules wd,← strings env,tier,start,stop⟩
  | _ => none

def pathSet (xs : List ByteArray) :=
  decide (xs.length ≤ 256) && xs.all (fun b => decide (1 ≤ b.size ∧ b.size ≤ 4096)) &&
    RepoPath.check xs

def Claims.full (c : Claims) := decide (c.readAllow = none ∧ c.readDeny = some [])

theorem fullExactly {c : Claims} :
    c.full = true ↔ c.readAllow = none ∧ c.readDeny = some [] := by simp [Claims.full]

def Claims.lists (c : Claims) := [c.readAllow,c.readDeny,c.writeAllow,c.writeDeny]

def Claims.valid (c : Claims) :=
  decide (c.token.size = 16 ∧ c.issuer.size = 32 ∧ c.verbs < 2^12 ∧ c.tier ≤ 2) &&
  identifier true c.actor && identifier true c.sponsor && identifier true c.thread &&
  identifier true c.repo && c.lists.all (fun ps => ps.all pathSet) &&
  decide ((c.agent = none ↔ c.kind = .Human ∧ c.actor = c.sponsor) ∧
          c.issued < c.expires ∧ c.expires < JournalFrame.maxSQL)

inductive Command where
  | read | submit | reconcile | approve | queueManage | land | revert | taskMutate
  | claimForce | seqAndLease | releaseBuild | deployMutate | breakGlass
  deriving DecidableEq

def verb : Command → Option Nat
  | .read => some 0
  | .submit => some 1
  | .reconcile => some 2
  | .approve => some 3
  | .queueManage => some 4
  | .land => some 5
  | .revert => some 6
  | .taskMutate => some 7
  | .claimForce => some 8
  | .seqAndLease => some 9
  | .releaseBuild => some 10
  | .deployMutate => some 11
  | .breakGlass => none

def grantsVerb (mask : Nat) (command : Command) :=
  decide (mask < 2^12) && (verb command).any (mask.testBit ·)

theorem noBreakGlass : grantsVerb mask .breakGlass = false := by simp [grantsVerb,verb]

theorem lowBits (ok : grantsVerb mask cmd = true) :
    mask < 2^12 ∧ ∃ i, verb cmd = some i ∧ i < 12 ∧ mask.testBit i = true := by
  cases cmd <;> simp [grantsVerb,verb] at ok ⊢ <;> exact ok

theorem reserved (big : 4096 ≤ mask) : grantsVerb mask cmd = false := by
  simp [grantsVerb,show ¬mask < 4096 by omega]

def body (raw : ByteArray) : Option Claims := do
  guard (1 ≤ raw.size ∧ raw.size ≤ 16384)
  let c ← fields (← ProtocolCbor.read raw)
  guard (c.valid = true)
  return c

def decodeToken (raw : ByteArray) : Option (Claims × ByteArray × ByteArray) := do
  let .array [.bytes claims,.bytes sig] ← ProtocolCbor.read raw | none
  guard (sig.size = 64)
  return (← body claims,claims,sig)

theorem content (h : body raw = some c) :
    (1 ≤ raw.size ∧ raw.size ≤ 16384) ∧
    ∃ d, ProtocolCbor.Canonical raw d ∧ fields d = some c ∧ c.valid = true := by
  simpa [body,guard,Option.bind_eq_some_iff,ProtocolCbor.exact,and_assoc] using h

theorem maskBound (ok : body raw = some c) : c.verbs < 4096 := by
  have v := (content ok).2.choose_spec.2.2
  simp only [Claims.valid,Bool.and_eq_true,decide_eq_true_eq] at v
  exact v.1.1.1.1.1.1.2.2.1

theorem decoded (h : decodeToken raw = some (c,bytes,sig)) :
    ProtocolCbor.Canonical raw (.array [.bytes bytes,.bytes sig]) ∧
    sig.size = 64 ∧ body bytes = some c := by
  simp [decodeToken,Option.bind_eq_some_iff] at h
  obtain ⟨obj,read,valid⟩ := h
  split at valid
  · simp [guard,Option.bind_eq_some_iff] at valid
    obtain ⟨size,x,ok,rfl,rfl,rfl⟩ := valid
    exact ⟨ProtocolCbor.exact.mp read,size,ok⟩
  · contradiction

theorem direct {c : Claims} (ok : c.valid = true) :
    (c.agent = none ↔ c.kind = .Human ∧ c.actor = c.sponsor) ∧
      c.issued < c.expires ∧ c.expires < JournalFrame.maxSQL := by
  simp only [Claims.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.2

theorem lists {c : Claims} (ok : c.valid = true) (member : some xs ∈ c.lists) :
    xs.length ≤ 256 ∧ (∀ b ∈ xs, 1 ≤ b.size ∧ b.size ≤ 4096) ∧
    xs.Pairwise (fun a b => a.toList < b.toList) ∧
    ∃ ps, xs.mapM RepoPath.normalized = some ps ∧ RepoPath.safeSet ps := by
  simp only [Claims.valid,Bool.and_eq_true] at ok
  have good := List.all_eq_true.mp ok.1.2 xs member
  simpa [pathSet,RepoPath.checkExact,and_assoc] using good

-- A live control projection is an input. In particular signature validity
-- alone cannot supply an actor-to-root association or an issuer enrollment.
structure Live where
  ids : String → Nat
  registry : Registry
  sponsored : String → String → Bool
  issuer : ByteArray → Bool
  active : ByteArray → Bool

def provenance (s : Live) (c : Claims) (lead : Nat) (model task : Option Nat) : Provenance :=
  ⟨s.ids c.actor,s.ids c.sponsor,c.agent,model,s.ids c.thread,lead,task⟩

abbrev Verify := ByteArray → ByteArray → ByteArray → Bool

def accept (verify : Verify) (s : Live) (now : Nat) (raw : ByteArray) : Option Claims := do
  let (c,b,sig) ← decodeToken raw
  guard (verify c.issuer (preimage .capability b) sig = true ∧ s.issuer c.issuer = true ∧
    s.registry (s.ids c.sponsor) = some c.kind ∧ s.sponsored c.actor c.sponsor = true ∧
    s.active c.token = true ∧ c.issued ≤ now ∧ now < c.expires)
  return c

theorem grants (ok : accept verify s now raw = some c) :
    (∃ b sig, decodeToken raw = some (c,b,sig) ∧
      verify c.issuer (preimage .capability b) sig = true) ∧ s.issuer c.issuer = true ∧
    s.registry (s.ids c.sponsor) = some c.kind ∧ s.sponsored c.actor c.sponsor = true ∧
    s.active c.token = true ∧ c.issued ≤ now ∧ now < c.expires := by
  simp [accept,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨x,b,sig,h,⟨signed,live⟩,rfl⟩ := ok
  exact ⟨⟨b,sig,h,signed⟩,live⟩

theorem attributed (ok : accept verify s now raw = some c) :
    Attributed s.registry (provenance s c lead model task) := by
  have h := grants ok
  obtain ⟨b,sig,read,_⟩ := h.1
  have valid := (content (decoded read).2.2).2.choose_spec.2.2
  refine ⟨c.kind,h.2.2.1,?_⟩
  intro cli
  obtain ⟨kind,equal⟩ := (direct valid).1.mp cli
  exact ⟨kind,congrArg s.ids equal⟩

theorem revoked {s : Live} {c : Claims} (denied : s.registry (s.ids c.sponsor) = none) :
    accept verify s now raw ≠ some c := by
  intro ok
  have := (grants ok).2.2.1
  rw [denied] at this
  contradiction

#print axioms nullOnly
#print axioms rootSamples
#print axioms fullExactly
#print axioms noBreakGlass
#print axioms lowBits
#print axioms reserved
#print axioms content
#print axioms maskBound
#print axioms decoded
#print axioms direct
#print axioms lists
#print axioms grants
#print axioms attributed
#print axioms revoked
end Wvn.TokenWire
