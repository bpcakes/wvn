import SignedRecords

/- PS-WIRE-LOG-06. Tag 19 has exactly two alternatives. The values in
   this file retain all fields, including actor identity and hash family.
   No lifetime or cross-Repository alias is erased by the projection. -/
namespace Wvn.SequenceWire
open WireCbor (Data)
open RecordCbor

structure Digest where
  alg : Nat
  bytes : ByteArray
  deriving DecidableEq

def Digest.wire (d : Digest) : Data := .array [.nat d.alg,.bytes d.bytes]

def Digest.read : Data → Option Digest
  | .array [.nat a,.bytes b] => some ⟨a,b⟩
  | _ => none

def optWire (f : α → Data) : Option α → Data
  | none => .null
  | some a => f a

def readDigest : Data → Option (Option Digest)
  | .null => some none
  | x => (Digest.read x).map some

def readString : Data → Option (Option String)
  | .null => some none
  | .text s => some (some s)
  | _ => none

-- A sequence or effect always has a client. Keep every signature byte
-- in the event so replay returns exactly the original committed request.
-- The two-field container also represents [sig_alg, signature_bytes].
abbrev Token := ByteArray × Digest

def emitToken (t : Token) : Data := .array [.bytes t.1,t.2.wire]
def readToken : Data → Option Token
  | .array [.bytes b,s] => do return (b,← Digest.read s)
  | _ => none

abbrev PathRules := List (Option String)
abbrev Opening := PathRules × PathRules

def emitPaths (ps : PathRules) : Data := .array (ps.map (optWire Data.text))
def emitOpening (o : Opening) : Data := .array [emitPaths o.1,emitPaths o.2]
def readOpening : Data → Option Opening
  | .array [.array xs,.array ys] => return (← xs.mapM readString,← ys.mapM readString)
  | _ => none

theorem readPaths (ps : PathRules) :
    (ps.map (optWire Data.text)).mapM readString = some ps := by
  induction ps with
  | nil => rfl
  | cons h t ih => cases h <;> simp [optWire,readString,List.mapM_cons,ih]

theorem readOpenings (xs : List Opening) :
    (xs.map emitOpening).mapM readOpening = some xs := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    simp only [List.map_cons,List.mapM_cons,emitOpening,emitPaths,readOpening,readPaths,ih]
    rfl

inductive Caller where
  | direct (signer sig : Digest)
  | delegated (chain : List Token) (rules : List Opening) (sig : Digest)
  deriving DecidableEq

def Caller.wire : Caller → Data
  | .direct k s => .array [.nat 0,.array [k.wire,s.wire]]
  | .delegated chain rules s =>
    .array [.nat 1,.array [.array (chain.map emitToken),.array (rules.map emitOpening),s.wire]]

def readCaller : Data → Option Caller
  | .array [.nat 0,.array [k,s]] => do return .direct (← Digest.read k) (← Digest.read s)
  | .array [.nat 1,.array [.array xs,.array ps,s]] =>
    return .delegated (← xs.mapM readToken) (← ps.mapM readOpening) (← Digest.read s)
  | _ => none

theorem readTokens (ts : List Token) : (ts.map emitToken).mapM readToken = some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [emitToken,readToken,List.mapM_cons,ih,Digest.wire,Digest.read]

theorem callerInverse (x : Caller) : readCaller x.wire = some x := by
  cases x with
  | direct _ _ => rfl
  | delegated ts ps s => simp only [Caller.wire,readCaller,readTokens,readOpenings,Digest.wire,Digest.read]; rfl

theorem noAutonomy : readCaller (.array [.nat 2,.array []]) = none := rfl

structure Request where
  repo : String
  actor : String
  idem : String
  hash : Digest
  sponsor : String
  auth : Caller
  deriving DecidableEq

structure Issue where
  req : Request
  name : String
  value : Nat
  deriving DecidableEq

structure Effect where
  req : Request
  scope : Option String
  domain : Nat
  key : String
  effect : Digest
  release : Option String
  external : Option Digest
  deriving DecidableEq

inductive Event where
  | issue (data : Issue)
  | record (data : Effect)
  deriving DecidableEq

def Request.valid (r : Request) : Bool :=
  segment (.text r.repo) && segment (.text r.actor) &&
  segment (.text r.sponsor) && SignedRecords.caller r.auth.wire &&
  (match r.auth with
  | .direct .. => decide (r.actor = r.sponsor)
  | .delegated .. => true) &&
  idempotency (.text r.idem) && digest r.hash.wire

def valid : Event → Bool
  | .issue x => x.req.valid && slash (.text x.name) && positive (.nat x.value)
  | .record x =>
    x.req.valid && optional segment (optWire Data.text x.scope) &&
    decide (x.domain ≤ 4) && slash (.text x.key) && digest x.effect.wire &&
    optional ulid (optWire Data.text x.release) && optional digest (optWire Digest.wire x.external)

def emit : Event → Data
  | .issue x =>
    .array [.text x.req.repo,.nat 19,.array [.nat 0,.array [
      .text x.name,.nat x.value,.text x.req.actor,.text x.req.sponsor,.text x.req.idem,x.req.hash.wire,x.req.auth.wire]]]
  | .record x =>
    .array [.text x.req.repo,.nat 19,.array [.nat 1,.array [
      .array [.text x.req.repo,optWire Data.text x.scope,.nat x.domain,.text x.key],
      x.effect.wire,optWire Data.text x.release,optWire Digest.wire x.external,
      .text x.req.actor,.text x.req.sponsor,.text x.req.idem,x.req.hash.wire,x.req.auth.wire]]]

def parse : Data → Option Event
  | .array [.text r,.nat 19,.array [.nat 0,.array [
      .text name,.nat value,.text actor,.text sponsor,.text key,req,auth]]] => do
    return .issue ⟨⟨r,actor,key,← Digest.read req,sponsor,← readCaller auth⟩,name,value⟩
  | .array [.text r,.nat 19,.array [.nat 1,.array [
      .array [.text rr,scope,.nat domain,.text name],effect,release,external,
      .text actor,.text sponsor,.text key,req,auth]]] => do
    guard (r = rr)
    return .record ⟨⟨r,actor,key,← Digest.read req,sponsor,← readCaller auth⟩,← readString scope,
      domain,name,← Digest.read effect,← readString release,← readDigest external⟩
  | _ => none

theorem readKey (d : Digest) : Digest.read d.wire = some d := rfl
theorem readMaybeKey (d : Option Digest) : readDigest (optWire Digest.wire d) = some d := by
  cases d <;> rfl
theorem readMaybeText (s : Option String) : readString (optWire Data.text s) = some s := by
  cases s <;> rfl

theorem leftInverse (x : Event) : parse (emit x) = some x := by
  cases x with
  | issue _ => simp [emit,parse,readKey,callerInverse]
  | record e => simp [emit,parse,guard,readKey,callerInverse,readMaybeText,readMaybeKey]

theorem injective (eq : emit a = emit b) : a = b := by
  exact Option.some.inj ((leftInverse a).symm.trans ((congrArg parse eq).trans (leftInverse b)))

-- Re-encode the typed value to rule out ignored fields in either variant.
def read (raw : ByteArray) : Option Event := do
  let d ← decode raw
  let x ← parse d
  guard (valid x)
  let encoded ← JournalCbor.encodeAt 32 (emit x)
  guard (encoded.data = raw.data)
  return x

theorem exactInput (ok : read raw = some x) :
    valid x = true ∧ JournalCbor.encodeAt 32 (emit x) = some raw ∧
    ∃ d, decode raw = some d ∧ parse d = some x := by
  simp only [read,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨d,hd,y,hy,_,hv,encoded,enc,_,same,out⟩ := ok
  have v : valid y = true := by split at hv <;> simp_all
  have z : encoded = raw := by apply ByteArray.ext; split at same <;> simp_all
  have e : y = x := Option.some.inj out
  subst y
  exact ⟨v,z ▸ enc,d,hd,hy⟩

theorem accepts (ok : decode raw = some (emit x)) (h : valid x = true) :
    read raw = some x := by
  simp [read,ok,leftInverse,guard,h,(canonical ok).1]

theorem uniqueBytes (p : read a = some x) (q : read b = some x) : a = b :=
  Option.some.inj ((exactInput p).2.1.symm.trans (exactInput q).2.1)

theorem issuedBounds (p : read raw = some (.issue x)) :
    1 ≤ x.value ∧ x.value < LogBounds.M := by
  have ok := (exactInput p).1
  simp only [valid,Bool.and_eq_true,positive,num,decide_eq_true_eq] at ok
  have pos := ok.2
  omega

theorem requestAlgorithm (h : valid x = true) :
    digest (match x with | .issue i => i.req.hash.wire | .record e => e.req.hash.wire) = true := by
  cases x <;> simp only [valid,Request.valid,Bool.and_eq_true] at h <;> grind

theorem alignedEffect (p : read raw = some (.record e)) :
    e.domain ≤ 4 ∧ digest e.effect.wire = true := by
  have h := (exactInput p).1
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.2,h.1.1.2⟩

#print axioms readPaths
#print axioms readOpenings
#print axioms readTokens
#print axioms callerInverse
#print axioms noAutonomy
#print axioms readKey
#print axioms readMaybeKey
#print axioms readMaybeText
#print axioms leftInverse
#print axioms injective
#print axioms exactInput
#print axioms accepts
#print axioms uniqueBytes
#print axioms issuedBounds
#print axioms requestAlgorithm
#print axioms alignedEffect

end Wvn.SequenceWire
