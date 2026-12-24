import TokenWire
import RevisionWire
/- sharded WIRE-READ-01 and sharded MUT-READ-01. Verify the exact canonical
   payload at redemption. Read scope, publication, lookup and issuer
   checks are inputs taken at the same instant, including on renewal. -/
namespace Wvn.ReadWire
open WireCbor WireFields

structure Ticket where
  token : ByteArray
  issuer : ByteArray
  repo : String
  root : ByteArray
  path : String
  blob : ByteArray
  expires : Nat
  deriving DecidableEq

def Ticket.wire (t : Ticket) : Data := .array [.nat 1,.bytes t.token,.bytes t.issuer,.text t.repo,
  .bytes t.root,.text t.path,.bytes t.blob,.nat t.expires]

def fields : Data → Option Ticket
  | .array [.nat 1,.bytes t,.bytes i,.text r,.bytes h,.text p,.bytes b,.nat e] =>
    some ⟨t,i,r,h,p,b,e⟩
  | _ => none

def Ticket.valid (t : Ticket) :=
  decide (t.token.size = 16 ∧ t.issuer.size = 32 ∧ t.root.size = 32 ∧ t.blob.size = 32) &&
  identifier true t.repo && (RepoPath.normalized t.path.toUTF8).isSome && bounded t.expires

def body (raw : ByteArray) : Option Ticket := do
  guard (1 ≤ raw.size ∧ raw.size ≤ 8192)
  let t ← fields (← ProtocolCbor.read raw)
  guard (t.valid = true)
  return t

def signed (wire : ByteArray) : Option (Ticket × ByteArray × ByteArray) := do
  let .array [.bytes raw,.bytes sig] ← ProtocolCbor.read wire | none
  guard (sig.size = 64)
  return (← body raw,raw,sig)

theorem roundtrip (t : Ticket) : fields t.wire = some t := rfl

theorem inverse (ok : fields x = some t) : t.wire = x := by
  fun_cases fields x <;> simp_all [fields] <;> subst t <;> rfl

theorem decoded : body raw = some t ↔ (1 ≤ raw.size ∧ raw.size ≤ 8192) ∧
    ProtocolCbor.Canonical raw t.wire ∧ t.valid = true := by
  constructor
  · intro h
    simp [body,guard,Option.bind_eq_some_iff] at h
    obtain ⟨sz,v,r,f,y⟩ := h
    exact ⟨sz,by rw [inverse f]; exact ProtocolCbor.exact.mp r,y⟩
  · rintro ⟨h,c,v⟩
    simp [body,h,ProtocolCbor.exact.mpr c,roundtrip,v,guard]

theorem envelope : signed wire = some (t,raw,sig) ↔
    ProtocolCbor.read wire = some (.array [.bytes raw,.bytes sig]) ∧
      sig.size = 64 ∧ body raw = some t := by
  constructor
  · intro h
    simp [signed,Option.bind_eq_some_iff] at h
    obtain ⟨obj,read,valid⟩ := h
    split at valid
    · simp [guard,Option.bind_eq_some_iff] at valid
      obtain ⟨size,x,ok,rfl,rfl,rfl⟩ := valid
      exact ⟨read,size,ok⟩
    · contradiction
  · rintro ⟨h,size,ok⟩
    simp [signed,h,size,ok,guard]

structure Use where
  token : ByteArray
  expires : Nat
  repo : String
  root : ByteArray
  path : String
  blob : ByteArray
  now : Nat
  published : Bool
  readable : Bool
  found : Option ByteArray

def matchesUse (u : Use) (t : Ticket) :=
  decide (u.token = t.token ∧ u.repo = t.repo ∧ u.root = t.root ∧ u.path = t.path ∧
    u.blob = t.blob ∧ u.now < min u.expires t.expires ∧ u.published = true ∧
    u.readable = true ∧ u.found = some t.blob)

def allow (verify : TokenWire.Verify) (issuer : ByteArray → Bool) (u : Use) (wire : ByteArray) :=
  (signed wire).any fun (t,raw,sig) =>
    verify t.issuer (preimage .blobTicket raw) sig && issuer t.issuer && matchesUse u t

theorem necessary (h : allow verify issuer u wire = true) :
    ∃ t raw sig, signed wire = some (t,raw,sig) ∧ ProtocolCbor.Canonical raw t.wire ∧
      t.valid = true ∧ verify t.issuer (preimage .blobTicket raw) sig = true ∧
      issuer t.issuer = true ∧ u.token = t.token ∧ u.repo = t.repo ∧ u.root = t.root ∧
      u.path = t.path ∧ u.blob = t.blob ∧ u.now < u.expires ∧ u.now < t.expires ∧
      u.published = true ∧ u.readable = true ∧ u.found = some t.blob := by
  unfold allow at h
  cases eq : signed wire with
  | none => simp [eq] at h
  | some triple =>
    obtain ⟨t,raw,sig⟩ := triple
    obtain ⟨_,canon,valid⟩ := decoded.mp (envelope.mp eq).2.2
    exact ⟨t,raw,sig,rfl,canon,valid,by simpa [eq,matchesUse,Nat.lt_min,and_assoc] using h⟩

theorem livePath {u : Use} (denied : u.readable = false ∨ u.published = false ∨ u.found = none) :
    allow verify issuer u wire = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨t,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pub,read,f⟩ := necessary ok
  simp [read,pub,f] at denied

theorem strictExpiry {u : Use} (late : u.expires ≤ u.now) :
    allow verify issuer u wire = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,live,_⟩ := necessary ok
  exact Nat.not_lt_of_ge late live

def redeem (verify : TokenWire.Verify) (s : TokenWire.Live) (u : Use)
    (caller wire : ByteArray) : Bool :=
  (TokenWire.accept verify s u.now caller).any fun c =>
    decide (c.repo = u.repo ∧ c.token = u.token ∧ c.expires = u.expires) &&
    TokenWire.grantsVerb c.verbs .read && allow verify s.issuer u wire

theorem liveToken (ok : redeem verify s u caller wire = true) :
    ∃ c, TokenWire.accept verify s u.now caller = some c ∧ s.active u.token = true ∧
      c.repo = u.repo ∧ c.token = u.token ∧ c.expires = u.expires ∧
      TokenWire.grantsVerb c.verbs .read = true ∧ allow verify s.issuer u wire = true := by
  unfold redeem at ok
  cases eq : TokenWire.accept verify s u.now caller with
  | none => simp [eq] at ok
  | some c =>
    simp [eq] at ok
    obtain ⟨⟨⟨r,t,e⟩,v⟩,a⟩ := ok
    exact ⟨c,rfl,t ▸ (TokenWire.grants eq).2.2.2.2.1,r,t,e,v,a⟩

#print axioms roundtrip
#print axioms inverse
#print axioms decoded
#print axioms envelope
#print axioms necessary
#print axioms livePath
#print axioms strictExpiry
#print axioms liveToken
end Wvn.ReadWire
