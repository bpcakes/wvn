import WorkerWindow
import TokenWire
import ProjectionLimits
/- sharded MUT-LAND-01/02. Persist the exact authenticated claims in L1.
   The owner can recheck mutable authority from those bytes alone under
   the L1 authentication proof. Forgetting the grant association is a
   negative control. A restart cannot acquire a retry owner. -/
namespace Wvn.GrantBinding
open Window WorkerWindow TokenWire

theorem recheck {c : Claims} (was : accept verify s now raw = some c) (later : now ≤ thenMs) :
    accept verify s thenMs raw = some c ↔ thenMs < c.expires := by
  obtain ⟨⟨b,sig,decode,signed⟩,issuer,root,actor,active,issued,_⟩ := grants was
  simp [accept,decode,signed,issuer,root,actor,active,Nat.le_trans issued later,guard,Option.bind_eq_some_iff]

theorem freshView {c : Claims} (was : accept verify s now raw = some c) (later : now ≤ thenMs)
    (changed : accept verify next thenMs raw = some c) :
    thenMs < c.expires ∧ next.active c.token = true ∧ next.issuer c.issuer = true ∧
    next.registry (next.ids c.sponsor) = some c.kind ∧ next.sponsored c.actor c.sponsor = true ∧
    accept verify s thenMs raw = some c := by
  obtain ⟨_,issuer,root,actor,active,_,live⟩ := grants changed
  exact ⟨live,active,issuer,root,actor,(recheck was later).mpr live⟩

theorem grantOnly {w : Request} (ok : Admitted s v w) (valid : w.context.now < expMs) :
    Admitted s v {w with grantExpiry := expMs} := by
  exact ⟨ok.current,ok.native,ok.authority,ok.exclusive,ok.generation,ok.owned,ok.prefixLen,
    ok.clock,ok.nonempty,ok.bounded,ok.distinctBase,ok.unique,ok.exactChain,ok.stack,fun c h => by
      have a := ok.each c h
      exact ⟨a.repo,a.trees,a.tip,a.sole,a.history,a.attestation,a.clean,a.irreversible,a.review,
        a.path,a.signed,a.independent,a.solo,a.policy⟩,
    ok.both,ok.roles,ok.taint,ok.parity,ok.consumers,valid,ok.writable,ok.deadline,ok.owners,
    ok.baseChecks,ok.tipChecks,ok.introduced⟩

noncomputable def request (time n expiresAt : Nat) :=
  {atTime time n with grantExpiry := expiresAt}

theorem indistinguishable :
    Admitted start (image 0) (request 99 0 100) ∧
    Admitted start (image 0) (request 99 0 101) ∧
    ReservationSweep.reserve (request 99 0 100) = ReservationSweep.reserve (request 99 0 101) ∧
    ¬Admitted afterIssue (image 1) (request 100 1 100) ∧
    Admitted afterIssue (image 1) (request 100 1 101) :=
  ⟨grantOnly l1 (by change 99 < 100; decide),l1,rfl,retryExpired (Nat.le_refl _),l2⟩

-- Negative control. The view may include both grants in a registry, the
-- reservation bytes, callers, consumers and the winning suffix. Only
-- the association selecting one of these two grants has to be absent.
theorem cannotReconstruct {A : Type} (retained : Nat → A) (same : retained 100 = retained 101) :
    ¬∃ revalidate : A → Prop, ∀ expMs, Admitted start (image 0) (request 99 0 expMs) →
      (revalidate (retained expMs) ↔ Admitted afterIssue (image 1) (request 100 1 expMs)) := by
  rintro ⟨f,correct⟩
  obtain ⟨old,new,_,denied,ok⟩ := indistinguishable
  have yes := (correct 101 new).mpr ok
  rw [← same] at yes
  exact denied ((correct 100 old).mp yes)

-- Binding the expiry is sufficient for the expiry test in this
-- example. It does not replace checking a live issuer and permissions.
theorem exactExpiry (expMs : Nat) :
    Admitted afterIssue (image 1) (request 100 1 expMs) ↔ 100 < expMs :=
  ⟨fun ok => ok.live,fun valid => grantOnly l2 valid⟩

def currentGrant (s : Live) (now : Nat) (c : Claims) :=
  decide (s.issuer c.issuer = true ∧ s.registry (s.ids c.sponsor) = some c.kind ∧
    s.sponsored c.actor c.sponsor = true ∧ s.active c.token = true ∧
    c.issued ≤ now ∧ now < c.expires)

-- Only bytes extracted from a signed and accepted token are admissible.
-- This does not verify a signature by treating a claims body as an envelope.
structure Saved where
  claims : ByteArray
  receipts : List Nat
  repo : String
  expiry : Nat

def save (verify : Verify) (s : Live) (time : Nat) (wire : ByteArray) (ids : List Nat) :
    Option Saved := do
  let c ← accept verify s time wire
  let (_,payload,_) ← decodeToken wire
  guard (grantsVerb c.verbs .land = true)
  return ⟨payload,ids,c.repo,c.expires⟩

def again (s : Live) (time : Nat) (saved : Saved) :=
  (body saved.claims).any fun c =>
    decide (saved.repo = c.repo ∧ saved.expiry = c.expires) &&
    grantsVerb c.verbs .land && currentGrant s time c

theorem persisted (written : save verify s time wire ids = some stored) :
    stored.receipts = ids ∧ ∃ c, accept verify s time wire = some c ∧
      body stored.claims = some c ∧ stored.repo = c.repo ∧ stored.expiry = c.expires ∧
      grantsVerb c.verbs .land = true := by
  simp [save,guard,Option.bind_eq_some_iff] at written
  obtain ⟨c,ok,d,b,⟨sig,decodedWire⟩,land,rfl⟩ := written
  obtain ⟨⟨b',sig',prior,_⟩,_⟩ := grants ok
  rw [decodedWire] at prior
  cases Option.some.inj prior
  exact ⟨rfl,c,ok,(decoded decodedWire).2.2,rfl,rfl,land⟩

theorem durableRecheck (written : save verify s time wire ids = some stored)
    (next : Live) (later : Nat) :
    again next later stored = true ↔ ∃ c, accept verify next later wire = some c := by
  obtain ⟨_,c,was,read,repo,expiry,land⟩ := persisted written
  obtain ⟨⟨b,sig,decode,signed⟩,_⟩ := grants was
  simp [again,read,repo,expiry,land,currentGrant,accept,decode,signed,guard,
        Option.bind_eq_some_iff]

def resample (s : Live) (saved : Saved) (rolesOK windowOK : Bool) (atMs period : Nat) :
    ReservationSweep.Retry :=
  ⟨atMs,period,again s atMs saved && rolesOK && windowOK⟩

theorem activeGrant {ctx : LandingWorker.Context} {row : ReservationSweep.Hold}
    (win : LandingWorker.after .rfc ctx row liveRow tape cursor
      (resample s saved rolesOK windowOK now period) = .rebind next) :
    ctx.boot = false ∧ ctx.owner = true ∧ now < row.due ∧ ctx.retries < 8 ∧
    cursor = tape.cursor ∧ row.checked < cursor ∧ next.decided = now ∧
    rolesOK = true ∧ windowOK = true ∧ again s now saved = true ∧ now < saved.expiry := by
  obtain ⟨boot,owner,early,tried⟩ := LandingWorker.activeOnly win
  obtain ⟨same,other,_,cursorEq,advanced,fresh,_⟩ := LandingWorker.projectedBeforePut win
  rw [cursorEq] at win
  have yes := ((LandingWorker.retryExact same other).mp win).2.2.1
  simp only [ReservationSweep.allowed,resample,Bool.and_eq_true] at yes
  obtain ⟨⟨againOK,roles⟩,windowOK⟩ := yes.1.1.1
  refine ⟨boot,owner,early,tried,cursorEq,advanced,fresh,roles,windowOK,againOK,?_⟩
  unfold again at againOK
  cases h : body saved.claims with
  | none => simp [h] at againOK
  | some c =>
    simp [h,currentGrant] at againOK
    exact againOK.1.1.2.symm ▸ againOK.2.2.2.2.2.2

#print axioms recheck
#print axioms freshView
#print axioms grantOnly
#print axioms indistinguishable
#print axioms cannotReconstruct
#print axioms exactExpiry
#print axioms persisted
#print axioms durableRecheck
#print axioms activeGrant
end Wvn.GrantBinding
