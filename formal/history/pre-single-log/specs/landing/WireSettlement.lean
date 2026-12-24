import WireFields
/- sharded WIRE-SFR-01. This module defines the Failed arm and shared JobOriginKey. Acceptance here
   does not establish signer enrollment or the result of verify_strict. -/
namespace Wvn.WireSettlement
open WireCbor WireFields

structure Origin where
  repo : String
  kind : Nat
  key : String
  attempt : Nat
  runner : String
  signer : ByteArray
  requestHash : ByteArray
  generation : Nat
  deriving DecidableEq

structure Binding where
  repo : String
  branch : String
  change : String
  admission : Nat
  expected : ByteArray
  base : ByteArray
  check : String
  digest : ByteArray
  attempt : Nat
  deriving DecidableEq

structure Report where
  origin : Origin
  binding : Option Binding
  exitCode : Nat
  clean : Bool
  complete : Bool
  failureClass : Nat
  log : Option ByteArray
  diagnostic : String
  deriving DecidableEq

def Origin.valid (o : Origin) := identifier true o.repo && decide (o.kind < 4) &&
  scopedName o.key && (o.kind != 3 || identifier false o.key) && positive o.attempt && identifier true o.runner &&
  decide (o.signer.size = 32 ∧ o.requestHash.size = 32) && positive o.generation

def Binding.valid (q : Binding) := identifier true q.repo && identifier false q.branch &&
  identifier true q.change && positive q.admission && scopedName q.check &&
  decide (q.expected.size = 32 ∧ q.base.size = 32 ∧ q.digest.size = 32) && positive q.attempt

abbrev Bound (o : Origin) (q : Binding) :=
  q.repo = o.repo ∧ q.check = o.key ∧ q.attempt = o.attempt ∧ o.kind = 0

def Report.valid (r : Report) :=
  r.origin.valid && (match r.binding with
    | none => true
    | some q => q.valid && decide (Bound r.origin q)) &&
  decide (1 ≤ r.exitCode ∧ r.exitCode < 2^32 ∧ r.failureClass < 2 ∧
    r.diagnostic.length ≤ 8192 ∧ r.diagnostic.toUTF8.size ≤ 16384) && (r.log.all fun bs => decide (bs.size = 32))

def Binding.wire (q : Binding) : Data := .array [.text q.repo,.text q.branch,.text q.change,
  .nat q.admission,.bytes q.expected,.bytes q.base,.text q.check,.bytes q.digest,.nat q.attempt]

def Origin.wire (o : Origin) : Data := .array [.text o.repo,.nat o.kind,.text o.key,.nat o.attempt,
  .text o.runner,.bytes o.signer,.bytes o.requestHash,.nat o.generation]

def Report.wire (r : Report) : Data := .array [.nat 1,r.origin.wire,.array [.nat 1,
  .array [.nat 1,field (r.binding.map Binding.wire),.nat r.exitCode,.flag r.clean,.flag r.complete,
    .nat r.failureClass,field (r.log.map Data.bytes),.text r.diagnostic]]]

def binding : Data → Option Binding
  | .array [.text a,.text b,.text c,.nat d,.bytes e,.bytes f,.text g,.bytes h,.nat i] =>
    some ⟨a,b,c,d,e,f,g,h,i⟩
  | _ => none

def origin : Data → Option Origin
  | .array [.text a,.nat b,.text c,.nat d,.text e,.bytes f,.bytes g,.nat h] =>
    some ⟨a,b,c,d,e,f,g,h⟩
  | _ => none

def optional (f : Data → Option α) : Data → Option (Option α)
  | .null => some none
  | x => (f x).map some

def blob : Data → Option ByteArray
  | .bytes b => some b
  | _ => none

def report : Data → Option Report
  | .array [.nat 1,o,.array [.nat 1,.array [.nat 1,q,.nat e,.flag c,.flag d,.nat f,l,.text s]]] =>
    return ⟨← origin o,← optional binding q,e,c,d,f,← optional blob l,s⟩
  | _ => none

def parse (raw : ByteArray) : Option Report := do
  let r ← report (← ProtocolCbor.read raw)
  guard (r.valid = true)
  return r

def signed (wire : ByteArray) : Option (Report × ByteArray × ByteArray) := do
  let .array [.bytes raw,.bytes sig] ← ProtocolCbor.read wire | none
  guard (sig.size = 64)
  return (← parse raw,raw,sig)

theorem bindingRound (q : Binding) : binding q.wire = some q := by rfl

theorem originRound (o : Origin) : origin o.wire = some o := by rfl

theorem reportRound (r : Report) : report r.wire = some r := by
  rcases r with ⟨o,_|q,e,c,d,f,_|l,s⟩ <;> rfl

theorem positionExact {q p : Binding} : q.wire = p.wire ↔ q = p := by
  exact ⟨fun h => Option.some.inj ((bindingRound q).symm.trans
    ((congrArg binding h).trans (bindingRound p))),congrArg Binding.wire⟩

theorem distinctPayloads {r t : Report} (different : r ≠ t) : r.wire ≠ t.wire := by
  intro eq
  apply different
  exact Option.some.inj ((reportRound r).symm.trans ((congrArg report eq).trans (reportRound t)))

theorem reads {r : Report} (h : ProtocolCbor.read raw = some r.wire) (v : r.valid = true) :
    parse raw = some r := by simp [parse,h,reportRound,v,guard]

theorem fieldsOf (h : parse raw = some r) :
    r.origin.valid = true ∧ (∀ q, r.binding = some q → q.valid = true ∧ Bound r.origin q) ∧
    1 ≤ r.exitCode ∧ r.exitCode < 2^32 ∧ r.failureClass < 2 ∧
    r.diagnostic.length ≤ 8192 ∧ r.diagnostic.toUTF8.size ≤ 16384 ∧ r.log.all (fun bs => decide (bs.size = 32)) = true := by
  have yes : r.valid = true := by
    simp [parse,guard,Option.bind_eq_some_iff] at h
    exact h.choose_spec.2.2
  simp only [Report.valid,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨o,q⟩,lo,hi,kind,count,sz⟩,lg⟩ := yes
  refine ⟨o,?_,lo,hi,kind,count,sz,lg⟩
  intro b hit
  simpa [hit] using q

theorem bindInverse (h : binding x = some q) : q.wire = x := by
  fun_cases binding x <;> simp_all [binding] <;> subst q <;> rfl

theorem originInverse (h : origin x = some o) : o.wire = x := by
  fun_cases origin x <;> simp_all [origin] <;> subst o <;> rfl

theorem optInverse {f : Data → Option α} {g : α → Data}
    (exact : ∀ {d a}, f d = some a → g a = d) (h : optional f x = some v) :
    field (v.map g) = x := by
  unfold optional at h
  split at h
  · cases Option.some.inj h
    rfl
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨a,ok,rfl⟩ := h
    exact exact ok

theorem inverse (h : report x = some r) : r.wire = x := by
  fun_cases report x
  · simp [report,Option.bind_eq_some_iff] at h
    obtain ⟨o,good,q,ok,b,hit,rfl⟩ := h
    have eq := optInverse (g := Data.bytes) (f := blob)
      (by intro x v p; cases x <;> simp_all [blob]) hit
    simp [Report.wire,originInverse good,optInverse bindInverse ok,eq]
  · simp_all [report]

theorem canonical (h : parse raw = some r) :
    ProtocolCbor.Canonical raw r.wire ∧ r.valid = true := by
  simp [parse,guard,Option.bind_eq_some_iff] at h
  obtain ⟨obj,read,parsed,v⟩ := h
  rw [inverse parsed]
  exact ⟨ProtocolCbor.exact.mp read,v⟩

def envelope (raw sig : ByteArray) : Data := .array [.bytes raw,.bytes sig]

theorem unwrap : signed wire = some (r,raw,sig) ↔
    ProtocolCbor.read wire = some (envelope raw sig) ∧ sig.size = 64 ∧ parse raw = some r := by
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
    simp [signed,h,envelope,size,ok,guard]

abbrev Verify := ByteArray → ByteArray → ByteArray → Bool

def eligible (verify : Verify) (expected : Binding) (wire : ByteArray) : Bool :=
  (signed wire).any fun (r,raw,sig) =>
    verify r.origin.signer (preimage .settlement raw) sig &&
    decide (r.binding = some expected ∧ r.clean = true ∧ r.complete = true ∧ r.failureClass = 0)

theorem exact : eligible verify expected wire = true ↔
    ∃ (r : Report) (raw sig : ByteArray), ProtocolCbor.Canonical wire (envelope raw sig) ∧ sig.size = 64 ∧
      ProtocolCbor.Canonical raw r.wire ∧ r.valid = true ∧
      verify r.origin.signer (preimage .settlement raw) sig = true ∧
      r.binding = some expected ∧ r.clean = true ∧ r.complete = true ∧ r.failureClass = 0 := by
  constructor
  · intro yes
    unfold eligible at yes
    cases h : signed wire with
    | none => simp [h] at yes
    | some t =>
      obtain ⟨r,raw,sig⟩ := t
      obtain ⟨outer,size,p⟩ := unwrap.mp h
      obtain ⟨inner,v⟩ := canonical p
      refine ⟨r,raw,sig,ProtocolCbor.exact.mp outer,size,inner,v,?_⟩
      simpa [h] using yes
  · rintro ⟨r,raw,sig,out,size,inn,v,h,ok⟩
    have := unwrap.mpr ⟨ProtocolCbor.exact.mpr out,size,reads (ProtocolCbor.exact.mpr inn) v⟩
    simpa [eligible,this,h] using ok

theorem independent (different : actual ≠ expected) (h : signed wire = some (r,raw,sig))
    (q : r.binding = some actual) : eligible verify expected wire = false := by
  simp [eligible,h,q,different]

theorem boundKey (yes : eligible verify q wire = true) :
    ∃ r raw sig, signed wire = some (r,raw,sig) ∧ r.binding = some q ∧
      Bound r.origin q ∧ q.valid = true ∧ 0 < r.exitCode := by
  obtain ⟨r,b,s,out,size,inn,v,_,qb,_⟩ := exact.mp yes
  have p := reads (ProtocolCbor.exact.mpr inn) v
  have f := fieldsOf p
  have both := f.2.1 q qb
  exact ⟨r,b,s,unwrap.mpr ⟨ProtocolCbor.exact.mpr out,size,p⟩,qb,both.2,both.1,f.2.2.1⟩

#print axioms bindingRound
#print axioms originRound
#print axioms reportRound
#print axioms positionExact
#print axioms distinctPayloads
#print axioms reads
#print axioms fieldsOf
#print axioms bindInverse
#print axioms originInverse
#print axioms optInverse
#print axioms inverse
#print axioms canonical
#print axioms unwrap
#print axioms exact
#print axioms independent
#print axioms boundKey
end Wvn.WireSettlement
