import ClockCut
import EntityRing
import WriterAuthority

/- PS-CORE-03, PS-WIRE-LOG-02. Classify the complete signed frame.
   Non-clock entry authorization, footprints, covered checkpoint tips and
   other slot guards are conjunctive checks at the same prefix. -/
namespace Wvn.ClockAuthority
open WireCbor (Data)
open SequenceWire (Digest)
open SignatureBinding (Verify)
open EntryMerkle (Hash)
open EntityRing (Registry good resolves liveAdmin)
open ClockCut (Authority Point)
open RootAction (Signer)

structure View where
  registry : Registry
  signers : List Signer
  tips : List Digest

def covered (tips : List Digest) : Data → Bool
  | .array [_,.nat 9,.array [.nat n,d,_,_,_,_]] =>
    decide (0 < n ∧ n ≤ tips.length) && (tips[n-1]?).any (fun key => decide (Digest.read d = some key))
  | _ => true

theorem atOrdinal (yes : covered tips (.array [s,.nat 9,.array [.nat n,d,a,b,t,k]]) = true) :
    0 < n ∧ n ≤ tips.length ∧ ∃ x, tips[n-1]? = some x ∧ Digest.read d = some x := by
  simpa only [covered,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq,and_assoc] using yes

def admins (s : View) :=
  (s.registry.entities.filter liveAdmin).map (fun e => e.owner.name)

def voters (s : View) (names : List String) :=
  (admins s).filter (fun x => names.contains x)

def enough (s : View) (names : List String) :=
  decide (max 1 (min 2 (admins s).length) ≤ (voters s names).length)

def target (now : Nat) : Data → Bool
  | .array [.nat t,_] => t == now
  | _ => false

def principal (h : Hash) (v : Verify) (s : View) (ep now tag : Nat) : Data → Option String
  | .array [.bytes raw,key,sig] => do
    let d ← Digest.read key
    let p ← s.signers.find? (fun p => decide (p.kid = d))
    guard (resolves s.registry p && p.globalAdmin)
    let c ← RootAction.inspect h v p ep now tag raw d sig
    guard (tag = 9 → target now c.fields = true)
    return p.name
  | _ => none

def autonomous (fields : List Data) : Bool :=
  match fields.getLast? with
  | some (.array [.nat 2,.array []]) => true
  | _ => false

def automatic : Data → Bool
  | .array [_,.nat 1,_] | .array [_,.nat 13,_] | .array [_,.nat 14,_] => true
  | .array [_,.nat 9,.array [_,_,_,_,_,.array []]] => true
  | .array [_,.nat 10,.array fs] => autonomous fs
  | .array [_,.nat 16,.array (.array [.nat 0,_]::fs)] => autonomous fs
  | .array [_,.nat 16,.array (.array [.nat 2,_]::fs)] => autonomous fs
  | .array [_,.nat 17,.array [_,_,_,_,_,_,.array [.nat 2,.array []]]] => true
  | .array [_,.nat 18,.array [.nat 1,_]] => true
  | .array [_,.nat 21,.array [.text "sys.packs",_,_,_,_,_,_,.null]] => true
  | _ => false

def rootSlots : Data → List (Nat × Data)
  | .array [_,.nat 20,.array [_,_,_,_,.array ps]] => ps.map (Prod.mk 20)
  | .array [_,.nat k,.array [p]] => if 2 ≤ k ∧ k ≤ 8 then [(k,p)] else []
  | _ => []

def votes : List Data → Option (List Data)
  | [.array [.null,.nat 9,.array [_,_,_,_,_,.array (x::xs)]]] => some (x::xs)
  | _ => none

def kind (h : Hash) (v : Verify) (s : View) (ep now : Nat) (es : List Data) :
    Option Authority := do
  guard (0 < es.length ∧ es.length ≤ 64)
  if es.any LogSchemas.overrideClock then
    let xs ← votes es
    guard (good s.registry)
    let names ← xs.mapM (principal h v s ep now 9)
    guard (enough s names)
    return .advance
  if es.all automatic then return .automatic
  if (es.flatMap rootSlots).any (fun row => (principal h v s ep now row.1 row.2).isSome)
    then return .admin
  return .client

def decideAt (h : Hash) (v : Verify) (s : View) (ep : Nat)
    (prior : Point) (now : Nat) (es : List Data) : Option Point := do
  let k ← kind h v s ep now es
  ClockCut.append prior now k

structure Cursor where
  log : LogOrder.Cursor
  long : Bool

def point (x : Cursor) : Point := ⟨x.log.len,x.log.clock,x.long⟩

def step (h : Hash) (v : Verify) (s : View) (w : WriterAuthority.Pre)
    (prev : Cursor) (src : CheckedFrame.Source) : Option (CheckedFrame.Verified × Cursor) := do
  let (f,log) ← WriterAuthority.step h v w prev.log src
  guard (s.tips.length = prev.log.len ∧ f.data.entries.all (covered s.tips) = true)
  let next ← decideAt h v s f.fields.epoch (point prev) f.fields.clock f.data.entries
  return (f,⟨log,next.long⟩)

variable {h : Hash} {v : Verify}

theorem voted (ok : principal h v s ep now 9 x = some name) :
    ∃ raw key sig d p c, x = .array [.bytes raw,key,sig] ∧ Digest.read key = some d ∧
      resolves s.registry p = true ∧ p.globalAdmin = true ∧ p.name = name ∧
      RootAction.inspect h v p ep now 9 raw d sig = some c ∧
      c.epoch = ep ∧ c.start ≤ now ∧ now < c.expiry ∧ target now c.fields = true := by
  unfold principal at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨d,r,p,_,⟨a,b⟩,c,yes,t,rfl⟩ := ok
    obtain ⟨_,_,_,_,epoch,_,l,r',_⟩ := RootAction.qualified yes
    exact ⟨_,_,_,_,_,_,rfl,r,a,b,rfl,yes,epoch,l,r',t⟩
  · contradiction

theorem distinct (ok : good s.registry = true) :
    (voters s names).Nodup := by
  have nd := (EntityRing.invariants ok).1
  exact nd.sublist (List.filter_sublist.trans (List.Sublist.map _ List.filter_sublist))

theorem duplicate (s : View) (n : String) (ps : List String) :
    voters s (n::n::ps) = voters s (n::ps) := by
  simp [voters]

theorem signedQuorum (ok : kind h v s ep now es = some .advance) :
    ∃ xs names, votes es = some xs ∧ xs.mapM (principal h v s ep now 9) = some names ∧
      good s.registry = true ∧ (voters s names).Nodup ∧ enough s names = true := by
  unfold kind at ok
  by_cases b : es.any LogSchemas.overrideClock = true
  · simp [b,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,xs,hit,reg,names,checked,quorum⟩ := ok
    exact ⟨xs,names,hit,checked,reg,distinct reg,quorum⟩
  · simp [b,guard,Option.bind_eq_some_iff] at ok
    split at ok
    · simp at ok
    · split at ok <;> simp at ok

theorem noBypass (ok : decideAt h v s ep a now es = some y)
    (after : a.len ≠ 0) (large : a.clock+86400000 < now) :
    kind h v s ep now es = some .advance := by
  obtain ⟨k,auth,yes⟩ := Option.bind_eq_some_iff.mp ok
  by_cases eq : k = .advance
  · exact eq ▸ auth
  · exact False.elim ((Nat.not_le.mpr large) (ClockCut.ordinary yes after eq).1)

theorem ordinary (ok : kind h v s ep now es = some .admin) :
    ∃ x ∈ es.flatMap rootSlots, ∃ name, principal h v s ep now x.1 x.2 = some name := by
  by_cases ex : (es.flatMap rootSlots).any
    (fun x => (principal h v s ep now x.1 x.2).isSome) = true
  · simpa only [List.any_eq_true,Option.isSome_iff_exists] using ex
  · unfold kind at ok
    by_cases b : es.any LogSchemas.overrideClock = true
    · simp [b,guard,Option.bind_eq_some_iff] at ok
    · simp [b,ex,guard,Option.bind_eq_some_iff] at ok
      split at ok <;> simp_all

theorem checkpoint (ok : step h v s w prev src = some (f,next)) :
    s.tips.length = prev.log.len ∧ ∀ e ∈ f.data.entries, covered s.tips e = true := by
  simp [step,guard,Option.bind_eq_some_iff] at ok
  grind

theorem joined (ok : step h v s w prev src = some (f,next)) :
    WriterAuthority.step h v w prev.log src = some (f,next.log) ∧
    decideAt h v s f.fields.epoch (point prev) f.fields.clock f.data.entries =
      some (point next) := by
  simp [step,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨x,y,b,_,pt,c,rfl,rfl⟩ := ok
  obtain ⟨_,order,_⟩ := WriterAuthority.ordered b
  have facts := LogOrder.onTip order
  obtain ⟨k,_,ck⟩ := Option.bind_eq_some_iff.mp c
  obtain ⟨_,rfl⟩ := ClockCut.commit.mp ck
  have a : y.len = prev.log.len+1 := facts.2.2.1
  have z : y.clock = x.fields.clock := facts.2.2.2.2.2.2.2.1
  exact ⟨b,by simpa [point,ClockCut.next,a,z] using c⟩

#print axioms atOrdinal
#print axioms voted
#print axioms distinct
#print axioms duplicate
#print axioms signedQuorum
#print axioms noBypass
#print axioms ordinary
#print axioms checkpoint
#print axioms joined

end Wvn.ClockAuthority
