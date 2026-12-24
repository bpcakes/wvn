import FrameKeys
/- sharded WIRE-JF-01 and sharded PROJ-01. Intersect structural validity, the
   common authenticated prefix, clock, phase, ordinal budgets and the
   typed selectors. This is a decision at one proposed frame. Per-entry
   semantic qualification and the authenticated view are inputs. -/
namespace Wvn.FrameAdmission
open WireCbor FrameKeys JournalFrame

structure View where
  roster : List Nat
  cursor : Nat
  current : Nat
  floor : Nat
  ceiling : Nat
  recovery : Bool
  pending : Nat
  previousDigest : Option ByteArray
  history : List Extra
  quiesced : Bool

structure Evidence where
  checked : Nat
  qualified : Bool
  context : Context

def shard : FrameWire.Shard → Shard
  | .ctl => .control
  | .repo r => .repo (WireAtoms.name r)

def header (v : View) (s : FrameWire.Shard) (n gen now : Nat) : FrameDecision.Header :=
  ⟨shard s,n,gen,now,v.roster,v.cursor,v.current,v.ceiling,v.recovery,v.pending⟩

def derive (s : FrameWire.Shard) (n : Nat) : List Data → List Evidence → Option (List Selection)
  | [],[] => some []
  | x :: xs,h :: hs => do
    guard (h.checked = n ∧ h.qualified = true)
    return (← keys s x h.context) :: (← derive s n xs hs)
  | _,_ => none

inductive Aligned (s : FrameWire.Shard) (n : Nat) :
    List Data → List Evidence → List Selection → Prop where
  | nil : Aligned s n [] [] []
  | cons (checked : h.checked = n) (qualified : h.qualified = true)
      (chosen : keys s x h.context = some a) (rest : Aligned s n xs hs as') :
      Aligned s n (x :: xs) (h :: hs) (a :: as')

theorem derived (ok : derive s n xs hs = some rows) : Aligned s n xs hs rows := by
  induction xs generalizing hs rows with
  | nil =>
    cases hs <;> simp [derive] at ok
    exact ok ▸ .nil
  | cons x xs ih =>
    cases hs <;> simp [derive,Option.bind_eq_some_iff,guard] at ok
    obtain ⟨⟨a,b⟩,_,hit,_,rest,rfl⟩ := ok
    exact .cons a b hit (ih rest)

theorem sizes (ok : Aligned s n xs hs rows) : hs.length = xs.length ∧ rows.length = xs.length := by
  induction ok <;> simp_all

def phaseItem (h : FrameDecision.Header) (x : Selection) : FrameDecision.Item :=
  ⟨x.tag,h.shard,h.ordinal,true,[],[]⟩

def entries (h : FrameDecision.Header) (xs : List Selection) := xs.map (phaseItem h)

def mutates (x : Selection) := x.tag == .beginRevoke || x.tag == .finalizeRevoke

def declared (x : Selection) :=
  !mutates x || decide (Footprints.Key.ctl .openSet ∈ x.pair.writes)

-- Empty read/write lists are only an erasure for the phase and budget
-- decision. The separate typed check below sees every selector.
def check (v : View) (h : FrameDecision.Header) (xs : List Selection) :=
  decide (0 < h.generation ∧ v.floor ≤ h.clock ∧ h.pending ≤ RecoveryBudget.maxOpen) &&
  FrameDecision.admit h (entries h xs) && xs.all declared && Footprints.isolated (pairs xs)

theorem scope (ok : check v h xs = true) :
    0 < h.generation ∧ v.floor ≤ h.clock ∧ h.pending ≤ RecoveryBudget.maxOpen ∧
    FrameDecision.Allowed h (entries h xs) ∧ (∀ x ∈ xs, declared x = true) ∧
    (pairs xs).Pairwise Footprints.Independent := by
  simpa only [check,Bool.and_eq_true,decide_eq_true_eq,FrameDecision.admission,
    List.all_eq_true,Footprints.allPairs,and_assoc] using ok

theorem atMostOne (ok : check v h xs = true) : (xs.filter mutates).length ≤ 1 := by
  obtain ⟨_,_,_,_,writes,ind⟩ := scope ok
  have separate := List.pairwise_map.mp ind
  have full : (xs.filter mutates).Pairwise (fun a b =>
      Footprints.Independent a.pair b.pair) := List.Pairwise.filter _ separate
  have both : ∀ a ∈ xs.filter mutates, Footprints.Key.ctl .openSet ∈ a.pair.writes := by
    intro a hit
    obtain ⟨mem,writer⟩ := List.mem_filter.mp hit
    simpa [declared,writer] using writes a mem
  generalize xs.filter mutates = ys at both full ⊢
  match ys with
  | [] | [_] => simp
  | a::b::rest =>
    have collision := Footprints.sharedWrite (both a (by simp)) (both b (by simp))
    exact False.elim (collision ((List.pairwise_cons.mp full).1 b (by simp)))

def project (code : Footprints.Key → Nat) (h : FrameDecision.Header) (xs : List Selection) :
    Frame Footprints.SetPair :=
  ⟨h.shard,h.ordinal,h.generation,h.clock,(pairs xs).map (Footprints.erase code h.shard h.ordinal)⟩

theorem valid (code : Footprints.Key → Nat) (inject : ∀ x y, code x = code y → x = y)
    (ok : check v h xs = true) :
    JournalFrame.Valid (FrameDecision.view h) (project code h xs) (fun _ => True) := by
  obtain ⟨_,_,_,allowed,_,ind⟩ := scope ok
  have s := allowed.1
  refine ⟨s.created,s.contiguous,s.generation,s.timed,?_,?_,?_,
    Footprints.frame inject (Footprints.allPairs.mpr ind),s.width⟩
  · simpa [project,pairs,FrameDecision.frame,entries] using s.nonempty
  · simpa [project,pairs,FrameDecision.frame,entries] using s.bounded
  · intro e mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl,rfl,trivial⟩

theorem controlBudget (ok : check v h xs = true) (ctl : h.shard = .control)
    (live : h.recovery = false) :
    let b := FrameDecision.starts (entries h xs)
    let f := FrameDecision.finishes (entries h xs)
    let k := h.pending + b - f
    OnlineControl h.ordinal ∧ h.pending ≤ RecoveryBudget.maxOpen ∧ f ≤ h.pending ∧
    k ≤ RecoveryBudget.maxOpen ∧ h.ordinal + 1 + 2 + k + RecoveryBudget.retryMargin < maxSQL :=
  RecoveryBudget.controlExact.mp (FrameDecision.online
    (FrameDecision.admission.mpr (scope ok).2.2.2.1) ctl live)

theorem repoBudget (ok : check v h xs = true) (repo : h.shard = .repo r)
    (live : h.recovery = false) : h.ordinal < RecoveryBudget.normalMaxRepoOrdinal := by
  apply RecoveryBudget.ordinal.mp
  apply RecoveryBudget.repoExact.mpr
  exact FrameDecision.repoOnline (FrameDecision.admission.mpr (scope ok).2.2.2.1) repo live

structure Plan where
  head : FrameDecision.Header
  rows : List Selection
  previous : Option ByteArray

def prepare (v : View) (hs : List Evidence) (raw : ByteArray) : Option Plan := do
  let .array [.nat 1,z,.nat n,prev,.nat gen,.nat now,.array es] ← ProtocolCbor.read raw | none
  let s ← FrameWire.readShard z
  guard (FrameWire.previous n prev = true ∧ FrameWire.valid s n gen now es = true)
  let xs ← derive s n es hs
  return ⟨header v s n gen now,xs,match prev with | .bytes bs => some bs | _ => none⟩

theorem source (has : prepare v hs raw = some p) :
    FrameWire.accept raw = true ∧ hs.length = p.rows.length ∧
    ∃ z n prev gen now es s, ProtocolCbor.Canonical raw
      (.array [.nat 1,z,.nat n,prev,.nat gen,.nat now,.array es]) ∧
      FrameWire.readShard z = some s ∧ p.head = header v s n gen now ∧
      Aligned s n es hs p.rows := by
  simp [prepare,Option.bind_eq_some_iff] at has
  obtain ⟨obj,read,done⟩ := has
  split at done
  · simp [Option.bind_eq_some_iff,guard] at done
    obtain ⟨s,sh,⟨left,good⟩,xs,hit,rfl⟩ := done
    have a := derived hit
    have lens := sizes a
    refine ⟨?_,lens.1.trans lens.2.symm,_,_,_,_,_,_,s,ProtocolCbor.exact.mp read,sh,rfl,a⟩
    simp [FrameWire.accept,read,FrameWire.frame,sh,left,good]
  · contradiction

-- The first coordinate checks this proposal in isolation. Only the
-- second can additionally match the authenticated tip and history.
def current (v : View) (p : Plan) :=
  decide (p.previous = v.previousDigest ∧ v.roster.length ≤ 65535 ∧
    (v.history ++ added p.rows).Nodup ∧
    (∀ x ∈ p.rows, x.offline = true → v.quiesced = true) ∧
    (∀ x ∈ p.rows, x.tag = .create → v.roster.length < 65535))

def decideFrame (v : View) (hs : List Evidence) (raw : ByteArray) : Option (Bool × Bool) := do
  let p ← prepare v hs raw
  let yes := check v p.head p.rows && supplemental p.rows
  return (yes,yes && current v p)

theorem stronger (ok : decideFrame v hs raw = some (literal,true)) :
    literal = true ∧ FrameWire.accept raw = true ∧
    ∃ p, prepare v hs raw = some p ∧ check v p.head p.rows = true ∧
      (added p.rows).Nodup ∧ (p.rows.filter mutates).length ≤ 1 ∧ current v p = true := by
  simp [decideFrame,Option.bind_eq_some_iff,supplemental] at ok
  obtain ⟨p,h,lit,⟨yes,unique⟩,tip⟩ := ok
  exact ⟨lit.symm.trans (by simp [yes,unique]),(source h).1,p,h,yes,unique,atMostOne yes,tip⟩

theorem prefixAgreement (ok : current v p = true) :
    p.previous = v.previousDigest ∧ v.roster.length ≤ 65535 ∧
    (v.history ++ added p.rows).Nodup ∧
    (∀ x ∈ p.rows, x.offline = true → v.quiesced = true) ∧
    (∀ x ∈ p.rows, x.tag = .create → v.roster.length < 65535) := of_decide_eq_true ok

theorem nonReuse (ok : current v p = true)
    (prior : e ∈ v.history) (proposed : e ∈ added p.rows) : False :=
  (List.nodup_append.mp (prefixAgreement ok).2.2.1).2.2 _ prior _ proposed rfl

theorem historyPreserved (ok : current v p = true) (saved : e ∈ v.history) :
    e ∈ v.history ++ added p.rows ∧ (v.history ++ added p.rows).Nodup :=
  ⟨List.mem_append_left _ saved,(prefixAgreement ok).2.2.1⟩

theorem replayContext (ok : decideFrame v hs raw = some (literal,true)) :
    ∃ p, prepare v hs raw = some p ∧ p.previous = v.previousDigest ∧
      (v.history ++ added p.rows).Nodup := by
  obtain ⟨_,_,p,read,_,_,_,yes⟩ := stronger ok
  exact ⟨p,read,(prefixAgreement yes).1,(prefixAgreement yes).2.2.1⟩

#print axioms derived
#print axioms sizes
#print axioms scope
#print axioms atMostOne
#print axioms valid
#print axioms controlBudget
#print axioms repoBudget
#print axioms source
#print axioms stronger
#print axioms prefixAgreement
#print axioms nonReuse
#print axioms historyPreserved
#print axioms replayContext
end Wvn.FrameAdmission
