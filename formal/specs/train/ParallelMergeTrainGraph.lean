import FiniteGraph
import GroupReservation
import QueueAdmissionFence
import QueuePermit
import MergeConflict

/- PS-PROJ-06. Independent Safe successor relation. Each edge carries
   the action number in Work order and the full destination state. -/
namespace Wvn.ParallelMergeTrainGraph
open FiniteGraph

structure State where
  tip : Nat
  scope : Nat
  fails : Nat
  period : Nat
  veto : Nat
  queued : Nat
  winner : Nat
  other : Nat
  approval : Nat
  raced : Nat
  qualified : Nat
  blocked : Nat
  phase : Nat
  high : Nat
  leftLive : Nat
  rightLive : Nat
  rightView : Nat
  expected : Nat
  withheld : Nat
  sameId : Nat
  caller : Nat
  eviction : Nat
  exact : Nat
  head : Nat
  used : Nat
  leftFirst : Nat
  rightFirst : Nat
  accepted : Nat
  stopped : Nat
  callerLive : Nat
  parentLive : Nat
  cause : Nat
  constrained : Nat
  denial : Nat
  trial : Nat
  archiveLive : Nat
  metadataLive : Nat
  releaseLive : Nat

def encode (s : State) : Row :=
  s.tip :: s.scope :: s.fails :: s.period :: s.veto :: s.queued :: s.winner :: s.other :: s.approval :: s.raced :: s.qualified :: s.blocked :: s.phase :: s.high :: s.leftLive :: s.rightLive :: s.rightView :: s.expected :: s.withheld :: s.sameId :: s.caller :: s.eviction :: s.exact :: s.head :: s.used :: s.leftFirst :: s.rightFirst :: s.accepted :: s.stopped :: s.callerLive :: s.parentLive :: s.cause :: s.constrained :: s.denial :: s.trial :: s.archiveLive :: s.metadataLive :: s.releaseLive :: []

def decode : Row → Option State
  | tip :: scope :: fails :: period :: veto :: queued :: winner :: other :: approval :: raced :: qualified :: blocked :: phase :: high :: leftLive :: rightLive :: rightView :: expected :: withheld :: sameId :: caller :: eviction :: exact :: head :: used :: leftFirst :: rightFirst :: accepted :: stopped :: callerLive :: parentLive :: cause :: constrained :: denial :: trial :: archiveLive :: metadataLive :: releaseLive :: [] => some ⟨tip, scope, fails, period, veto, queued, winner, other, approval, raced, qualified, blocked, phase, high, leftLive, rightLive, rightView, expected, withheld, sameId, caller, eviction, exact, head, used, leftFirst, rightFirst, accepted, stopped, callerLive, parentLive, cause, constrained, denial, trial, archiveLive, metadataLive, releaseLive⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

theorem injective (eq : encode a = encode b) : a = b := by
  have h := congrArg decode eq
  simpa only [roundtrip, Option.some.injEq] using h

def edge (n : Nat) (s : State) : Row := n :: encode s

def start : State := ⟨0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,1,1,0,1,0,0,0,0,0,0,1,1,0,0,0,0,1,1,1⟩
def initial : Rows := encode {start with phase := 1} ::
  (List.range 5).map fun i => encode {start with qualified := i}

def lanes (s : State) : Rows :=
  if s.queued == 0 then [] else
  (if s.qualified == 1 then [edge 0 {s with tip := 1-s.tip}] else []) ++
  (if s.veto == 1 then [edge 3 {s with veto := 2}] else
    (if s.scope == 0 then [edge 1 {s with scope := 1, fails := 0, period := 0}] else []) ++
    (if s.veto == 0 then [edge 2 {s with veto := 1, fails := 0, period := 0}] else []) ++
    (if s.fails == 2 then [edge 5 {s with queued := 0, blocked := 1}]
    else [edge 4 {s with fails := s.fails+1, period := s.period+1}]))

def normal (s : State) : Rows :=
  lanes s ++
  (if s.winner == 1 || s.other == 1 then [] else
    (if s.raced == 0 then [edge 6 {s with approval := 0, raced := 1}] else []) ++
    (if s.approval == 0 then [edge 7 {s with approval := 1}]
    else [edge 8 {s with winner := 1, other := 1}]))

def pair (n count live : Nat) (width : Nat := 0) : State :=
  {start with phase := n, high := count, leftLive := live, rightLive := live, rightView := live, expected := width}

-- Live rows survive every other member's local actions. A stopped
-- attempt is not a new admission. An automatic publication advances
-- the authorized Revision while retaining the same high-water mark.
def goneLeft (s : State) (phase : Nat) := {s with phase, leftLive := 0}
def goneRight (s : State) := {s with phase := 4, rightLive := 0, rightView := 0}
def land (s : State) :=
  {s with phase := 9, leftLive := 0, rightLive := 0, rightView := 0, withheld := 1, used := s.head}

def groupCommit (s : State) : Rows :=
  if s.expected == 2 then [edge 16 (land s)] else []

def exchange (s : State) :=
  let q := if s.leftLive = 1 then [GroupReservation.old] else []
  let verdict := GroupReservation.orders q GroupReservation.leave GroupReservation.incoming
  {s with
    phase := 11
    leftFirst := (verdict[0]?.getD false).toNat
    rightFirst := (verdict[1]?.getD false).toNat
    accepted := (QueueAdmissionFence.compatible GroupReservation.incoming
      ⟨[],q,[]⟩ ⟨[GroupReservation.leave],[],[]⟩).toNat}

-- After X leaves, B still points to X and C still points to B.
-- Consult the executable bounded dependency walk for both slot orders.
def dependency (s : State) :=
  let q := DependencyReservation.prev
  let after := DependencyReservation.changed q DependencyReservation.clear
  let a := QueueCut.parentGuard after DependencyReservation.x
  let b := QueueCut.parentGuard q DependencyReservation.x
  {s with phase := 16, leftFirst := a.toNat, rightFirst := b.toNat, accepted :=
    (QueueAdmissionFence.compatible DependencyReservation.x q ⟨[DependencyReservation.clear],[],[]⟩).toNat}

-- The permission coordinates are also used in the unbounded proofs.
def flags (s : State) : QueueStop.Flags := ⟨s.leftLive == 1,s.stopped == 1,s.constrained == 1⟩

def stoppedBy (s : State) (cause : Nat) : State :=
  let event := if cause = 3 then QueueStop.Event.clear else .pop
  let next := QueueStop.advance (flags s) event
  {s with phase := 19, cause, stopped := next.blocked.toNat, leftLive := next.queued.toNat}

def restack (s : State) :=
  let next := QueueStop.advance (flags s) (.publish true)
  {s with phase := 20, head := 1, stopped := next.blocked.toNat}

def reentry (s : State) (writer : Bool) :=
  let yes := QueueStop.allowed (flags s) (.enter writer)
  let next := if yes then QueueStop.advance (flags s) (.enter writer) else flags s
  {s with
    phase := if writer then 22 else 23
    high := s.high + yes.toNat
    leftLive := next.queued.toNat
    stopped := next.blocked.toNat
    accepted := (writer && yes).toNat}

def decideSlot (s : State) :=
  let book : AuthorityPrefix.Book := {
    denied := if s.callerLive == 0 then [⟨0,"p"⟩] else
      if s.denial == 1 then [⟨0,"parent"⟩] else if s.denial == 2 then [⟨0,"leaf"⟩] else []
    grants := [((some "payroll","p",1),s.denial != 3)] }
  let a : SlotAuthority.Admission :=
    ⟨"payroll","main","X",none,some "p",[.principal "p",.principal "parent",.principal "leaf"]⟩
  let past := [QueueLanding.Past.mk "payroll" "main" "P" GroupReservation.d none]
  let live := if s.parentLive == 1 then [(GroupReservation.d,ByteArray.empty)] else []
  let ok := s.leftLive == 1 && QueuePermit.current book a &&
    QueueLineage.eligible past "payroll" "main" "P" live
  {s with phase := 26, accepted := ok.toNat, leftLive := if ok then 0 else s.leftLive, used := s.head}

def neutral (s : State) :=
  let x := {GroupReservation.incoming with group := none}
  let safe := QueueAdmissionFence.compatible x ⟨[],[],[]⟩ ⟨[GroupReservation.leave],[],[]⟩
  {s with phase := 27, leftFirst := 1, rightFirst := 1, accepted := safe.toNat}

def consumed (s : State) :=
  let x := {GroupReservation.incoming with repo := "other"}
  let p : QueueCohort.Position :=
    ⟨"payroll","main","chg_one",GroupReservation.d,"landing",true,[]⟩
  let safe := QueueAdmissionFence.compatible x ⟨[],[GroupReservation.old],[]⟩ ⟨[],[],[p]⟩
  {s with phase := 28, accepted := safe.toNat}

def stack (s : State) (eviction : Nat) :=
  let x := {GroupReservation.incoming with group := none}
  let prev : SequenceWire.Digest := ⟨2,ByteArray.empty⟩
  let missing : SequenceWire.Digest := ⟨3,ByteArray.empty⟩
  let links := [QueueOrigin.Link.mk x.expected (some prev) (some prev),
    ⟨prev,if eviction == 0 then some missing else none,none⟩]
  let allowed := QueueOrigin.solo x {} true (if eviction == 1 then 6 else 1) links [prev]
  {s with phase := 29, eviction, accepted := allowed.toNat}

def solo (s : State) := {s with phase := 18, high := 1, leftLive := 1}

-- Decode the two presence bits independently of the TLA+ guard.
def declareConstraints (s : State) (trial : Nat) :=
  let event := QueueStop.admission false (trial % 2 == 1) (trial / 2 == 1)
  let q := QueueStop.advance (flags s) event
  {s with phase := 30, trial, high := 1, leftLive := q.queued.toNat, constrained := q.constrained.toNat}

def exitBeforeFix (s : State) :=
  let q := QueueStop.advance (flags s) .pop
  {s with phase := 44, cause := 1, leftLive := q.queued.toNat, stopped := q.blocked.toNat,
          constrained := q.constrained.toNat}

def landAdmitted (s : State) :=
  let q := QueueStop.advance (flags s) .land
  {s with phase := 45, leftLive := q.queued.toNat, stopped := q.blocked.toNat,
          constrained := q.constrained.toNat}

def afterFix (s : State) :=
  let q := QueueStop.advance (flags s) (.publish false)
  {s with
    phase := 31, head := 1, leftLive := q.queued.toNat, stopped := q.blocked.toNat,
    constrained := q.constrained.toNat}

-- Reconstruct the flags at restart from the original declarations and
-- optional exit, rather than trusting a cached post-publication bit.
def resumeAfterFix (s : State) :=
  let entry := declareConstraints start s.trial
  let q := flags (afterFix (if s.cause == 1 then exitBeforeFix entry else entry))
  {s with phase := 46, leftLive := q.queued.toNat, stopped := q.blocked.toNat,
          constrained := q.constrained.toNat}

def repaired (s : State) (writer : Bool) :=
  let ok := QueueStop.allowed (flags s) (.enter writer)
  let q := if ok then QueueStop.advance (flags s) (.enter writer) else flags s
  {s with phase := if writer then 32 else 33
          leftLive := q.queued.toNat, stopped := q.blocked.toNat, constrained := q.constrained.toNat
          high := s.high + ok.toNat, accepted := ok.toNat}

def followup (s : State) (divergent : Bool) :=
  let landed := GroupReservation.d
  let next : SequenceWire.Digest := ⟨2,ByteArray.empty⟩
  let heads := if divergent then [next,landed] else [next]
  let d : QueueAuthority.Status := ⟨1,[landed],false,heads,none,[]⟩
  {s with
    phase := 35, head := divergent.toNat,
    accepted := (QueueAuthority.status d .abandon).isSome.toNat}

-- Cases 5 and 6 overlap. A selective proof may also be available for a
-- rollback. An unchanged later tip may also equal the pre-target Tree.
def forms (i : Nat) (erased : Bool) : RevertShape.Result :=
  let skip := RevertEvidence.disposition 20 (if erased then [21] else []) erased (!erased)
  ⟨i == 1 || i >= 4, i == 2 || i == 5 || i == 6 || (i != 4 && skip == some true), i == 3 || i == 6⟩

def keeps (removed : List Nat) := (decide (17 ∉ removed)).toNat

def rollback (s : State) (n : Nat) :=
  let span := [14,17]
  {s with
    phase := 37, trial := n, releaseLive := keeps span,
    parentLive := keeps (RevertShape.drop (forms n false) span)}

def rebuild (s : State) :=
  let form := forms s.trial true
  {s with
    phase := 39, archiveLive := keeps (RevertShape.drop form [14,17]),
    metadataLive := (!form.rollback || form.forward).toNat}

def early (s : State) :=
  {s with
    phase := 40,
    accepted := (RevertEvidence.disposition 20 [20] true false).isSome.toNat}

-- Finite Tree entries use natural labels for unequal member identities.
-- The line merge, flags and distinction between absent and empty bytes
-- use the production specification predicate, including its work meter.
def file (id : Nat) (chunk mode : Bool := false) : Option WireCbor.Data :=
  some (.array [.nat 0,.array [.nat id,.nat id,.flag chunk,.flag mode,.nat 6]])

def comparePath (i : Nat) (lost : Bool) :=
  let b := file 1
  let a := if i == 9 then b else if i == 12 then none else
    if i == 15 then some (.array [.nat 1,.bytes .empty]) else file 2 (i == 13) (i == 14)
  let t := if i == 7 then b else if i == 8 then a else file 3
  let x : TextLines.Raw := [65,10,71,10,66,10]
  let y : TextLines.Raw := [67,10,71,10,66,10]
  let z : TextLines.Raw := if i == 11 then [68,10,71,10,66,10] else
    if i == 16 then [0,10,71,10,66,10] else [65,10,71,10,68,10]
  MergeConflict.path b a t (if lost || i == 17 then none else some x)
    (if lost then none else some y) (some z)

def inspectEdit (s : State) :=
  {s with phase := 42, accepted := (comparePath s.trial false).toNat}

def replayEdit (s : State) :=
  {s with phase := 43, eviction := if s.accepted == 1 then (comparePath s.trial true).toNat else 0}

theorem noLostEviction (conflict : comparePath i false = true) : comparePath i true = true := by
  unfold comparePath at *
  apply MergeConflict.persistent conflict
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr rfl

theorem reopenEdit (s : State) :
    (replayEdit (inspectEdit s)).eviction = (inspectEdit s).accepted := by
  cases h : comparePath s.trial false with
  | false => simp [replayEdit,inspectEdit,h]
  | true => simp [replayEdit,inspectEdit,h,noLostEviction h]

def moves (s : State) : Rows :=
  match s.phase with
  | 0 => normal s
  | 1 => [edge 9 (pair 2 1 1 2),edge 9 (pair 2 1 1 3),edge 20 (pair 13 3 1),
          edge 25 (solo s),edge 36 (stack s 0),edge 36 (stack s 1),
          edge 37 (declareConstraints s 0),edge 37 (declareConstraints s 1),
          edge 37 (declareConstraints s 2),edge 37 (declareConstraints s 3),
          edge 42 (followup s false), edge 42 (followup s true),
          edge 44 (rollback s 1), edge 44 (rollback s 2), edge 44 (rollback s 3),
          edge 44 (rollback s 4), edge 44 (rollback s 5),edge 44 (rollback s 6),
          edge 47 (early s)] ++ (List.range 11).map (fun i => edge 48 {s with phase := 41, trial := 7+i})
  | 2 => [edge 10 (goneLeft s 3),edge 11 (goneRight s),
          edge 12 {goneLeft s 7 with eviction := 1}] ++ groupCommit s ++
        (if s.expected == 2 then [edge 17 {s with phase := 10, head := 1}] else []) ++
        [edge 19 (exchange s)] ++ (if s.expected == 2 then [edge 35 (consumed s)] else [])
  | 3 | 4 | 7 => [edge 13 {s with phase := 5}]
  | 5 => [edge 14 {s with phase := 6, high := s.high+1, leftLive := 1, rightLive := 1, rightView := 1}]
  | 6 => [edge 15 (goneLeft s 8)] ++ groupCommit s
  | 10 => groupCommit s
  | 13 => [edge 21 (goneLeft s 14)]
  | 14 => [edge 22 (dependency s),edge 23 {s with phase := 15, rightLive := 0, rightView := 0}]
  | 15 => if s.rightLive == 0 then [edge 24 {s with phase := 17, high := s.high+1, leftLive := 1}]
          else []
  | 18 | 23 =>
    (if s.phase == 18 then [edge 26 (stoppedBy s 1),edge 26 (stoppedBy s 2),
      edge 26 (stoppedBy s 3),edge 34 (neutral s),
      edge 41 {s with phase := 34, denial := 1},edge 41 {s with phase := 34, denial := 2},
      edge 41 {s with phase := 34, denial := 3}] else []) ++
    [edge 31 {s with phase := 24, callerLive := 0},edge 32 {s with phase := 25, parentLive := 0},
      edge 33 (decideSlot s)]
  | 19 => [edge 27 (restack s),edge 28 {s with phase := 21}]
  | 20 => [edge 28 {s with phase := 21}]
  | 21 => [edge 29 (reentry s true),edge 30 (reentry s false)]
  | 24 | 25 | 34 => [edge 33 (decideSlot s)]
  | 30 => [edge 38 (afterFix s),edge 51 (exitBeforeFix s),edge 52 (landAdmitted s)]
  | 44 => [edge 38 (afterFix s)]
  | 31 => [edge 53 (resumeAfterFix s)]
  | 46 => [edge 39 (repaired s true),edge 40 (repaired s false)]
  | 35 => if s.head == 0 && s.accepted == 1 then [edge 43 {s with phase := 36}] else []
  | 37 => [edge 45 {s with phase := 38}]
  | 38 => [edge 46 (rebuild s)]
  | 41 => [edge 49 (inspectEdit s)]
  | 42 => [edge 50 (replayEdit s)]
  | _ => []

def two := pair 2 1 1 2
def three := pair 2 1 1 3

theorem exits : moves three =
    [edge 10 (goneLeft three 3),edge 11 (goneRight three),
     edge 12 {goneLeft three 7 with eviction := 1},edge 19 (exchange three)] := rfl
theorem landing : edge 16 (land two) ∈ moves two ∧
    (land two).expected = (land two).withheld + 1 ∧
    (land two).sameId = 1 ∧ (land two).exact = 1 := by decide
theorem revocation : moves (goneLeft two 3) = [edge 13 (goneLeft two 5)] ∧
    (goneLeft two 3).approval = 1 ∧ (goneLeft two 3).rightLive = 1 ∧
    (goneLeft two 3).leftLive = 0 := by decide
theorem restart :
    moves (goneRight two) = [edge 13 {goneRight two with phase := 5}] ∧
    moves (goneLeft two 5) = [edge 14 (pair 6 2 1 2)] ∧
    edge 15 (goneLeft (pair 6 2 1 2) 8) ∈ moves (pair 6 2 1 2) := by decide
theorem advance :
    let a := {two with phase := 10, head := 1}
    edge 17 a ∈ moves two ∧ moves a = [edge 16 (land a)] ∧
    (land a).used = 1 ∧ a.high = two.high ∧ a.leftLive = 1 := by decide
theorem discrepancy :
    edge 19 (exchange two) ∈ moves two ∧
    (exchange two).leftFirst ≠ (exchange two).rightFirst ∧ (exchange two).accepted = 0 := by decide
theorem ancestor :
    let cut := goneLeft (pair 13 3 1) 14
    let later := pair 15 3 0
    edge 22 (dependency cut) ∈ moves cut ∧ (dependency cut).accepted = 0 ∧
    (dependency cut).leftFirst ≠ (dependency cut).rightFirst ∧
    edge 23 later ∈ moves cut ∧
    edge 24 {later with phase := 17, high := 4, leftLive := 1} ∈ moves later := by decide
theorem mirrored : (pair p n live k).rightView = (pair p n live k).rightLive := rfl

theorem independent (live : s.phase = 0) (queued : s.queued = 1) (lane : s.qualified = 1) :
    edge 0 {s with tip := 1-s.tip} ∈ moves s := by simp [moves,live,normal,lanes, queued, lane]

theorem observing (n : Nat) (blocked : n = 2 ∨ n = 3 ∨ n = 4) :
    let s := {start with qualified := n}
    edge 0 {s with tip := 1} ∉ moves s := by
  rcases blocked with rfl|rfl|rfl <;> decide

theorem ready (live : s.phase = 0) (q : s.queued = 1) (v : s.veto ≠ 1) (f : s.fails = 2) :
    edge 5 {s with queued := 0, blocked := 1} ∈ moves s := by simp [moves,live,normal,lanes, q, v, f]

def model : Model := ⟨initial, fun row => (decode row).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

theorem newControls :
    (neutral (solo {start with phase := 1})).accepted = 0 ∧
    (consumed two).accepted = 0 ∧
    (stack start 0).accepted = 0 ∧ (stack start 1).accepted = 0 := by decide

theorem restartStop :
    let a := solo {start with phase := 1}
    let b := {restack (stoppedBy a 3) with phase := 21}
    (reentry b true).accepted = 0 ∧ (reentry b true).high = 1 ∧
    (reentry b false).high = 2 ∧ (reentry b false).stopped = 0 := by decide

theorem credentials :
    let a := solo {start with phase := 1}
    (decideSlot a).accepted = 1 ∧
    (decideSlot {a with callerLive := 0}).accepted = 0 ∧
    (decideSlot {a with parentLive := 0}).accepted = 0 := by decide

theorem separateStop (choice : i ∈ [1,2,3]) (exited : Bool) :
    let entry := declareConstraints start i
    let a := afterFix (if exited then exitBeforeFix entry else entry)
    let resumed := resumeAfterFix a
    a.stopped = 0 ∧ a.constrained = 1 ∧ flags resumed = flags a ∧
    (repaired resumed true).accepted = 0 ∧ (repaired resumed true).high = 1 ∧
    (repaired resumed false).accepted = 1 ∧ (repaired resumed false).constrained = 0 ∧
    (landAdmitted entry).constrained = 0 := by
  simp at choice
  rcases choice with rfl|rfl|rfl <;> cases exited <;> decide

theorem plainReturn :
    let a := resumeAfterFix (afterFix (exitBeforeFix (declareConstraints start 0)))
    (repaired a true).accepted = 1 ∧ (repaired a true).high = 2 := by decide

theorem revocations :
    let a := solo start
    (decideSlot {a with denial := 1}).accepted = 0 ∧
    (decideSlot {a with denial := 2}).accepted = 0 ∧
    (decideSlot {a with denial := 3}).accepted = 0 := by decide

theorem siblingProtected :
    (followup start true).accepted = 0 ∧ (followup start false).accepted = 1 := by decide

theorem rollbackStable :
    let v := rebuild (rollback start 1)
    v.parentLive = 0 ∧ v.releaseLive = 0 ∧ v.archiveLive = 0 ∧ v.metadataLive = 0 := by decide

theorem steady (h : i ∈ [1,2,3,4,5,6]) :
    let v := rebuild (rollback start i)
    v.archiveLive = v.parentLive ∧ v.metadataLive = v.parentLive ∧ v.releaseLive = 0 := by
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

#print axioms separateStop
#print axioms plainReturn
#print axioms revocations
#print axioms siblingProtected
#print axioms rollbackStable
#print axioms noLostEviction
#print axioms reopenEdit
#print axioms steady
#print axioms newControls
#print axioms restartStop
#print axioms credentials

#print axioms roundtrip
#print axioms injective
#print axioms exits
#print axioms landing
#print axioms revocation
#print axioms advance
#print axioms discrepancy
#print axioms restart
#print axioms ancestor
#print axioms mirrored
#print axioms independent
#print axioms observing
#print axioms ready
#print axioms onState

end Wvn.ParallelMergeTrainGraph
