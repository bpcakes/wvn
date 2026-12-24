import SearchDecision
import PolicyWire
/- sharded WIRE-REL-02. Keep batch positions separate from original Revision
   indices. Validate the output event against the exact surviving slice.
   The owner lookup and the policy-change bit need the landed lineage. -/
namespace Wvn.RegressionWire
open WireCbor WireFields SearchDecision Regression

structure Session where
  id : String
  repo : String
  branch : String
  check : String
  policy : ByteArray
  changed : Bool
  revisions : List ByteArray
  history : History
  phase : Nat
  lo : Nat
  hi : Nat
  probes : Nat

def observation : Data → Option (Option Bool)
  | .null => some none
  | .flag b => some (some b)
  | _ => none

def parse (limit : Nat) : Data → Option Session
  | .array [.nat 1,.text id,.text repo,.text branch,.text check,.bytes policy,.flag changed,
      revs,ix,values,.nat phase,.nat lo,.nat hi,.nat probes] => do
    let rs ← PolicyWire.listOf PolicyWire.digest revs
    let tips ← PolicyWire.listOf PolicyWire.integer ix
    let obs ← PolicyWire.listOf observation values
    let h : History := ⟨obs,tips,limit⟩
    guard (ulid id && identifier true repo && identifier false branch && scopedName check && valid h)
    guard (2 ≤ rs.length ∧ rs.length ≤ 65536 ∧ obs.length = rs.length ∧
      2 ≤ tips.length ∧ tips.length ≤ 65536 ∧ phase ≤ 2 ∧ lo < hi ∧ hi < rs.length ∧
      probes < 2^32 ∧ rs.getLast? = some policy)
    return ⟨id,repo,branch,check,policy,changed,rs,h,phase,lo,hi,probes⟩
  | _ => none

theorem input (ok : parse cap x = some s) :
    valid s.history = true ∧ s.history.maxBatch = cap ∧ s.history.results.length = s.revisions.length ∧
    2 ≤ s.revisions.length ∧ s.revisions.length ≤ 65536 ∧ s.revisions.getLast? = some s.policy ∧
    s.lo < s.hi ∧ s.hi < s.revisions.length := by
  fun_cases parse cap x
  · simp [parse,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,yes⟩,⟨minRev,maxRev,len,_,_,_,lt,hi,_,last⟩,rfl⟩ := ok
    exact ⟨yes,rfl,len,minRev,maxRev,last,lt,hi⟩
  · simp_all [parse]

def finalBracket (s : Session) :=
  decide (s.phase = 2 ∧ (s.lo,s.hi) = bracket s.history) && valid s.history

theorem determinateEnds (yes : finalBracket s = true) :
    Interval (obs s.history) s.lo s.hi := by
  simp only [finalBracket,Bool.and_eq_true,decide_eq_true_eq] at yes
  have iv := actual yes.2
  rw [← yes.1.2] at iv
  exact iv

def authorization (s : Session) (policyAuto : Bool) :=
  if finalBracket s then autoRevert (policyAuto && !s.changed) (report s.lo s.hi)
  else none

theorem guarded (ok : authorization s enabled = some j) :
    enabled = true ∧ s.changed = false ∧ j = s.hi ∧ s.hi = s.lo+1 ∧ SafeBoundary (obs s.history) s.lo := by
  unfold authorization at ok
  split at ok
  · rename_i h
    obtain ⟨flags,rest⟩ := adjacentOnly (determinateEnds h) ok
    simpa [and_assoc] using And.intro flags rest
  · contradiction

theorem ambiguous (yes : finalBracket s = true) (gap : s.hi ≠ s.lo+1) :
    s.lo+1 < s.hi ∧ authorization s enabled = none := by
  obtain ⟨lt,_,no⟩ := uncertainRange (determinateEnds yes) gap (enabled && !s.changed)
  exact ⟨lt,by simp [authorization,yes,no]⟩

def candidates (s : Session) := (s.revisions.drop (s.lo+1)).take (s.hi-s.lo)

theorem sliceLength {s : Session} (h : s.hi < s.revisions.length) (lt : s.lo < s.hi) :
    (candidates s).length = s.hi - s.lo := by
  simp [candidates]
  omega

def event (lookup : ByteArray → Option String) (s : Session) (enabled : Bool) : Option Data := do
  guard (finalBracket s = true ∧ s.hi < s.revisions.length)
  if s.hi = s.lo+1 then
    let rev ← s.revisions[s.hi]?
    let owner ← lookup rev
    guard (identifier true owner = true)
    return .array [.nat 0,.array [.nat s.hi,.bytes rev,.text owner,.flag (enabled && !s.changed)]]
  else
    return .array [.nat 1,.array [.nat (s.lo+1),.nat s.hi,.array ((candidates s).map Data.bytes)]]

theorem exactName (ok : event lookup s auto = some (.array [.nat 0,.array
    [.nat j,.bytes v,.text c,.flag true]])) :
    authorization s auto = some j ∧ s.revisions[j]? = some v ∧ lookup v = some c := by
  simp [event,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨final,_⟩,ans⟩ := ok
  split at ans
  · rename_i adjacent
    simp [Option.bind_eq_some_iff] at ans
    obtain ⟨a,hit,b,id,_,rfl,rfl,rfl,yes,no⟩ := ans
    exact ⟨by simp [authorization,final,yes,no,report,adjacent,autoRevert],hit,id⟩
  · simp at ans

#print axioms input
#print axioms determinateEnds
#print axioms guarded
#print axioms ambiguous
#print axioms sliceLength
#print axioms exactName
end Wvn.RegressionWire
