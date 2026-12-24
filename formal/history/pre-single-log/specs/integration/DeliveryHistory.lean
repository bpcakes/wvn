import PrefixExample
import RecoverWire
import OperatorWire
/- sharded WIRE-VEC-03. Check necessary history predicates independently.
   Even a pair of well-formed hash chains cannot license an unenrolled
   approver or two mutually exclusive terminal reports. -/
namespace Wvn.DeliveryHistory
open WireCbor WireSettlement PrefixExample

def entries : Data → List Data
  | .array [_,_,_,_,_,_,.array es] => es
  | _ => []

def supplied : Data → List (String × String)
  | .array [.nat 0,.array [.text root,_,_,_,_]] => [(root,root)]
  | .array [.nat 2,.array [.text a,_,.text root,_,_,_,_]] => [(a,root)]
  | _ => []

def eligible (roots : List (String × String)) : Data → Bool
  | .array [_,_,.text a,.text sponsor,_,_,_,_,_,_] =>
    decide ((a,sponsor) ∈ roots ∧ (sponsor,sponsor) ∈ roots)
  | _ => false

def approved (roots : List (String × String)) : Data → Bool
  | .array [.nat 2,.array [_,_,_,_,_,_,.array window,_,_,_,_]] => window.all (eligible roots)
  | _ => true

def principals (control : List Data) := (control.flatMap entries).flatMap supplied

def approvers (control repo : List Data) :=
  (repo.flatMap entries).all (approved (principals control))

theorem historical (ok : approvers cs rs = true)
    (land : Data.array [.nat 2,.array [l,b,a,s,t,tip,.array window,pins,pol,retract,dep]]
      ∈ rs.flatMap entries)
    (item : Data.array [c,v,.text who,.text sponsor,time,rev,base,tree,git,last] ∈ window) :
    (who,sponsor) ∈ principals cs ∧ (sponsor,sponsor) ∈ principals cs := by
  have valid := List.all_eq_true.mp ok _ land
  simp only [approved,List.all_eq_true] at valid
  exact of_decide_eq_true (valid _ item)

theorem enrolled (has : (a,s) ∈ principals cs) :
    ∃ frame ∈ cs, ∃ e ∈ entries frame, (a,s) ∈ supplied e := by
  obtain ⟨entry,hit,yes⟩ := List.mem_flatMap.mp has
  obtain ⟨frame,member,inside⟩ := List.mem_flatMap.mp hit
  exact ⟨frame,member,entry,inside,yes⟩

def audit (d : Digest) (repo : String) (cs rs : List ByteArray) : Option (List Bool) := do
  let control ← cs.mapM narrow
  let rows ← rs.mapM narrow
  return [check d none 0 none cs,check d (some repo) 0 none rs,approvers control rows]

theorem linked (yes : audit d repo cs rs = some [true,true,ok]) :
    Chain d none 0 none cs ∧ Chain d (some repo) 0 none rs := by
  simp [audit,Option.bind_eq_some_iff] at yes
  obtain ⟨_,_,_,_,c,r,_⟩ := yes
  exact ⟨contiguous.mp c,contiguous.mp r⟩

def sameAttempt (f reportBytes : ByteArray) : Option Bool := do
  let r ← parse f
  let .array [.nat 1,j,t,status] ← ProtocolCbor.read reportBytes | none
  let o ← origin j
  guard (o.valid = true ∧ WireFields.sql t = true ∧ RecoverWire.payload status = some .never)
  return decide (RecoverWire.key r.origin = RecoverWire.key o)

theorem noOrder (same : RecoverWire.key a = RecoverWire.key b)
    (s : RecoverWire.Ledger) (es : List RecoverWire.Event) :
    (s (RecoverWire.key a) = some (.settled 1 exit clean) →
      es.foldl RecoverWire.step s (RecoverWire.key b) ≠ some .never) ∧
    (s (RecoverWire.key b) = some .never →
      es.foldl RecoverWire.step s (RecoverWire.key a) ≠ some (.settled 1 exit clean)) :=
  ⟨fun h => RecoverWire.incompatible h es same.symm,fun h => RecoverWire.reverseOrder h es same⟩

#print axioms historical
#print axioms enrolled
#print axioms linked
#print axioms noOrder
end Wvn.DeliveryHistory
