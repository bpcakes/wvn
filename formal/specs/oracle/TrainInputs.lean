import LandingCut
import QueueDependencies
import ReleaseHistory
import PolicyBisect
import OracleArgs
/- Compact event projections for differential testing. Natural symbols
   identify previously validated keys, members, names and signatures. -/
namespace Wvn.TrainInputs
open OracleCbor OracleArgs

def key : Value → Option CheckDecision.Key
  | .array [.nat repo,.nat uuid,.nat spec,.nat platform,.flag tier] =>
    some ⟨repo,uuid,spec,platform,tier⟩
  | _ => none

def check : Value → Option CheckDecision.Policy
  | .array [k,.flag strict,.flag narrow,.flag diff,minimum,age,variants,envs] =>
    return ⟨← key k,strict,narrow,diff,← count minimum,← count age,← numbers variants,← numbers envs⟩
  | _ => none

def context : Value → Option CheckDecision.Snapshot
  | .array [.nat tree,.nat base,.nat now,.nat digest,.nat earlier,.nat gen,enrolled,tainted,live] =>
    return ⟨tree,base,now,digest,earlier,gen,← numbers enrolled,← numbers tainted,← vector key live⟩
  | _ => none

def receipt : Value → Option CheckDecision.Row
  | .array [k,.flag verified,.nat exit,.flag clean,.flag full,.nat tests,.nat signer,.nat variant,
      .flag strict,.nat digest,base,.nat gen,.nat env,.nat settled,.nat root] =>
    return ⟨← key k,verified,exit,clean,full,tests,signer,variant,strict,digest,
      ← count base,gen,env,settled,root⟩
  | _ => none

def origin : Value → Option AttemptChain.Origin
  | .array [.nat r,.nat k,.nat j,.nat a,.nat u,.nat s,.nat h,.nat e] =>
    some ⟨r,k,j,a,u,s,h,e⟩
  | _ => none

def event : Value → Option AttemptChain.Event
  | .array [.nat 0,o] => return .dispatch (← origin o)
  | .array [.nat 1,o] => return .deliver (← origin o)
  | .array [.nat 2,o,.flag signed,.flag durable] =>
    return .close (← origin o) (.neverStarted signed durable)
  | .array [.nat 3,o,.flag signed,.flag clean,.nat terminal] =>
    do
      guard (terminal ≤ 2)
      return .close (← origin o) (.settled signed clean terminal)
  | .array [.nat 4,o,.flag key,.flag runner,.flag stopped] =>
    return .close (← origin o) (.revoked key runner stopped)
  | .array [.nat 5] => some .failover
  | _ => none

def target : Value → Option QueuePeriod.Target
  | .array [.nat r,.nat b,.nat c,.nat q,.nat v,.nat t,.nat k,.nat p,.nat d,base,.nat a] =>
    return ⟨r,b,c,q,v,t,k,p,d,← count base,a⟩
  | _ => none

def failure : Value → Option QueuePeriod.Failure
  | .array [t,.nat id,.flag det,.flag good,.flag complete] =>
    return ⟨← target t,id,det,good,complete⟩
  | _ => none

def item : Value → Option BranchCommit.Item
  | .array [.nat rev,p,.nat tree,.flag last] => return ⟨rev,← count p,tree,last⟩
  | _ => none

def window : Value → Option BranchCommit.Window
  | .array [.nat r,.nat b,prior,items,.nat rev,.nat tree] =>
    return ⟨(r,b),← count prior,← vector item items,rev,tree⟩
  | _ => none

def tip : Value → Option (BranchCommit.Branch × Nat)
  | .array [.nat r,.nat b,.nat rev] => some ((r,b),rev)
  | _ => none

def member : Value → Option RedactionClosure.Member
  | .array [.nat id,.nat kind] => some ⟨id,kind⟩
  | _ => none

def row : Value → Option RedactionClosure.Row
  | .array [.nat pack,m,ds] => return ⟨pack,← member m,← vector member ds⟩
  | _ => none

def evidence : Value → Option IndexedCheck.Evidence
  | .array [.nat s,.nat r,result,artifacts] =>
    return ⟨s,r,← receipt result,← vector member artifacts⟩
  | _ => none

theorem skip : event (.array [.nat 5]) = some .failover := rfl
theorem fieldCount (v : List Value) (ok : target (.array v) = some x) :
    v.length = 11 := by
  unfold target at ok
  split at ok
  · rename_i eq
    cases eq
    rfl
  · contradiction

#print axioms skip
#print axioms fieldCount

end Wvn.TrainInputs
