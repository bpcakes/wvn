import CoreDerived
import ScopeListing
import LogSchemas
/- Structural records with fixed tuples in PS-WIRE-POL-02 and
   PS-WIRE-REL-01. Version and arity do not establish signatures,
   authorization, policy semantics or completeness of a bundle. -/
namespace Wvn.CompanionRecords
open SignedRecords RecordCbor
open WireCbor (Data)

def role := num 0 5
def duties := many 0 128 scopeId
def checkEntry := fields [digest,segment,bit,many 1 64 segment,many 1 64 digest,
  optional positive,optional u32]
def regenerator := fields [num 1 2,scopeId,many 1 64 (counted 1 512),optional bit]
def branch := fields [flag,flag,num 1 64,num 1 16,bit,many 1 6 role,flag,flag,
  duties,duties,many 0 32 scopeId]
def track := fields [many 1 32 slash,scopeId,duties,bit]
def consumer := fields [segment,slash,many 1 128 scopeId,bit]
def exportRule := fields [counted 1 512,bit]
def paths : Test
  | .array xs => decide (xs.length ≤ 64) &&
    (xs.mapM CoreDerived.pathBytes).any RepoPath.check
  | _ => false
def policy := fields [version,many 1 6 role,num 1 64,paths,paths,pairs scopeId checkEntry,
  pairs scopeId regenerator,pairs slash branch,pairs segment track,many 0 64 consumer,
  many 0 256 exportRule]
def irreversible := fields [segment,optional segment,num 0 4,slash]
def physicalKey := counted 1 65536
def deleteTarget := tagged [fields [segment,num 1 2,physicalKey,ulid],
  fields [positive,physicalKey],fields [segment,slash,physicalKey]]
def intentRecord := fields [version,deleteTarget,ulid,integer,integer]
def doneRecord := fields [version,deleteTarget,ulid,bit,integer]
def manifest := fields [version,ulid,optional segment,integer,num 1 (LogBounds.M-2),digest,
  integer,integer,integer,many 1 65536 digest]
def signedManifest := fields [embedded 4457472 manifest,digest,signature]
def metaPage := fields [version,u32,many 0 65536 packMeta,many 0 65536 (fields [segment,digest,integer]),
  many 0 65536 LogSchemas.retiredRef]
def bisect := fields [version,ulid,segment,slash,scopeId,digest,flag,many 2 65536 digest,
  many 2 65536 u32,many 2 65536 (optional flag),num 0 2,u32,u32,u32]
def regressed := tagged [fields [u32,digest,segment,flag],fields [u32,u32,many 2 65535 digest]]
def publishRequest := fields [version,segment,segment,digest,digest,digest,
  many 0 16 digest,many 1 16 digest,num 0 2,idempotency]
def submit := fields [version,ulid,publishRequest,caller]

def cases : List Test := [CoreTree.tree,CoreTree.entry,CoreRevision.revision,
  CoreRevision.change,CoreRevision.provenance,CoreRevision.page,ScopeListing.bundle,
  CoreDerived.skeleton,CoreDerived.dag,CoreDerived.fastlog,CoreDerived.blame,
  CoreDerived.trigram,CoreDerived.symbol,policy,irreversible,intentRecord,doneRecord,
  manifest,signedManifest,LogSchemas.release,LogSchemas.window,metaPage,CoreRevision.manifest,bisect,regressed,submit,
  CoreRevision.fileChangePage,CoreRevision.changes,deleteTarget,LogSchemas.retiredRef]

def probe (index : Nat) (raw : ByteArray) : Option Bool := do
  let validate ← cases[index]?
  return (decode raw).any validate

theorem checked (ok : probe k raw = some true) :
    ∃ check data, cases[k]? = some check ∧ decode raw = some data ∧ check data = true := by
  simp [probe,Option.bind_eq_some_iff] at ok
  obtain ⟨check,test,hit⟩ := ok
  cases parsed : decode raw with
  | none => simp [parsed] at hit
  | some data =>
    have valid : check data = true := by simpa [parsed] using hit
    exact ⟨check,data,test,rfl,valid⟩

theorem policyBounds (ok : policy (.array [v,.array owners,.nat q,a,b,c,d,e,f,g,h]) = true) :
    1 ≤ q ∧ q ≤ 64 ∧ 1 ≤ owners.length ∧ owners.length ≤ 6 := by
  simp only [policy,fields,tuple,many,num,Bool.and_eq_true,decide_eq_true_eq] at ok
  omega

theorem filterLimit (ok : manifest (.array [v,b,f,t,.nat n,tip,.nat packs,.nat tomb,.nat retired,.array pages]) = true) :
    1 ≤ n ∧ n ≤ LogBounds.M-2 ∧ packs < LogBounds.M ∧ tomb < LogBounds.M ∧
    retired < LogBounds.M ∧ 1 ≤ pages.length ∧ pages.length ≤ 65536 := by
  have pos : 0 < LogBounds.M := by decide
  simp only [manifest,fields,tuple,many,integer,num,Bool.and_eq_true,decide_eq_true_eq] at ok
  omega

theorem metaBounds (ok : metaPage (.array [v,k,.array packs,.array tomb,.array retired]) = true) :
    packs.length ≤ 65536 ∧ tomb.length ≤ 65536 ∧ retired.length ≤ 65536 := by
  simp only [metaPage,fields,tuple,many,Bool.and_eq_true,decide_eq_true_eq] at ok
  omega

theorem submitLength (h : submit x = true) :
    ∃ xs, x = .array xs ∧ xs.length = 4 := shape h

theorem requestLength (h : publishRequest x = true) :
    ∃ xs, x = .array xs ∧ xs.length = 10 := shape h

theorem typedPurge (h : doneRecord (.array [v,target',u,.nat outcome,atMs]) = true) :
    deleteTarget target' = true ∧ outcome ≤ 1 := by
  simp only [doneRecord,fields,tuple,bit,num,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.2.1,by omega⟩

#print axioms checked
#print axioms policyBounds
#print axioms filterLimit
#print axioms metaBounds
#print axioms submitLength
#print axioms requestLength
#print axioms typedPurge

end Wvn.CompanionRecords
