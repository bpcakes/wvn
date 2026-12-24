import ReceiptWire
/- sharded WIRE-CHK-02. Validate keys after decoding (including aliases and
   ancestor edits), preserving RFC 8949 ordering of map keys. Directory
   lists, unlike leaf keys, may contain both a parent and its descendants. -/
namespace Wvn.CheckWire
open WireCbor WireFields

def objectMap (valid : Data → Bool) : Data → Bool
  | .map xs => decide (xs.length ≤ 65536) && xs.all (valid ∘ Prod.snd) &&
    (xs.mapM (RevisionWire.path ∘ Prod.fst)).any fun ps => RepoPath.separate ps && RepoPath.spellings ps
  | _ => false

theorem paths (ok : objectMap valid (.map xs) = true) :
    (∀ row ∈ xs, valid row.2 = true) ∧
    ∃ ps, xs.mapM (RevisionWire.path ∘ Prod.fst) = some ps ∧ RepoPath.safeSet ps := by
  simp only [objectMap,Bool.and_eq_true,List.all_eq_true] at ok
  refine ⟨ok.1.2,?_⟩
  cases h : xs.mapM (RevisionWire.path ∘ Prod.fst) with
  | none => simp [h] at ok
  | some ps =>
    refine ⟨ps,rfl,?_⟩
    simpa [h,RepoPath.safeSet,RepoPath.separateExact,RepoPath.spellingExact] using ok.2

def entry : Data → Bool
  | .array [.nat 0,.array [b,.flag _,s]] => octets 32 b && sql s
  | .array [.nat 1,.array [.bytes bs]] => TreeWire.target bs
  | .array [.nat 2,.array [oid]] => octets 20 oid
  | _ => false

def segment : Data → Bool
  | .text t => RepoPath.segment t
  | _ => false

def directoryKey : Data → Option ByteArray
  | .array [dir,members] => do
    guard (many 0 65536 segment members = true)
    guard (RepoPath.check (← strings members) = true)
    match dir with
    | .null => return ByteArray.empty
    | .text p => do
      guard ((RevisionWire.path dir).isSome)
      return p.toUTF8
    | _ => none
  | _ => none

def manifest : Data → Bool
  | .array [.nat 1,.flag _,entries,.array dirs] =>
    objectMap entry entries && decide (dirs.length ≤ 65536) &&
      (dirs.mapM directoryKey).any (increasing id)
  | _ => false

theorem directories (ok : manifest (.array [.nat 1,.flag b,files,.array dirs]) = true) :
    objectMap entry files = true ∧ dirs.length ≤ 65536 ∧
    ∃ names, dirs.mapM directoryKey = some names ∧
      names.Pairwise (fun a b => a.toList < b.toList) := by
  cases h : dirs.mapM directoryKey with
  | none => simp [manifest,h] at ok
  | some ns =>
    simp [manifest,h] at ok
    exact ⟨ok.1.1,ok.1.2,ns,rfl,(increasingExact _ _).mp ok.2⟩

def driver : Data → Bool
  | .array [b,.flag _] => octets 32 b
  | _ => false

def argv := many 1 256 (text 1 4096)

def spec : Data → Bool
  | .array [.nat 1,k,cmd,.flag _,.flag _,.flag _,.flag _,drivers,rules,tests,retries] =>
    scopedId k && argv cmd && objectMap driver drivers && many 0 1024 (text 1 1024) rules &&
      opt u32 tests && num 0 8 retries
  | _ => false

def pureCheck (kind : Nat) : Data → Bool
  | .array [.nat 1,_,_,.flag strict,_,_,.flag safe,_,_,_,_] => decide (kind = 0) && strict && safe
  | _ => false

theorem skip (ok : pureCheck kind d = true) :
    kind = 0 ∧ ∃ k cmd diff git drivers rules tests retries,
      d = .array [.nat 1,k,cmd,.flag true,diff,git,.flag true,drivers,rules,tests,retries] := by
  fun_cases pureCheck kind d <;> simp [pureCheck] at ok ⊢
  simp_all

def fixture : Data → Bool
  | .array [id,digest] => segmentId id && octets 32 digest
  | _ => false

def environment : Data → Bool
  | .array [.nat 1,cmd,env,tools,sandbox,fixtures] =>
    argv cmd && ReceiptWire.pairs 65536 (text 1 256) (text 0 4096) env &&
    octets 32 tools && octets 32 sandbox && many 0 64 fixture fixtures
  | _ => false

def committed (f : Data → Bool) (domain : Domain) (raw : ByteArray) : Option ByteArray := do
  guard (f (← ProtocolCbor.read raw) = true)
  return preimage domain raw

theorem checked (ok : committed f d raw = some x) :
    x = preimage d raw ∧ ∃ v, ProtocolCbor.Canonical raw v ∧ f v = true := by
  simp [committed,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨v,read,valid,rfl⟩ := ok
  exact ⟨rfl,v,ProtocolCbor.exact.mp read,valid⟩

#print axioms paths
#print axioms directories
#print axioms skip
#print axioms checked
end Wvn.CheckWire
