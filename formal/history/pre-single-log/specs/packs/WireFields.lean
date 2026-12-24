import ProtocolCbor
import JournalFrame
/- sharded CORE-03/04. Keep SegmentId, SlashId and FixedUlid distinct by type
   of field. Their sets of accepted strings overlap. String-only cuts and
   variable-width install names below are rejected design controls. -/
namespace Wvn.WireFields
open JournalFrame WireCbor

def idChar (singleSegment : Bool) (c : Char) :=
  c.isAlphanum || c = '.' || c = '_' || c = '-' || (!singleSegment && c = '/')

def cleanSlash : Bool → List Char → Bool
  | start, [] => !start
  | start, c::cs => if c = '/' then !start && cleanSlash true cs else cleanSlash false cs

def identifier (singleSegment : Bool) (s : String) : Bool :=
  decide (1 ≤ s.toUTF8.size ∧ s.toUTF8.size ≤ 128) &&
    s.toList.all (idChar singleSegment) && (singleSegment || cleanSlash true s.toList)

theorem idExact : identifier singleSegment s = true ↔
    1 ≤ s.toUTF8.size ∧ s.toUTF8.size ≤ 128 ∧ (∀ c ∈ s.toList, idChar singleSegment c = true) ∧
    (singleSegment = true ∨ cleanSlash true s.toList = true) := by
  simp [identifier,and_assoc]

def crockford (c : Char) := "0123456789ABCDEFGHJKMNPQRSTVWXYZ".toList.contains c

def ulid (s : String) := decide (s.toList.length = 26) && s.toList.all crockford

theorem fixedShape (ok : ulid s = true) :
    s.toList.length = 26 ∧ ∀ c ∈ s.toList, crockford c = true := by simpa [ulid] using ok

theorem slashShape (ok : identifier false s = true) : cleanSlash true s.toList = true := by
  simpa using (idExact.mp ok).2.2.2

theorem segmentOnly (ok : identifier true s = true) : '/' ∉ s.toList := by
  intro hit
  have yes := (idExact.mp ok).2.2.1 _ hit
  simp [idChar] at yes

theorem samples : identifier false "checks/unit" = true ∧
    identifier true "checks/unit" = false ∧ identifier false "x//y" = false ∧
    identifier false "/x" = false ∧ identifier false "y/" = false ∧
    identifier true "." = true ∧ identifier true ".." = true ∧
    ulid "0123456789ABCDEFGHJKMNPQRS" = true ∧
    ulid "0123456789ABCDEFGHJKMNPQRU" = false := by
  set_option maxRecDepth 8192 in decide

theorem noColon (ok : identifier r s = true) : ':' ∉ s.toList := by
  intro hit
  have yes := (idExact.mp ok).2.2.1 _ hit
  simp [idChar] at yes

def shardName (repo : String) := "repo:" ++ repo

theorem shardRejected (r : String) : identifier false (shardName r) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  apply noColon ok
  simp [shardName]

def cutNames (repos names : List String) : Prop :=
  (∀ k ∈ names, identifier false k = true) ∧ "control" ∈ names ∧
  ∀ r ∈ repos, shardName r ∈ names

theorem sealImpossible (hit : r ∈ repos) : ¬cutNames repos names := by
  intro h
  have ok := h.1 _ (h.2.2 _ hit)
  rw [shardRejected] at ok
  contradiction

theorem controlAlone : cutNames [] ["control"] := by
  simp [cutNames]
  decide

-- A ScopedId is a SlashId with at most one optional namespace before
-- the first slash. Never replace the namespace separator by a slash.
def splitName : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | c::cs =>
    if c = ':' then ([], some cs)
    else let rest := splitName cs; (c::rest.1, rest.2)

theorem splitNamespace (clean : ':' ∉ a) :
    splitName (a ++ ':' :: b) = (a, some b) := by
  induction a with
  | nil => simp [splitName]
  | cons c cs ih =>
    simp at clean
    simp [splitName,Ne.symm clean.1,ih clean.2]

theorem consumerUnique {b d : String} (ok : identifier true a = true) (other : identifier true c = true)
    (same : a.toList ++ ':' :: b.toList = c.toList ++ ':' :: d.toList) :
    a = c ∧ b = d := by
  have eq := congrArg splitName same
  rw [splitNamespace (noColon ok),splitNamespace (noColon other)] at eq
  cases a; cases b; cases c; cases d
  simpa using eq

def scopedName (s : String) : Bool :=
  decide (s.toUTF8.size ≤ 128) && match splitName s.toList with
  | (_,none) => identifier false s
  | (area,some name) => identifier true (.mk area) && identifier false (.mk name)

def scopedId : Data → Bool
  | .text s => scopedName s
  | _ => false

theorem scopedExact : scopedName s = true ↔ s.toUTF8.size ≤ 128 ∧
    (match splitName s.toList with
     | (_,none) => identifier false s = true
     | (area,some name) => identifier true (.mk area) = true ∧ identifier false (.mk name) = true) := by
  unfold scopedName
  rcases splitName s.toList with ⟨_,_|_⟩ <;> simp

theorem namespacePosition :
    scopedName "policy:fast" = true ∧ scopedName "policy/fast" = true ∧
    scopedName "ns:check/sub" = true ∧ scopedName "ns/check:sub" = false ∧
    scopedName "ns::check" = false ∧ scopedName ":check" = false ∧ scopedName "ns:" = false := by
  set_option maxRecDepth 8192 in decide

def policyChecks := ["policy:fast","web:typecheck","rust:acme-db","rust:acme-compile",
                     "smoke:hosted-profiles","smoke:prod-health"]

theorem policyExamples : policyChecks.all (fun c => scopedName c && !identifier false c) = true := by
  set_option maxRecDepth 8192 in decide

def rewriteName (s : String) := s.toList.map (fun c => if c = ':' then '/' else c)

theorem ambiguousRewrite :
    "policy:fast" ≠ "policy/fast" ∧ identifier false "policy/fast" = true ∧
    rewriteName "policy:fast" = rewriteName "policy/fast" := by decide

def repositoryRoles := ["role:global_admin","role:repo_admin","role:lead","role:human",
                        "role:policy_owner","role:release_owner"]

theorem roleNames : repositoryRoles.length = 6 ∧ repositoryRoles.Nodup := by decide

theorem roleBijection (inRange : n < 6) :
    repositoryRoles[n]?.map (fun text => repositoryRoles.idxOf text) = some n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | _+6 => omega

theorem literalRoles : repositoryRoles.all (fun r => !identifier false r) = true := by decide

def holdKey (install backup : String) :=
  "authority/restore-holds/" ++ install ++ "-" ++ backup ++ ".cbor"

theorem ambiguousHold : identifier false "a-b" = true ∧ identifier false "c" = true ∧
    identifier false "a" = true ∧ identifier false "b-c" = true ∧
    ("a-b","c") ≠ ("a","b-c") ∧ holdKey "a-b" "c" = holdKey "a" "b-c" := by decide

def bounded (n : Nat) := decide (n < maxSQL)
def positive (n : Nat) := decide (1 ≤ n ∧ n < maxSQL)

def num (lo hi : Nat) : Data → Bool
  | .nat n => decide (lo ≤ n ∧ n ≤ hi)
  | _ => false

def sql := num 0 (maxSQL-1)
def pos := num 1 (maxSQL-1)
def u32 := num 0 (2^32-1)

theorem sqlExact : sql (.nat n) = true ↔ n < maxSQL := by
  simp [sql,num,maxSQL]
  omega

theorem posExact : pos (.nat n) = true ↔ 1 ≤ n ∧ n < maxSQL := by
  simp [pos,num,maxSQL]
  omega

def text (lo hi : Nat) : Data → Bool
  | .text s => decide (lo ≤ s.toUTF8.size ∧ s.toUTF8.size ≤ hi)
  | _ => false

def slashId : Data → Bool
  | .text s => identifier false s
  | _ => false

def fixed : Data → Bool
  | .text s => ulid s
  | _ => false

def segmentId : Data → Bool
  | .text s => identifier true s
  | _ => false

abbrev repoId := segmentId

def octets (n : Nat) : Data → Bool
  | .bytes bs => decide (bs.size = n)
  | _ => false

def opt (check : Data → Bool) : Data → Bool
  | .null => true
  | x => check x

def many (lo hi : Nat) (check : Data → Bool) : Data → Bool
  | .array xs => decide (lo ≤ xs.length ∧ xs.length ≤ hi) && xs.all check
  | _ => false

def strings (v : Data) : Option (List ByteArray) := do
  let .array xs := v | none
  xs.mapM fun x => do
    let .text s := x | none
    return s.toUTF8

def sorted (max : Nat) (check : Data → Bool) (xs : Data) : Bool :=
  many 0 max check xs && (strings xs).any (increasing id)

theorem sortedExact (ok : sorted cap check (.array xs) = true) :
    xs.length ≤ cap ∧ (∀ x ∈ xs, check x = true) ∧
    ∃ ys, strings (.array xs) = some ys ∧ ys.Pairwise (fun a b => a.toList < b.toList) := by
  simp [sorted,many] at ok
  obtain ⟨⟨within,valid⟩,ordered⟩ := ok
  refine ⟨within,valid,?_⟩
  cases h : strings (.array xs) with
  | none => simp [h] at ordered
  | some items =>
    exact ⟨items,rfl,(increasingExact id _).mp (by simpa [h] using ordered)⟩

#print axioms idExact
#print axioms fixedShape
#print axioms slashShape
#print axioms segmentOnly
#print axioms samples
#print axioms noColon
#print axioms shardRejected
#print axioms sealImpossible
#print axioms controlAlone
#print axioms splitNamespace
#print axioms consumerUnique
#print axioms scopedExact
#print axioms namespacePosition
#print axioms policyExamples
#print axioms ambiguousRewrite
#print axioms roleNames
#print axioms roleBijection
#print axioms literalRoles
#print axioms ambiguousHold
#print axioms sqlExact
#print axioms posExact
#print axioms sortedExact
end Wvn.WireFields
