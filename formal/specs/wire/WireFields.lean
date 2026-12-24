import WireCbor
namespace Wvn.WireFields
open WireCbor

def idChar (singleSegment : Bool) (c : Char) :=
  c.isAlphanum || c = '.' || c = '_' || c = '-' || (!singleSegment && c = '/')

def cleanSlash : Bool → List Char → Bool
  | start, [] => !start
  | start, c::cs => if c = '/' then !start && cleanSlash true cs else cleanSlash false cs

def parts : List Char → List (List Char)
  | [] => [[]]
  | c::cs =>
    if c = '/' then [] :: parts cs
    else match parts cs with
      | [] => [[c]]
      | t :: ts => (c :: t) :: ts

def identifier (singleSegment : Bool) (s : String) : Bool :=
  decide (1 ≤ s.toUTF8.size ∧ s.toUTF8.size ≤ 128) &&
    s.toList.all (idChar singleSegment) && (singleSegment || cleanSlash true s.toList) &&
    (parts s.toList).all (fun t => decide (t ≠ ['.'] ∧ t ≠ ['.', '.']))

theorem idExact : identifier singleSegment s = true ↔
    1 ≤ s.toUTF8.size ∧ s.toUTF8.size ≤ 128 ∧ (∀ c ∈ s.toList, idChar singleSegment c = true) ∧
    (singleSegment = true ∨ cleanSlash true s.toList = true) ∧
    (∀ t ∈ parts s.toList, t ≠ ['.'] ∧ t ≠ ['.', '.']) := by
  simp [identifier,and_assoc]

def crockford (c : Char) := "0123456789ABCDEFGHJKMNPQRSTVWXYZ".toList.contains c

def ulid (s : String) := decide (s.toList.length = 26) && s.toList.all crockford

theorem fixedShape (ok : ulid s = true) :
    s.toList.length = 26 ∧ ∀ c ∈ s.toList, crockford c = true := by simpa [ulid] using ok

theorem slashShape (ok : identifier false s = true) : cleanSlash true s.toList = true := by
  simpa using (idExact.mp ok).2.2.2.1

theorem segmentOnly (ok : identifier true s = true) : '/' ∉ s.toList := by
  intro hit
  have yes := (idExact.mp ok).2.2.1 _ hit
  simp [idChar] at yes

theorem samples : identifier false "checks/unit" = true ∧
    identifier true "checks/unit" = false ∧ identifier false "x//y" = false ∧
    identifier false "/x" = false ∧ identifier false "y/" = false ∧
    identifier true "." = false ∧ identifier true ".." = false ∧
    identifier false "a/../b" = false ∧ identifier false "x/." = false ∧
    identifier false ".wvn/..." = true ∧
    ulid "0123456789ABCDEFGHJKMNPQRS" = true ∧
    ulid "0123456789ABCDEFGHJKMNPQRU" = false := by
  set_option maxRecDepth 8192 in decide

theorem noColon (ok : identifier r s = true) : ':' ∉ s.toList := by
  intro hit
  have yes := (idExact.mp ok).2.2.1 _ hit
  simp [idChar] at yes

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
    scopedName "x:../a" = false ∧ scopedName ".:a" = false ∧
    scopedName "policy:fast" = true ∧ scopedName "policy/fast" = true ∧
    scopedName "ns:check/sub" = true ∧ scopedName "ns/check:sub" = false ∧
    scopedName "ns::check" = false ∧ scopedName ":check" = false ∧ scopedName "ns:" = false := by
  set_option maxRecDepth 8192 in decide

#print axioms idExact
#print axioms fixedShape
#print axioms slashShape
#print axioms segmentOnly
#print axioms samples
#print axioms noColon
#print axioms splitNamespace
#print axioms consumerUnique
#print axioms scopedExact
#print axioms namespacePosition

end Wvn.WireFields
