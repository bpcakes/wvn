import RecordCbor
import RepoPath

/- Structural records from PS-WIRE-TOK-01, PS-WIRE-CHK-01..03 and
   PS-WIRE-POL-01. Decoding the signed byte string is distinct from
   verifying its signature or matching its signer to an enrolled key. -/
namespace Wvn.SignedRecords
open WireCbor (Data)
open RecordCbor
abbrev Test := Data → Bool

def fields (fs : List Test) : Test
  | .array xs => tuple fs xs
  | _ => false

def tagged (fs : List Test) : Test
  | .array [.nat i,x] => (fs[i]?).any (· x)
  | _ => false

def bytes (lo hi : Nat) : Test
  | .bytes s => decide (lo ≤ s.size ∧ s.size ≤ hi)
  | _ => false

def embedded (limit : Nat) (test : Test) : Test
  | .bytes bs => decide (0 < bs.size ∧ bs.size ≤ limit) && (decode bs).any test
  | _ => false

def pairs (k v : Test) : Test
  | .map xs => xs.all fun (a,b) => k a && v b
  | _ => false

def flag : Test
  | .flag _ => true
  | _ => false

def path : Test
  | .text s => (RepoPath.normalized s.toUTF8).isSome
  | _ => false

def stringBytes : Data → Option ByteArray
  | .text t => some t.toUTF8
  | _ => none

def rule : Test
  | .array [.null] => true
  | .array xs => decide (xs.length ≤ 256) && (xs.mapM stringBytes).any RepoPath.check
  | _ => false

def encodedKey (x : Data) := (JournalCbor.encodeAt 32 x).map ByteArray.toList

def sortedRepos : Test
  | .array xs => many 1 64 digest (.array xs) && (xs.mapM encodedKey).any
    (fun rs => decide (rs.Pairwise fun x y => x < y))
  | _ => false

def timePair (strict : Bool) : Test
  | .array xs =>
    match xs.reverse with
    | .nat finish :: .nat start :: _ => if strict then decide (start < finish) else decide (start ≤ finish)
    | _ => false
  | _ => false

def yes : Test
  | .flag true => true
  | _ => false

theorem ruleSet (h : rule (.array xs) = true) :
    xs = [.null] ∨ ∃ bs ps, xs.mapM stringBytes = some bs ∧
      (bs.Pairwise fun x y => x.toList < y.toList) ∧ bs.mapM RepoPath.normalized = some ps ∧
      RepoPath.safeSet ps := by
  unfold rule at h
  split at h <;> try contradiction
  · exact .inl (by grind)
  · simp only [Bool.and_eq_true,Option.any_eq_true] at h
    obtain ⟨_,bs,hm,ok⟩ := h
    obtain ⟨ordered,ps,read,safe⟩ := RepoPath.accepted ok
    exact .inr ⟨bs,ps,by grind,ordered,read,safe⟩

theorem strictRepos (h : sortedRepos (.array xs) = true) :
    ∃ values, xs.mapM encodedKey = some values ∧
      values.Pairwise (fun a b => a < b) := by
  simp only [sortedRepos,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at h
  exact h.2

theorem neverStarted : yes (.flag stopped) = true ↔ stopped = true := by
  cases stopped <;> decide

def version := num 1 1
def bit := num 0 1
def u32 := num 0 4294967295
def identifier := bytes 16 16
def scopeId := WireFields.scopedId
def maybe := optional digest
def publicPair := fields [digest,verifyingKey]
def packMeta := fields [counted 1 65536,segment,digest,digest,num 1 2,num 1 3,integer,num 1 262144,integer,integer]
def pins := many 1 512 packMeta
def origin := fields [segment,num 0 3,scopeId,positive,segment,digest,digest,positive]
def target := fields [segment,slash,segment,positive,digest,digest,scopeId,digest,digest,maybe,positive]
def claimsShape := fields [version,identifier,many 0 8 identifier,digest,optional publicPair,segment,bit,segment,
  optional segment,segment,sortedRepos,num 0 2047,integer,integer]
def distinctIds : Test
  | .array (_ :: .bytes me :: .array older :: _) =>
      (older.mapM fun (v : Data) => match v with
        | .bytes s => some s
        | _ => none).any (fun ids => decide (me::ids).Nodup)
  | _ => false

def claims (x : Data) := claimsShape x && (timePair true x && distinctIds x)
def token := fields [embedded 16384 claims,signature]
def chain := many 1 9 token
def openings := many 1 9 (fields [rule,rule])
def caller := tagged [fields [digest,signature],fields [chain,openings,signature],fields []]
def approval := fields [version,segment,segment,slash,digest,digest,maybe,segment,segment,bit,segment,positive]
def signedApproval := fields [embedded 8192 approval,tagged [digest,fields [chain,openings]],signature]

def provenance := fields [segment,bit,segment,optional segment,optional segment,segment,optional segment,optional slash]

def artifactMeta := pairs segment (counted 0 4096)
def artifact := tagged [fields [digest,digest,flag,integer,segment,artifactMeta],
  fields [counted 1 4096,digest,segment,artifactMeta]]
def upstream := maybe

def receiptShape := fields [version,segment,digest,scopeId,digest,bit,segment,segment,digest,digest,maybe,flag,
  integer,digest,num 0 0,yes,yes,u32,pairs path artifact,maybe,integer,integer,upstream]
def receipt (x : Data) := receiptShape x && (match x with
  | .array xs => timePair false (.array xs.dropLast)
  | _ => false)
def signedReceipt := fields [embedded 262144 receipt,signature]

def failurePayload := fields [version,digest,maybe,digest,digest,optional target,num 1 4294967295,flag,flag,
  bit,maybe,maybe]
def leaseInputs := fields [digest,maybe,digest,digest,digest,flag,integer,optional target,maybe,upstream]
def tombstone := fields [version,integer,yes]
def settlement := fields [version,origin,leaseInputs,
  tagged [signedReceipt,failurePayload,fields [version,flag,counted 0 4096],tombstone]]

theorem loggedTombstone (ok : settlement (.array [v,o,inputs,.array [.nat 3,.array [k,t,b]]]) = true) :
    b = .flag true := by
  have h : tombstone (.array [k,t,b]) = true := by
    simp only [settlement,fields,tuple,Bool.and_eq_true] at ok
    exact ok.2.2.2.1
  cases b <;> simp [tombstone,fields,tuple,yes] at h ⊢
  exact neverStarted.mp h.2.2
def signedSettlement := fields [embedded 524288 settlement,signature]
def recovery := fields [version,origin,integer,tagged [fields [],fields [yes],fields [num 0 2,u32,flag]]]
def signedRecovery := fields [embedded 8192 recovery,signature]

def salt := bytes 32 32
def saltedText := fields [version,salt,counted 0 65536]
-- A SaltedBytesBlob may span 16,384 chunks of at most 4 MiB each.
def saltedBytes := fields [version,salt,bytes 0 68719476736]
def prose := fields [version,salt,counted 1 16384,many 0 128 (counted 1 4096),
  many 0 64 (fields [counted 1 512,counted 1 4096,counted 1 8192]),
  many 0 64 (counted 1 4096)]
def intent := fields [version,digest,many 0 64 (fields [segment,slash]),maybe]

theorem proseLinked (ok : intent (.array [v,proseId,tasks,trace]) = true) :
    digest proseId = true ∧ many 0 64 (fields [segment,slash]) tasks = true ∧ maybe trace = true := by
  simp only [intent,fields,tuple,Bool.and_eq_true] at ok
  exact ⟨ok.2.1,ok.2.2.1,ok.2.2.2.1⟩

theorem leaseRequired (ok : settlement (.array [v,o,inputs,outcome]) = true) :
    origin o = true ∧ leaseInputs inputs = true := by
  simp only [settlement,fields,tuple,Bool.and_eq_true] at ok
  exact ⟨ok.2.1,ok.2.2.1⟩
-- Driver Blobs, FileChanges and Scope entries have the same key law.
-- CBOR order is checked by the byte decoder. Semantic RepoPath order
-- and per-directory spelling are checked on all paths together.
def mapRow (test : Test) : Data × Data → Option ByteArray
  | (.text p,x) => if test x then some p.toUTF8 else none
  | _ => none

def rawKeys (keys : List ByteArray) :=
  keys.mergeSort (fun a b => decide (a.toList ≤ b.toList))

def pathMap (test : Test) : Test
  | .map entries => (entries.mapM (mapRow test)).any fun keys => RepoPath.check (rawKeys keys)
  | _ => false

theorem acceptedMap (ok : pathMap test (.map entries) = true) :
    ∃ keys ps, entries.mapM (mapRow test) = some keys ∧
      (rawKeys keys).Pairwise (fun a b => a.toList < b.toList) ∧
      (rawKeys keys).mapM RepoPath.normalized = some ps ∧ RepoPath.safeSet ps ∧
      (rawKeys keys).Perm keys := by
  simp only [pathMap,Option.any_eq_true] at ok
  obtain ⟨keys,h,legal⟩ := ok
  obtain ⟨ord,ps,read,safe⟩ := RepoPath.accepted legal
  exact ⟨keys,ps,h,ord,read,safe,List.mergeSort_perm _ _⟩

def driver := fields [digest,flag]

def spec := fields [version,scopeId,many 1 256 (counted 1 4096),flag,flag,flag,flag,
  pathMap driver,many 0 1024 (counted 1 1024),optional u32,num 0 8]
theorem drivers (ok : spec (.array [v,k,a,s,r,g,h,files,globs,n,f]) = true) :
    pathMap driver files = true := by
  simp only [spec,fields,tuple,Bool.and_eq_true] at ok
  exact ok.2.2.2.2.2.2.2.1

def saltedEnvMap := fields [version,salt,pairs (counted 1 256) (counted 0 4096)]
def environment := fields [version,many 1 256 (counted 1 4096),maybe,
  digest,digest,many 0 64 (fields [segment,digest])]

theorem tupleSize (ts : List Test) (xs : List Data) (ok : tuple ts xs = true) :
    xs.length = ts.length := by
  induction ts generalizing xs with
  | nil => cases xs <;> simp_all [tuple]
  | cons f fs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [tuple,Bool.and_eq_true] at ok
      exact congrArg Nat.succ (ih xs ok.2)

theorem shape {ts : List Test} (ok : fields ts x = true) :
    ∃ values, x = Data.array values ∧ values.length = ts.length := by
  cases x <;> try contradiction
  exact ⟨_,rfl,tupleSize _ _ ok⟩

theorem variantIff : tagged ts (.array [.nat n,body]) = true ↔
    ∃ test, ts[n]? = some test ∧ test body = true := by
  simp [tagged,Option.any_eq_true]

theorem embeddedExact (ok : embedded limit test (.bytes bs) = true) :
    (0 < bs.size ∧ bs.size ≤ limit) ∧ ∃ x, decode bs = some x ∧
      JournalCbor.encodeAt 32 x = some bs ∧ test x = true := by
  simp only [embedded,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨bounds,x,read,h⟩ := ok
  exact ⟨bounds,x,read,(canonical read).1,h⟩

theorem catalogWidth (ok : packMeta x = true) :
    ∃ xs, x = .array xs ∧ xs.length = 10 := shape ok

theorem leaseWidth (ok : leaseInputs x = true) :
    ∃ xs, x = .array xs ∧ xs.length = 10 := shape ok

theorem targetLength (ok : target x = true) :
    ∃ xs, x = .array xs ∧ xs.length = 11 := shape ok

theorem receiptLength (ok : receipt x = true) :
    ∃ xs, x = .array xs ∧ xs.length = 23 := shape (Bool.and_eq_true_iff.mp ok).1

theorem claimsLength (ok : claims x = true) :
    ∃ xs, x = .array xs ∧ xs.length = 14 := shape (Bool.and_eq_true_iff.mp ok).1

theorem approvalWidth (ok : approval x = true) :
    ∃ xs, x = .array xs ∧ xs.length = 12 := shape ok

theorem distinctClaims (ok : claims (.array xs) = true) : approval (.array xs) = false := by
  apply Bool.eq_false_iff.mpr
  intro also
  have a : xs.length = 14 := tupleSize _ _ (Bool.and_eq_true_iff.mp ok).1
  have b : xs.length = 12 := tupleSize _ _ also
  omega

theorem failureLength (ok : failurePayload x = true) :
    ∃ xs, x = .array xs ∧ xs.length = 12 := shape ok

theorem mappedLength {xs : List α} {ys : List β} {f : α → Option β} (got : xs.mapM f = some ys) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp at got; simp [←got]
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at got
    obtain ⟨_,_,_,h,rfl⟩ := got
    simp [ih h]

theorem noAncestorReuse (ok : claims (.array (v :: .bytes me :: .array older :: xs)) = true) :
    ∃ ids : List ByteArray, (me :: ids).Nodup ∧ ids.length = older.length ∧ older.length ≤ 8 := by
  simp only [claims,claimsShape,fields,tuple,many,distinctIds,Bool.and_eq_true,
    Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨syntax',_,ids,got,nodup⟩ := ok
  refine ⟨ids,nodup,?_,by omega⟩
  exact mappedLength got

#print axioms ruleSet
#print axioms strictRepos
#print axioms neverStarted
#print axioms loggedTombstone
#print axioms proseLinked
#print axioms leaseRequired
#print axioms acceptedMap
#print axioms drivers
#print axioms tupleSize
#print axioms shape
#print axioms variantIff
#print axioms embeddedExact
#print axioms catalogWidth
#print axioms leaseWidth
#print axioms targetLength
#print axioms receiptLength
#print axioms claimsLength
#print axioms approvalWidth
#print axioms distinctClaims
#print axioms failureLength
#print axioms mappedLength
#print axioms noAncestorReuse

end Wvn.SignedRecords
