import TreeWire
/- sharded WIRE-TREE-02/03. Canonical Map key order comes from the reader.
   Independently prove per-directory spelling and prefix separation
   over *all* keys, including pairs separated by many other CBOR keys. -/
namespace Wvn.RevisionWire
open WireCbor WireFields

def path : Data → Option (List String)
  | .text t => RepoPath.normalized t.toUTF8
  | _ => none

def copy : Data → Bool
  | .array [rev,p] => octets 32 rev && (path p).isSome
  | _ => false

def change : Data → Bool
  | .array [.nat 0,.array [.bytes b,.bytes r,.flag c,.flag _,.nat n,src,lfs]] =>
    TreeWire.file b r c n && opt copy src && opt (octets 32) lfs
  | .array [.nat 1,.array [.bytes t,src]] => TreeWire.target t && opt copy src
  | .array [.nat 2,.array [oid]] => octets 20 oid
  | .array [.nat 3,.array [base,.array sides]] => TreeWire.conflict base sides
  | .array [.nat 4,.array []] => true
  | _ => false

def content : Data → Option Data
  | .array [.nat 0,.array [b,r,c,x,n,_,_]] => some (.array [.nat 0,.array [b,r,c,x,n]])
  | .array [.nat 1,.array [t,_]] => some (.array [.nat 1,.array [t]])
  | .array [.nat 2,.array [oid]] => some (.array [.nat 3,.array [oid]])
  | .array [.nat 3,.array [base,sides]] => some (.array [.nat 4,.array [base,sides]])
  | _ => none

theorem contentOnly (b r c x n src lfs src' lfs' : Data) :
    content (.array [.nat 0,.array [b,r,c,x,n,src,lfs]]) =
    content (.array [.nat 0,.array [b,r,c,x,n,src',lfs']]) := rfl

theorem upsert (well : change x = true) (item : content x = some e) :
    TreeWire.entry e = true := by
  fun_cases change x <;> simp [change,content] at well item
  all_goals subst e
  · exact well.1.1
  all_goals simp_all [TreeWire.entry]

def edits : Data → Bool
  | .map xs => decide (xs.length ≤ 65536) && xs.all (change ∘ Prod.snd) &&
    (xs.mapM (path ∘ Prod.fst)).any fun paths => RepoPath.separate paths && RepoPath.spellings paths
  | _ => false

theorem validEdits (ok : edits (.map xs) = true) :
    xs.length ≤ 65536 ∧ (∀ item ∈ xs, change item.2 = true) ∧
    ∃ ps, xs.mapM (path ∘ Prod.fst) = some ps ∧ RepoPath.safeSet ps := by
  simp only [edits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨ok.1.1,ok.1.2,?_⟩
  cases h : xs.mapM (path ∘ Prod.fst) with
  | none => simp [h] at ok
  | some ps =>
    refine ⟨ps,rfl,?_⟩
    simpa [h,RepoPath.safeSet,RepoPath.separateExact,RepoPath.spellingExact] using ok.2

theorem mapKeys (r : ProtocolCbor.read raw = some (.map xs)) (ok : edits (.map xs) = true) :
    (∃ items, xs.mapM (fun (k,v) => do return (← encodeAt 15 k,← encodeAt 15 v)) = some items ∧
      ordered items ∧ (items.map fun p => p.1.toList).Nodup) ∧
    ∃ ps, xs.mapM (path ∘ Prod.fst) = some ps ∧ RepoPath.safeSet ps :=
  ⟨ProtocolCbor.orderedMap r,(validEdits ok).2.2⟩

def provenance : Data → Bool
  | .array [actor,kind,sponsor,runtime,model,thread,lead,task] =>
    segmentId actor && num 0 1 kind && segmentId sponsor && opt segmentId runtime &&
    opt segmentId model && segmentId thread && opt segmentId lead && opt segmentId task
  | _ => false

def header : Data → Bool
  | .array [.nat 1,repo,chg,base,parents,files,tree,.flag _,origin,description,source,time] =>
    repoId repo && segmentId chg && opt (octets 32) base && many 0 16 (octets 32) parents &&
    edits files && octets 32 tree && num 0 6 origin && text 0 65536 description &&
    provenance source && sql time
  | _ => false

theorem includesEdits
    (ok : header (.array [.nat 1,r,c,b,p,f,t,.flag tip,o,d,s,n]) = true) :
    edits f = true ∧ provenance s = true ∧ sql n = true := by
  simp only [header,Bool.and_eq_true] at ok
  exact ⟨ok.1.1.1.1.1.2,ok.1.2,ok.2⟩

-- The authenticated reference is used in a specific Repository. Every
-- byte, including the description and provenance, enters the preimage.
def binds (digest : ByteArray → ByteArray) (repo : String)
    (id raw : ByteArray) : Bool :=
  decide (id.size = 32 ∧ id = digest (preimage .revision raw)) &&
    (ProtocolCbor.read raw).any fun x => header x &&
      match x with
      | .array (_::.text r::_) => decide (r = repo)
      | _ => false

theorem authenticated {id : ByteArray} (ok : binds digest repo id raw = true) :
    id = digest (preimage .revision raw) ∧ ∃ v rest, ProtocolCbor.Canonical raw
      (.array (v::.text repo::rest)) ∧ header (.array (v::.text repo::rest)) = true := by
  simp only [binds,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.2,?_⟩
  obtain ⟨_,h⟩ := ok
  cases eq : ProtocolCbor.read raw with
  | none => simp [eq] at h
  | some obj =>
    rw [eq,Option.any_some,Bool.and_eq_true] at h
    obtain ⟨valid,eqRepo⟩ := h
    split at eqRepo
    · simp at eqRepo
      subst repo
      exact ⟨_,_,ProtocolCbor.exact.mp eq,valid⟩
    · contradiction

#print axioms contentOnly
#print axioms upsert
#print axioms validEdits
#print axioms mapKeys
#print axioms includesEdits
#print axioms authenticated
end Wvn.RevisionWire
