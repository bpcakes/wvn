import ArchiveLedger
import BonsaiCommit
import LandingGroup
import SubmitCatalog
import CheckHistory

/- PS-WIRE-LOG-06 and PS-WIRE-POL-02. The protected set includes
   every previously landed Tree, even an interior or retracted item.
   A draft can lose its WholeBlob role. The same bytes in the separate
   immutable PolicyConfig role stay available. -/
namespace Wvn.PolicyArchive
open SequenceWire (Digest)
open WireCbor (Data)
open TreeSplice (Trees)
open EvidenceClosure (Reader opened)
open CheckHistory (History Block)
open ArchiveLedger (State Delta)
open ArchiveDirectory (has)

def rowRoots (repo : String) : Data → Option (List Digest)
  | e@(.array [.text scope,.nat 17,_]) => do
    if scope ≠ repo then return []
    let w ← LandingGroup.unpack e
    return w.rows.map (·.root)
  | .array [_,.nat tag,_] => if tag = 17 then none else some []
  | _ => none

def roots (repo : String) (h : History) : Option (List Digest) :=
  ((h.flatMap Block.slots).mapM (rowRoots repo)).map List.flatten

def keep (r : Reader) (trees : Trees) (ds : List Digest) (root : Digest) : Option Unit := do
  let files ← trees.lookup root
  let (_,compiled) ← BonsaiCommit.ids files
  let _ ← BonsaiCommit.policy r root.alg files files
  guard (compiled.all fun d => decide (d ∉ ds))

def preflight (r : Reader) (repo : String) (h : History) (nodes ds : List Digest) := do
  let trees ← SubmitCatalog.trees r nodes
  let used ← roots repo h
  guard (used.all (fun root => (keep r trees ds root).isSome))
  return trees

def step (r : Reader) (repo : String) (h : History) (nodes : List Digest)
    (s : State) (d : Delta) : Option State := do
  let _ ← preflight r repo h nodes d.redact
  ArchiveLedger.step s d

theorem member (ok : roots repo h = some rs)
    (logged : e ∈ h.flatMap Block.slots) (scope : rowRoots repo e = some xs)
    (visit : k ∈ xs) : k ∈ rs := by
  simp [roots] at ok
  obtain ⟨pages,read,rfl⟩ := ok
  obtain ⟨row,mem,hit⟩ := EvidenceClosure.allInputs read logged
  cases Option.some.inj (hit.symm.trans scope)
  exact List.mem_flatten.mpr ⟨xs,mem,visit⟩

theorem protectedAt (ok : preflight r repo h nodes ds = some ts)
    (used : roots repo h = some rs) (hit : root ∈ rs)
    (tree : ts.lookup root = some files) (config : BonsaiCommit.ids files = some (path,some key)) :
    key ∉ ds := by
  simp [preflight,guard,Option.bind_eq_some_iff,used,List.all_eq_true] at ok
  intro erased
  apply ok.2 root hit
  simp [keep,guard,tree,config,erased]
  intros
  rfl

theorem stillLive (admitted : step r repo h nodes s d = some t)
    (live : has s.current.live (key,3)) (clean : ArchiveLedger.sound s)
    (used : roots repo h = some rs) (hit : root ∈ rs)
    (tree : SubmitCatalog.trees r nodes = some ts)
    (file : ts.lookup root = some files) (config : BonsaiCommit.ids files = some (path,some key)) :
    has t.current.live (key,3) := by
  simp [step,Option.bind_eq_some_iff] at admitted
  obtain ⟨⟨views,guarded⟩,changed⟩ := admitted
  have same : views = ts := by
    simp [preflight,tree,Option.bind_eq_some_iff,guard] at guarded
    grind
  subst views
  have fresh := protectedAt guarded used hit file config
  apply ArchiveLedger.survives changed live
  rw [(ArchiveLedger.commit changed).1]
  simp only [ArchiveLedger.apply,List.mem_append]
  exact not_or.mpr ⟨HistoricalLookup.absent clean.2 live,fresh⟩

-- Structural roles are retained even if another role with the same
-- bytes is eligible for erasure. This is a role-level purge guarantee.
theorem structural (admitted : ArchiveLedger.step s d = some t)
    (clean : ArchiveLedger.sound s) (present : has s.current.live (k,13)) :
    has t.current.live (k,13) := by
  have deny : k ∉ d.redact := by
    intro targeted
    have := (ArchiveLedger.erasedRole admitted targeted).2 13 present
    contradiction
  apply ArchiveLedger.survives admitted present
  rw [(ArchiveLedger.commit admitted).1]
  simp only [ArchiveLedger.apply,List.mem_append]
  exact not_or.mpr ⟨HistoricalLookup.absent clean.2 present,deny⟩

theorem bothCopies (ok : BonsaiCommit.policy r alg old draft = some (some k))
    (admitted : ArchiveLedger.step s d = some t) (clean : ArchiveLedger.sound s)
    (present : has s.current.live (k,13)) :
    ∃ blob raw, opened r blob 3 = some raw ∧ opened r k 13 = some raw ∧
      has t.current.live (k,13) := by
  obtain ⟨_,blob,_,raw,_,_,_,a,b,_⟩ := BonsaiCommit.indexed ok
  exact ⟨blob,raw,a,b,structural admitted clean present⟩

#print axioms member
#print axioms protectedAt
#print axioms stillLive
#print axioms structural
#print axioms bothCopies

end Wvn.PolicyArchive
