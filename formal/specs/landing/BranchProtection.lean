import LandingPolicy
import DistinctKeys
import SlotAuthority

/- PS-WIRE-LOG-05, PS-MUT-LAND-01. The first landed Branch supplies the
   default until an authorized primary selection. Other Branches do
   not supply permissions or freeze the cut. Follow Check dependencies
   through the protected branch and all referenced regenerators. -/
namespace Wvn.BranchProtection
open CheckHistory (History Block)
open SequenceWire (Digest)
open LandingGroup (Window Branch)
open PolicyConfiguration (Config lookup)
open EvidenceClosure (Reader opened)
open QualifiedLanding (Plan Sources)
open SignatureBinding (Verify)
open WireCbor (Data)

abbrev Tip := Branch × Digest
abbrev Policy := Digest × Config
abbrev Lookup := Digest → Option Config

structure Roster where
  tips : List Tip := []
  moves : List Branch := []

def move (log : Roster) (b : Branch) : Option Roster := do
  guard (log.tips.reverse.lookup b).isSome
  return {log with moves := b :: log.moves}

-- Slots have already passed LogSchemas and ControlPrefix authorization.
-- The target must have a prior CommitLanding in this very Repository.
def observe (log : Roster) (e : Data) : Option Roster := do
  match e with
  | .array [_,.nat 17,_] =>
    let w ← LandingGroup.unpack e
    return {log with tips := log.tips ++ [(w.branch,w.post.policy)]}
  | .array [r,.nat 7,.array [cmd]] =>
    guard (LogSchemas.inspect e = some 7)
    let (_,payload) ← SlotAuthority.command (← SequenceWire.readString r) 7 cmd
    match payload with
    | .array [.nat 2,.array [.text repo,.text br]] => move log (repo,br)
    | _ => return log
  | _ => return log

def events (es : List Data) := es.foldlM observe ({} : Roster)

def names (log : List Tip) (repo : String) :=
  ((log.map Prod.fst).filter (fun b => decide (b.1 = repo))).eraseDups

def active (log : List Tip) (repo : String) :=
  (names log repo).filterMap fun b => (log.reverse.lookup b).map (fun d => (b,d))

theorem newest :
    (b,d) ∈ active log repo ↔ b.1 = repo ∧ log.reverse.lookup b = some d := by
  constructor
  · intro hit
    obtain ⟨k,visible,row⟩ := List.mem_filterMap.mp hit
    obtain ⟨d',ok,eq⟩ := Option.map_eq_some_iff.mp row
    cases eq
    exact ⟨of_decide_eq_true (List.mem_filter.mp (DistinctKeys.idem.mp visible)).2,ok⟩
  · rintro ⟨eq,hit⟩
    have mem : (b,d) ∈ log := by
      apply List.mem_reverse.mp
      obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp hit
      simp [eq]
    have nm : b ∈ names log repo := by
      simp only [names,DistinctKeys.idem,List.mem_filter,decide_eq_true_eq]
      exact ⟨List.mem_map_of_mem (f:=Prod.fst) mem,eq⟩
    exact List.mem_filterMap.mpr ⟨b,nm,by simp [hit]⟩

theorem replaced (newer : d ≠ prior) :
    (b,prior) ∉ active (log ++ [(b,d)]) r := by
  simp [newest, newer]

def primary (log : Roster) (r : String) : Option Branch :=
  (log.moves.find? fun b => b.1 == r).or
    ((log.tips.map Prod.fst).find? fun b => b.1 == r)

theorem initial {log : Roster} (first : log.tips = (b,d)::later)
    (initial : log.moves = []) : primary log b.1 = some b := by
  simp [primary,initial,first]

theorem selected (h : move log b = some later) :
    (∃ d, log.tips.reverse.lookup b = some d) ∧ later.tips = log.tips ∧
    primary later b.1 = some b ∧ ∀ r, r ≠ b.1 → primary later r = primary log r := by
  simp [move,guard,Option.bind_eq_some_iff] at h
  obtain ⟨hit,rfl⟩ := h
  refine ⟨Option.isSome_iff_exists.mp (by simpa using hit),rfl,by simp [primary],?_⟩
  intro r miss
  simp [primary,beq_eq_false_iff_ne.mpr (Ne.symm miss)]

theorem missing {log : Roster} (h : log.tips.reverse.lookup b = none) :
    move log b = none := by simp [move,guard,h]

theorem stable (h : primary log r = some b) :
    primary {log with tips := log.tips ++ later} r = some b := by
  simp only [primary,List.map_append,List.find?_append] at *
  cases k : log.moves.find? (fun b => b.1 == r) with
  | some _ => simpa [k] using h
  | none => simp [k] at h; simp [h]

def governing (log : Roster) (r : String) :=
  (active log.tips r).filter (fun t => decide (primary log r = some t.1))

theorem latest :
    (b,d) ∈ governing log r ↔
      (b.1 = r ∧ log.tips.reverse.lookup b = some d) ∧ primary log r = some b := by
  simp [governing,newest]

theorem onlyPrimary (m : (b,d) ∈ governing log r)
    (n : (b',d') ∈ governing log r) : b = b' ∧ d = d' := by
  obtain ⟨⟨_,one⟩,left⟩ := latest.mp m
  obtain ⟨⟨_,two⟩,right⟩ := latest.mp n
  have eq := Option.some.inj (left.symm.trans right)
  subst b'
  exact ⟨rfl,Option.some.inj (one.symm.trans two)⟩

def protects (branch : String) (p : Policy) :=
  decide (FirstLanding.defaults p.2 branch ≠ some true) && (lookup p.2.branches branch).isSome

def read (fetch : Lookup) (tip : Tip) : Option Policy := do
  return (tip.2,← fetch tip.2)

def scan (fetch : Lookup) (log : Roster) (target : Branch) : Option (List Policy) := do
  let ps ← (governing log target.1).mapM (read fetch)
  return ps.filter (protects target.2)

theorem counted (ok : scan fetch log target = some ps)
    (first : primary log target.1 = some b)
    (localRepo : b.1 = target.1) (current : log.tips.reverse.lookup b = some d)
    (guards : protects target.2 (d,cfg) = true) (opened' : fetch d = some cfg) :
    (d,cfg) ∈ ps := by
  simp [scan,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,read',rfl⟩ := ok
  obtain ⟨p,m,s⟩ := EvidenceClosure.allInputs read' (latest.mpr ⟨⟨localRepo,current⟩,first⟩)
  simp [read,opened'] at s
  exact List.mem_filter.mpr ⟨s ▸ m,guards⟩

theorem noGhost (ok : scan fetch log target = some ps) (m : p ∈ ps) :
    protects target.2 p = true ∧ fetch p.1 = some p.2 ∧
    ∃ b, (b.1 = target.1 ∧ log.tips.reverse.lookup b = some p.1) ∧ primary log target.1 = some b := by
  simp [scan,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,read',rfl⟩ := ok
  obtain ⟨mem,real⟩ := List.mem_filter.mp m
  obtain ⟨⟨b,d⟩,hit,a⟩ := EvidenceClosure.allOutputs read' mem
  simp [read,Option.bind_eq_some_iff] at a
  obtain ⟨c,opened',rfl⟩ := a
  exact ⟨real,opened',b,latest.mp hit⟩

def parentless (empty rooted : Bool) (ps : List Policy) (roles : List Nat) :=
  !rooted || empty || (ps.isEmpty && decide (0 ∈ roles))

def matchesCheck (fromCfg next : Config) (id : String) :=
  (PolicyConfiguration.choose fromCfg id).any fun check =>
    decide (PolicyConfiguration.choose next id = some check)

def matchesGenerator (prior next : Config) (id : String) :=
  id == "ast:markdown_docs_only" ||
  (lookup prior.generators id).any fun spec =>
    (lookup next.generators id).any fun candidate =>
      RecordEquality.same 32 spec candidate &&
        (PolicyConfiguration.generatorChecks spec).any fun ks =>
          ks.all (matchesCheck prior next)

def matchesRules (prior next : Config) (name : String) :=
  (lookup prior.branches name).any fun rules =>
    (lookup next.branches name).any fun cand =>
      RecordEquality.same 32 rules cand &&
        (PolicyConfiguration.branchChecks rules).any (List.all · (matchesCheck prior next)) &&
        (match rules with
          | .array [_,_,_,_,_,_,_,_,_,_,.array ids] =>
            (ids.mapM PolicyConfiguration.str).any (List.all · (matchesGenerator prior next))
          | _ => false)

def carry (prior next : Config) (name : String) :=
  decide (FirstLanding.defaults next name ≠ some true ∧ next.roles ⊆ prior.roles ∧
    prior.quorum ≤ next.quorum) && matchesRules prior next name

theorem noDowngrade (h : carry prior next name = true) :
    next.roles ⊆ prior.roles ∧ prior.quorum ≤ next.quorum ∧
    ∃ rules ids, lookup prior.branches name = some rules ∧
      lookup next.branches name = some rules ∧ PolicyConfiguration.branchChecks rules = some ids ∧
      ∀ k ∈ ids, ∃ check, PolicyConfiguration.choose prior k = some check ∧
        PolicyConfiguration.choose next k = some check := by
  simp only [carry,matchesRules,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,
    List.all_eq_true,matchesCheck] at h
  obtain ⟨⟨_,roles,min⟩,r,old,c,current,⟨same,ids,keys,shared⟩,_⟩ := h
  exact ⟨roles,min,r,ids,old,RecordEquality.equal same ▸ current,keys,shared⟩

theorem sameGenerator {id : String} (ok : matchesGenerator prior next id = true)
    (task : id ≠ "ast:markdown_docs_only") :
    ∃ g ks, lookup prior.generators id = some g ∧ lookup next.generators id = some g ∧
      PolicyConfiguration.generatorChecks g = some ks ∧
      ∀ k ∈ ks, matchesCheck prior next k = true := by
  simp [matchesGenerator,task,Option.any_eq_true,List.all_eq_true] at ok
  obtain ⟨g,old,c,new,same,ks,keys,checked⟩ := ok
  exact ⟨g,ks,old,RecordEquality.equal same ▸ new,keys,checked⟩

def signed (branch : String) (next : Config) (roles : List Nat) (kind : Nat)
    (separate : Bool) (p : Policy) :=
  LandingPolicy.passes p.2 branch roles kind separate &&
    carry p.2 next branch

def gate (log : Roster) (target : Branch) (rooted : Bool)
    (ps : List Policy) (roles : List Nat) (kind : Nat) (separate : Bool)
    (next : Config) (waived : List String) (pass : Digest → String → Bool) :=
  parentless (active log.tips target.1).isEmpty rooted ps roles &&
    ps.all fun p => signed target.2 next roles kind separate p &&
      (WaiverEvidence.requiredFor p.2 target.2).any fun checks =>
        checks.all fun k => decide (k ∈ waived) || pass p.1 k

theorem admin (ok : gate log target true ps roles kind separate next waived pass = true)
    (used : active log.tips target.1 ≠ []) : ps = [] ∧ 0 ∈ roles := by
  simpa [parentless,used] using (Bool.and_eq_true_iff.mp ok).1

theorem enforces (ok : gate log target rooted ps roles kind separate next waived pass = true)
    (m : p ∈ ps) :
    LandingPolicy.passes p.2 target.2 roles kind separate = true ∧
    carry p.2 next target.2 = true ∧
    ∃ checks, WaiverEvidence.requiredFor p.2 target.2 = some checks ∧
      ∀ k ∈ checks, k ∉ waived → pass p.1 k = true := by
  have item := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 p m
  simp only [signed,Bool.and_eq_true,Bool.or_eq_true,Option.any_eq_true,
    List.all_eq_true,decide_eq_true_eq] at item
  obtain ⟨⟨a,b⟩,ids,hit,all⟩ := item
  exact ⟨a,b,ids,hit,fun k mk no => (all k mk).resolve_left no⟩

def fetch (r : Reader) (d : Digest) :=
  if LandingGroup.bootstrap d.alg = some d then LandingPolicy.prior r none
  else LandingPolicy.prior r (some d)

def inspect (r : Reader) (v : Verify) (h : History) (w : Window) (p : Plan)
    (s : Sources) (a : PairedApproval.Prior) (x : LandingGroup.Row)
    (separate : Bool) : Option Unit := do
  if w.prior.isSome then return ()
  let log ← events (h.flatMap Block.slots)
  let ps ← scan (fetch r) log w.branch
  let roles := LandingPolicy.effective x.approval.sponsor a.live.roles
  let next ← fetch r p.current
  guard (gate log w.branch w.basis.isNone ps roles x.approval.kind separate next p.waived
    (QualifiedLanding.passes r v h p s))

theorem mandatory (ok : inspect r v h w p s a x separate = some ())
    (fresh : w.prior = none) :
    ∃ log ps cfg, events (h.flatMap Block.slots) = some log ∧
      scan (fetch r) log w.branch = some ps ∧ fetch r p.current = some cfg ∧
      gate log w.branch w.basis.isNone ps (LandingPolicy.effective x.approval.sponsor a.live.roles)
        x.approval.kind separate cfg p.waived (QualifiedLanding.passes r v h p s) = true := by
  simp [inspect,fresh,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨log,l,ps,m,cfg,c,a⟩ := ok
  exact ⟨log,ps,cfg,l,m,c,a⟩

#print axioms newest
#print axioms replaced
#print axioms initial
#print axioms selected
#print axioms missing
#print axioms stable
#print axioms latest
#print axioms onlyPrimary
#print axioms noDowngrade
#print axioms sameGenerator
#print axioms counted
#print axioms noGhost
#print axioms admin
#print axioms enforces
#print axioms mandatory

end Wvn.BranchProtection
