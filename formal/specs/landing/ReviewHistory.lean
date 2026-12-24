import ApprovalTrail
import SlotAuthority

/- PS-WIRE-LOG-03 / PS-WIRE-POL-01. The same bytes must survive all
   subsequent approval withdrawals and the cumulative author exclusions.
   The signed record alone cannot prove absence from a Change's history. -/
namespace Wvn.ReviewHistory
open EvidenceClosure (Reader opened)
open WireCbor (Data)
open SequenceWire (Digest)
open GrantAncestry (TokenId)
open LandingGroup (Row)
open CheckHistory (History Block)
open ApprovalAuthority (Record)

structure Attribution where
  keys : List Digest
  tokens : List TokenId
  deriving DecidableEq

def delegates (rows : List Data) : Option Attribution := do
  let chain ← rows.mapM SlotAuthority.grant
  return ⟨chain.filterMap DelegatedGrant.Grant.holder,chain.map (·.id)⟩

def author : Data → Option Attribution
  | .array [.nat 0,.array [k,_]] => return ⟨[← Digest.read k],[]⟩
  | .array [.nat 1,.array [.array rows,_,_]] => delegates rows
  | .array [.nat 2,.array []] => some ⟨[],[]⟩
  | _ => none

def reviewer : Data → Option Attribution
  | .array [_,.array [.nat 0,k],_] => return ⟨[← Digest.read k],[]⟩
  | .array [_,.array [.nat 1,.array [.array rows,_]],_] => delegates rows
  | _ => none

def disjoint (v c : Attribution) :=
  v.keys.all (fun k => decide (k ∉ c.keys)) &&
  v.tokens.all (fun t => decide (t ∉ c.tokens))

theorem separate (ok : disjoint a b = true) :
    (∀ k ∈ a.keys, k ∉ b.keys) ∧ (∀ t ∈ a.tokens, t ∉ b.tokens) := by
  simpa [disjoint,List.all_eq_true] using ok

theorem ancestor (ok : delegates rows = some s)
    (parsed : rows.mapM SlotAuthority.grant = some gs) (present : g ∈ gs) :
    g.id ∈ s.tokens ∧ ∀ k, g.holder = some k → k ∈ s.keys := by
  simp [delegates,parsed] at ok
  subst s
  exact ⟨List.mem_map.mpr ⟨_,present,rfl⟩,fun k h => List.mem_filterMap.mpr ⟨_,present,h⟩⟩

def allowed (a : Record) (v : Attribution) (atVote ordinal clock : Nat) : Data → Bool
  | .array [.text repo,.nat 11,.array (.text c::.nat 2::_)] =>
    decide (repo = a.repo → c = a.change → ordinal < atVote ∧ clock < a.issued)
  | .array [.text repo,.nat 10,.array (.text c::rest)] =>
    if repo = a.repo ∧ c = a.change then
      (rest.getLast?.bind author).any (disjoint v) else true
  | entry@(.array [.text repo,.nat 17,_]) =>
    if repo = a.repo then (LandingGroup.unpack entry).any fun w =>
      w.rows.all fun x => decide (x.change = a.change → clock < a.issued ∧ x.revision ≠ a.rev)
    else true
  | _ => true

def compatible (a : Record) (v : Attribution) (atVote : Nat) (h : History) :=
  h.all fun f => f.slots.all (allowed a v atVote f.head.ordinal f.head.clock)

def recorded (h : History) (n : Nat) (signed : Data) :=
  h[n]?.any fun f => f.head.ordinal == n &&
    f.slots.any fun d => (PairedApproval.original d).any (RecordEquality.same 32 signed)

def admitted (h : History) (n : Nat) (x : Row) :=
  recorded h n x.envelope && (reviewer x.envelope).any fun v =>
    compatible x.approval v n h

theorem atSlot (ok : admitted h n x = true)
    (frame : f ∈ h) (event : d ∈ f.slots) :
    ∃ v, reviewer x.envelope = some v ∧
      allowed x.approval v n f.head.ordinal f.head.clock d = true := by
  simp only [admitted,Bool.and_eq_true,Option.any_eq_true,compatible,List.all_eq_true] at ok
  obtain ⟨_,v,read,valid⟩ := ok
  exact ⟨v,read,valid _ frame _ event⟩

theorem notWithdrawn (ok : admitted h n x = true) (frame : f ∈ h)
    (withdraw : Data.array [.text x.approval.repo,.nat 11,
      .array (.text x.approval.change::.nat 2::tail)] ∈ f.slots) :
    f.head.ordinal < n ∧ f.head.clock < x.approval.issued := by
  obtain ⟨_,_,valid⟩ := atSlot ok frame withdraw
  simpa [allowed] using valid

theorem noReuse (ok : admitted h n x = true) (frame : f ∈ h)
    (submitted : Data.array [.text x.approval.repo,.nat 10,
      .array (.text x.approval.change::rest)] ∈ f.slots)
    (auth : rest.getLast?.bind author = some a)
    (who : reviewer x.envelope = some v) :
    (∀ k ∈ v.keys, k ∉ a.keys) ∧ (∀ t ∈ v.tokens, t ∉ a.tokens) := by
  obtain ⟨u,seen,valid⟩ := atSlot ok frame submitted
  cases Option.some.inj (who.symm.trans seen)
  apply separate
  simpa [allowed,auth] using valid

theorem afterLanding (ok : admitted h n x = true) (frame : f ∈ h)
    (commit : Data.array [.text x.approval.repo,.nat 17,b] ∈ f.slots)
    (cut : LandingGroup.unpack (.array [.text x.approval.repo,.nat 17,b]) = some w)
    (row : item ∈ w.rows) (same : item.change = x.approval.change) :
    f.head.clock < x.approval.issued ∧ item.revision ≠ x.approval.rev := by
  obtain ⟨_,_,valid⟩ := atSlot ok frame commit
  simp only [allowed,if_true,cut,Option.any_some,List.all_eq_true,decide_eq_true_eq] at valid
  exact valid _ row same

-- A previously admitted policy-less Tree uses BootstrapPolicy. A
-- materialized policy must name the branch unless it is exactly that
-- bootstrap configuration.
def configured (r : Reader) (trees : TreeSplice.Trees) (a : Record) : Option Unit := do
  let leaves ← trees.lookup a.root
  let id ← BonsaiCommit.policy r a.root.alg leaves leaves
  let cfg ← LandingPolicy.prior r id
  guard (PolicyConfiguration.linked cfg)
  guard ((FirstLanding.resolved cfg a.branch).isSome)

theorem named (ok : configured r trees a = some ()) :
    ∃ xs d cfg, trees.lookup a.root = some xs ∧
      BonsaiCommit.policy r a.root.alg xs xs = some d ∧ LandingPolicy.prior r d = some cfg ∧
      PolicyConfiguration.linked cfg = true ∧
      (FirstLanding.defaults cfg a.branch = some true ∨
       (PolicyConfiguration.lookup cfg.branches a.branch).isSome = true) := by
  simp [configured,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,read,d,selected,cfg,live,valid,found⟩ := ok
  refine ⟨xs,d,cfg,read,selected,live,valid,?_⟩
  by_cases missing : PolicyConfiguration.lookup cfg.branches a.branch = none
  · left
    apply Classical.byContradiction
    intro real
    simp [FirstLanding.absent missing real] at found
  · right
    cases k : PolicyConfiguration.lookup cfg.branches a.branch with
    | none => contradiction
    | some row => rfl

def inForce (h : History) (n : Nat) (x : Row) :=
  (decide (n = h.length) || recorded h n x.envelope) &&
    (reviewer x.envelope).any fun v => compatible x.approval v n h

theorem authorizedCut (ok : inForce h n x = true) :
    (n = h.length ∨ recorded h n x.envelope = true) ∧
    ∃ v, reviewer x.envelope = some v ∧
      ∀ f ∈ h, ∀ e ∈ f.slots, allowed x.approval v n f.head.ordinal f.head.clock e = true := by
  simpa only [inForce,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    Option.any_eq_true,compatible,List.all_eq_true] using ok

theorem withdrawnCut (ok : inForce h n x = true) (frame : f ∈ h)
    (withdraw : Data.array [.text x.approval.repo,.nat 11,
      .array (.text x.approval.change::.nat 2::tail)] ∈ f.slots) :
    f.head.ordinal < n ∧ f.head.clock < x.approval.issued := by
  obtain ⟨_,_,_,all⟩ := authorizedCut ok
  simpa [allowed] using all _ frame _ withdraw

#print axioms separate
#print axioms ancestor
#print axioms atSlot
#print axioms notWithdrawn
#print axioms noReuse
#print axioms afterLanding
#print axioms named
#print axioms authorizedCut
#print axioms withdrawnCut

end Wvn.ReviewHistory
