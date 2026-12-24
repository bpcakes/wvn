import ConsumerCheck
import NestedNames

/- PS-WIRE-LOG-05, PS-MUT-LAND-01. The full view checks every
   claimed co-landing or downstream receipt. The filtered view can
   check only declared references, the number of hidden slots and the
   current writer's signature over the Merkle root. -/
namespace Wvn.FilteredLanding
open LandingGroup (Branch Window)
open SequenceWire (Digest)
open WireCbor (Data)
open ConsumerCheck (Need)

structure Rule where
  target : Branch
  checks : List String
  required : Bool

structure Request where
  source : ReceiptBytes.Upstream
  rules : List Rule
  refs : List (Branch × Digest × ByteArray)
  co : List Branch

def text : Data → Option String
  | .text t => some t
  | _ => none

def rule : Data → Option Rule
  | .array [.text repo,.text name,.array ids,.nat mode] => do
    return ⟨(repo,name),← ids.mapM text,mode == 0⟩
  | _ => none

def branch : Data → Option Branch
  | .array [.text repo,.text name] => some (repo,name)
  | _ => none

def receipt : Data → Option (Branch × Digest × ByteArray)
  | .array [.text repo,.text name,d,.bytes nonce] => do
      guard (nonce.size = 32)
      return ((repo,name),← Digest.read d,nonce)
  | _ => none

def duties (h : EntryMerkle.Hash) (d : Digest) (raw : ByteArray) : Option (List Rule) := do
  guard (MemberInput.identify h d.alg 13 raw = some d)
  let p ← RecordCbor.decode raw
  guard (CompanionRecords.policy p)
  (← NestedNames.downstream p).mapM rule

def earlier (h : EntryMerkle.Hash) : Option LandingGroup.Tip → Option ByteArray → Option (List Rule)
  | none,none => some []
  | some tip,some bytes => duties h tip.policy bytes
  | _,_ => none

-- Keep the union as the namespace for visible references. Only
-- Required rules in the candidate policy create new obligations.
-- This extracts the declared list for the projection. QualifiedLanding
-- separately validates these very votes at the authorization cut.
abbrev Qualified := Branch × String

def qualified : Data → Option Qualified
  | .array [.text r,.text b,.text k] => some ((r,b),k)
  | _ => none

def claimed : Data → Option (List Qualified)
  | .array [_,.nat 17,.array [_,.array [_,_,_,_,_,_,_,_,_,_,.null,_],_,_,_,_,_]] => some []
  | .array [_,.nat 17,.array [_,.array [_,_,_,_,_,_,_,_,_,_,.array [_,.array xs,_,_],_],_,_,_,_,_]] =>
    xs.mapM qualified
  | _ => none

def residual (ids : List Qualified) (r : Rule) :=
  {r with checks := r.checks.filter (fun k => decide ((r.target,k) ∉ ids))}

def active (xs ys : List Rule) (ids : List Qualified) :=
  xs.map (fun x => {x with required := false}) ++ ys.map (residual ids)

theorem lineage (hit : r ∈ active xs ys ids) (must : r.required = true) :
    ∃ y ∈ ys, y.required = true ∧ r.target = y.target ∧
      ∀ k, k ∈ r.checks ↔ k ∈ y.checks ∧ (y.target,k) ∉ ids := by
  simp only [active,List.mem_append,List.mem_map] at hit
  rcases hit with ⟨x,_,rfl⟩|⟨y,m,rfl⟩
  · contradiction
  · exact ⟨y,m,must,rfl,by simp [residual]⟩

theorem remaining (m : y ∈ ys) (must : y.required = true)
    (present : k ∈ y.checks) (no : (y.target,k) ∉ ids) :
    ∃ r ∈ active xs ys ids, r.required = true ∧ r.target = y.target ∧ k ∈ r.checks := by
  exact ⟨residual ids y,List.mem_append_right _ (List.mem_map_of_mem m),must,rfl,
    by simp [residual,present,no]⟩

def request (h : EntryMerkle.Hash) (w : Window)
    (base : Option ByteArray) (next : ByteArray) : Option Request := do
  let rules := active (← earlier h w.basis base) (← duties h w.post.policy next) (← claimed w.raw)
  let last ← w.rows.getLast?
  let refs ← (← NestedNames.receipts w.raw).mapM receipt
  let co ← (← NestedNames.coTargets w.raw).mapM branch
  return ⟨(w.branch.1,w.branch.2,w.post.revision,last.root),rules,refs,co⟩

def named (q : Request) :=
  decide (q.co.Nodup ∧ (q.co.map Prod.fst).Nodup) &&
  q.co.all (fun b => decide (b ∈ q.rules.map Rule.target ∧ b.1 ≠ q.source.1)) &&
  q.refs.all (fun r => decide (r.1 ∈ q.rules.map Rule.target))

def receiptCount (q : Request) (b : Branch) : Nat :=
  ((q.refs.filter (fun x => decide (x.1 = b))).map (fun r => r.2.1)).eraseDups.length

def multiplicity (q : Request) :=
  q.rules.all fun r => decide (r.required = true → r.checks.eraseDups.length ≤ receiptCount q r.target)

def enough (q : Request) (test : Need → Bool) :=
  multiplicity q && q.rules.all fun r => !r.required ||
    r.checks.all fun k => q.refs.any fun ref =>
      decide (ref.1 = r.target) && test ⟨r.target,k,ref.2.1,(q.source,ref.2.2)⟩

def covered (q : Request) (others : List Branch) :=
  q.co.all (fun b => decide (b ∈ others)) &&
  q.rules.all (fun r => decide (r.target ∈ others → r.target ∈ q.co))

def full (q : Request) (others : List Branch) (test : Need → Bool) :=
  named q && covered q others && enough q test

def filtered (q : Request) (withheld : Nat) (writer : Bool) :=
  writer && named q && decide (q.co.length ≤ withheld) && enough q (fun _ => true)

def others (xs : List Window) (w : Window) :=
  ((LandingGroup.group xs w.groupId).map Window.branch).filter fun b => decide (b ≠ w.branch)

theorem optIn (ok : named q = true) :
    q.co.Nodup ∧ (q.co.map Prod.fst).Nodup ∧
    (∀ b ∈ q.co, b ∈ q.rules.map Rule.target ∧ b.1 ≠ q.source.1) ∧
    (∀ r ∈ q.refs, r.1 ∈ q.rules.map Rule.target) := by
  simpa only [named,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc] using ok

theorem sameGroup (ok : full q (others xs w) test = true) (m : b ∈ q.co) :
    ∃ t ∈ xs, t.groupId = w.groupId ∧ t.branch = b ∧ b ≠ w.branch := by
  have hit := List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2).1 b m
  obtain ⟨mem,other⟩ := List.mem_filter.mp (of_decide_eq_true hit)
  obtain ⟨t,mt,eq⟩ := List.mem_map.mp mem
  obtain ⟨sup,group⟩ := List.mem_filter.mp mt
  exact ⟨t,sup,beq_iff_eq.mp group,eq,of_decide_eq_true other⟩

theorem evidence (ok : enough q test = true) (mem : r ∈ q.rules) (must : r.required = true)
    (check : k ∈ r.checks) :
    ∃ d, (r.target,d) ∈ q.refs ∧ test ⟨r.target,k,d.1,(q.source,d.2)⟩ = true := by
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ mem
  simp only [must,Bool.not_true,Bool.false_or] at row
  obtain ⟨⟨b,d⟩,ref,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp row k check)
  obtain ⟨toTarget,accepted⟩ := Bool.and_eq_true_iff.mp yes
  have eq : b = r.target := of_decide_eq_true toTarget
  exact ⟨d,eq ▸ ref,accepted⟩

theorem attestation (ok : filtered q n sig = true) :
    sig = true ∧ named q = true ∧ q.co.length ≤ n ∧ enough q (fun _ => true) = true := by
  simpa only [filtered,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ok

theorem distinctReferences (ok : filtered q n sig = true)
    (mem : r ∈ q.rules) (must : r.required = true) :
    r.checks.eraseDups.length ≤ receiptCount q r.target := by
  have good := (Bool.and_eq_true_iff.mp (attestation ok).2.2.2).1
  exact of_decide_eq_true (List.all_eq_true.mp good _ mem) must

theorem projection (ok : full q bs test = true) (capacity : q.co.length ≤ n) :
    filtered q n true = true := by
  obtain ⟨a,use⟩ := Bool.and_eq_true_iff.mp ok
  have names := (Bool.and_eq_true_iff.mp a).1
  simp only [filtered,names,capacity,decide_true,Bool.true_and]
  simp only [enough,List.all_eq_true,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at use ⊢
  refine ⟨use.1,?_⟩
  intro d m
  rcases use.2 d m with yes|every
  · exact .inl yes
  · right
    intro k hit
    obtain ⟨b,mem,matchB,_⟩ := every k hit
    exact ⟨b,mem,matchB,by trivial⟩

def evaluate (h : EntryMerkle.Hash) (es : List Data) (b : Branch)
    (base : Option ByteArray) (next : ByteArray) (n : Nat) (sig : Bool) :
    Option (Bool × Bool) := do
  let xs ← es.mapM LandingGroup.unpack
  guard (LandingGroup.shape xs)
  let w ← xs.find? (fun w => decide (w.branch = b))
  let q ← request h w base next
  -- Without Receipt witnesses, full mode fails any Required Check.
  return (full q (others xs w) (fun _ => false),filtered q n sig)

structure Witness where
  store : EvidenceClosure.Reader
  context : CheckResolution.Context
  row : CheckResolution.Row

def accepted (h : CheckHistory.History) (verify : SignatureBinding.Verify)
    (ws : List Window) (now : Nat) (find : Need → Option Witness) (n : Need) :=
  (find n).any fun x => decide (x.context.now = now) &&
    (ConsumerCheck.verifyAt x.store verify h n x.context x.row ws).isSome

theorem requiredCheck
    (ok : full q bs (accepted h v ws now find) = true)
    (mem : r ∈ q.rules) (must : r.required = true) (check : k ∈ r.checks) :
    ∃ d ∈ q.refs, d.1 = r.target ∧ ∃ x s c,
      find ⟨r.target,k,d.2.1,(q.source,d.2.2)⟩ = some x ∧ x.context.now = now ∧
      ConsumerCheck.verifyAt x.store v h ⟨r.target,k,d.2.1,(q.source,d.2.2)⟩ x.context x.row ws = some (s,c) ∧
      s.receipt = d.2.1 ∧ c.repo = r.target.1 ∧ c.checkId = k ∧
      (∃ commit, UpstreamCommit.calculate x.store.hash h r.target.1 (q.source,d.2.2) = some commit ∧
        c.upstream = some commit) ∧
      ConsumerCheck.endpoint h ws r.target = some (c.root,x.context.policy) := by
  obtain ⟨d,ref,test⟩ := evidence (Bool.and_eq_true_iff.mp ok).2 mem must check
  simp only [accepted,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Option.isSome_iff_exists] at test
  obtain ⟨x,hit,time,⟨s,c⟩,ok⟩ := test
  exact ⟨_,ref,rfl,x,s,c,hit,time,ok,ConsumerCheck.bothEndpoints ok⟩

#print axioms lineage
#print axioms remaining
#print axioms optIn
#print axioms sameGroup
#print axioms evidence
#print axioms attestation
#print axioms distinctReferences
#print axioms projection
#print axioms requiredCheck

end Wvn.FilteredLanding
