import Install
import DecisionSafety
/- A strict expected-heads lineage. Each step is an observation at an
   atomic boundary. A failed operation or lost reply leaves the durable
   state unchanged. Destructive restore and the offline divergence path
   require separate transitions and are outside this lineage. -/
namespace Wvn.Service
open Wvn.Store Wvn.Index Wvn.Graph Wvn.Publication

variable {P : Type}

structure State (P : Type) where
  world : World Nat P
  ledger : Session.Ledger Nat
  db : DB
  logs : Nat → Nat → Evolog.Log Nat
  tips : Nat → Nat → Option Nat

def boot : State P where
  world := empty
  ledger := ⟨0,fun _ => False,fun _ => none⟩
  db := ⟨fun _ => none,fun _ _ _ => False,fun _ => False,[],0⟩
  logs := fun _ _ => Evolog.start
  tips := fun _ _ => none

def logged (db : DB) (repo rev : Nat) :=
  ∃ k, (k,rev) ∈ db.log ∧ k.repo = repo

def tracked (l : Session.Ledger Nat) (i : Nat) := l.rows i ≠ none

structure Sound (edge : Nat → Nat → Prop) (inside : P → Nat → Prop)
    (tree : Nat → Nat) (s : State P) : Prop where
  publications : Joint.Run edge inside tree s.world s.db
  rows : s.db.sessions = tracked s.ledger
  sessionHistory : Session.Later (boot : State P).ledger s.ledger
  history : ∀ repo change, Evolog.History (s.logs repo change)
  frontier : ∀ repo change, s.db.heads repo change = (s.logs repo change).head
  exactLog : ∀ repo change r, (s.logs repo change).known r → logged s.db repo r
  branches : ∀ repo b r, s.tips repo b = some r → logged s.db repo r

def sessions (s : State P) (l : Session.Ledger Nat) : State P :=
  {s with ledger := l, db := {s.db with sessions := tracked l}}

noncomputable def commit (s : State P) (edge : Nat → Nat → Prop) (inside : P → Nat → Prop)
    (tree : Nat → Nat) (q : Request) (row : Session.Row Nat) (added : P → Prop) :
    State P where
  world := Install.submit edge inside s.world row (tree q.revision) added q.session
  ledger := Session.consume s.ledger q.session
  db := Publication.insert s.db q
  logs repo change :=
    if repo = q.key.repo ∧ change = q.change then
      Evolog.add (s.logs repo change) q.revision q.expected
    else s.logs repo change
  tips := s.tips

def tip (s : State P) (repo branch rev : Nat) : State P :=
  {s with tips := fun a b => if a = repo ∧ b = branch then some rev else s.tips a b}

variable {edge : Nat → Nat → Prop} {inside : P → Nat → Prop} {tree : Nat → Nat}
variable {s : State P} {q : Request} {row : Session.Row Nat} {added : P → Prop}

theorem init : Sound edge inside tree (boot : State P) := by
  constructor
  · exact .start _ (fun _ => rfl) rfl rfl
  · funext i
    simp [boot,tracked]
  · exact .start
  · exact fun _ _ => .empty
  · exact fun _ _ => rfl
  · exact fun _ _ _ known => False.elim known
  · simp [boot]

theorem sessionUpdate (ok : Sound edge inside tree s) {l : Session.Ledger Nat}
    (move : Session.Action s.ledger l) :
    Sound edge inside tree (sessions s l) :=
  ⟨.sessions ok.publications _,rfl,.next ok.sessionHistory move,ok.history,
    ok.frontier,ok.exactLog,ok.branches⟩

theorem commitUpdate (ok : Sound edge inside tree s)
    (grant : Session.Authorized s.ledger q row)
    (unused : s.db.records q.key = none)
    (exactHeads : s.db.heads q.key.repo q.change = q.expected)
    (freshRev : ¬ logged s.db q.key.repo q.revision)
    (base : ∀ b, row.base b → s.world.idx.roots b)
    (supplied : ∀ b, Visit edge row.base (tree q.revision) b →
      Has inside added b ∨ Has inside s.world.idx.active b)
    (confirmed : Install.ready s.world added q.session) :
    Sound edge inside tree (commit s edge inside tree q row added) := by
  have opened : s.db.sessions q.session := by
    rw [ok.rows]
    simp [tracked,grant.1.1]
  -- The history tracks requests already admitted by the external
  -- capability check. Session binding and completeness are checked here.
  let input : Input := ⟨q, True, Session.Authorized s.ledger q row,
    (∀ b, row.base b → s.world.idx.roots b) ∧ Install.ready s.world added q.session ∧
    ∀ b, Visit edge row.base (tree q.revision) b → Has inside added b ∨ Has inside s.world.idx.active b⟩
  have eq : Publication.decide s.db input = (Publication.insert s.db q,.accepted q.reply) :=
    Publication.fresh True.intro unused opened grant exactHeads ⟨base,confirmed,supplied⟩
  have changes : (Publication.decide s.db input).1 ≠ s.db := by
    rw [eq]
    intro same
    have epoch := congrArg DB.epoch same
    exact Nat.succ_ne_self _ epoch
  have publication := Install.submitStep ok.publications changes grant base supplied confirmed
  rw [eq] at publication
  have sameHeads : q.expected = (s.logs q.key.repo q.change).head :=
    exactHeads.symm.trans (ok.frontier _ _)
  have carry : ∀ a r, logged s.db a r → logged (Publication.insert s.db q) a r := by
    rintro a r ⟨k,old,repo⟩
    exact ⟨k,.tail _ old,repo⟩
  constructor
  · exact publication
  · funext i
    by_cases consumed : i = q.session
    · simp [commit,Publication.insert,tracked,Session.consume,consumed]
    · simp [commit,Publication.insert,Session.consume,consumed,ok.rows,tracked]
  · exact .next ok.sessionHistory (.consumeRow _ _)
  · intro a b
    by_cases here : a = q.key.repo ∧ b = q.change
    · rcases here with ⟨rfl,rfl⟩
      simp only [commit, and_self, if_true]
      refine .append (ok.history _ _) (fun h => freshRev (ok.exactLog _ _ _ h)) ?_
      intro r parent
      rw [sameHeads] at parent
      exact (((Evolog.allHistories (ok.history _ _)).frontier r).mp parent).1
    · simpa [commit,here] using ok.history a b
  · intro a b
    by_cases here : a = q.key.repo ∧ b = q.change
    · rcases here with ⟨rfl,rfl⟩
      funext r
      exact propext (by simpa [commit,Publication.insert] using
        (Evolog.reconcile _ q.revision q.expected sameHeads r).symm)
    · simpa [commit,Publication.insert,here] using ok.frontier a b
  · intro a b r known
    by_cases here : a = q.key.repo ∧ b = q.change
    · rcases here with ⟨rfl,rfl⟩
      simp only [commit, and_self, if_true, Evolog.add] at known
      rcases known with old | eqRev
      · exact carry _ _ (ok.exactLog _ _ _ old)
      · subst r
        exact ⟨q.key,.head _,rfl⟩
    · exact carry _ _ (ok.exactLog a b r (by simpa [commit,here] using known))
  · exact fun a b r h => carry a r (ok.branches a b r h)

theorem tipUpdate (ok : Sound edge inside tree s) {a b r : Nat} (present : logged s.db a r) :
    Sound edge inside tree (tip s a b r) := by
  refine ⟨ok.publications,ok.rows,ok.sessionHistory,ok.history,ok.frontier,
    ok.exactLog,?_⟩
  intro repo name rev value
  by_cases here : repo = a ∧ name = b
  · rcases here with ⟨rfl,rfl⟩
    have same : r = rev := by simpa [tip] using value
    exact same ▸ present
  · exact ok.branches repo name rev (by simpa [tip,here] using value)

-- Online background moves preserve all active Packs and permanent roots.
theorem background (ok : Sound edge inside tree s) {w : World Nat P}
    (move : Step edge inside s.world w)
    (roots : ∀ b, s.world.idx.roots b → w.idx.roots b) :
    Sound edge inside tree {s with world := w} :=
  ⟨.background ok.publications move (fun _ _ _ h => roots _ h),ok.rows,
    ok.sessionHistory,ok.history,ok.frontier,ok.exactLog,ok.branches⟩

-- The vote is evaluated against current state. The signed facts, policies
-- and Scope digests beyond these projections remain trusted inputs.
structure Current (tree : Nat → Nat) (s : State P) (d : Land.Decision) (b old : Nat) : Prop where
  branch : s.tips d.facts.repo b = some old
  evolog : d.facts.log = s.logs d.facts.repo d.facts.change
  trees : d.facts.tree = tree
  time : d.ctx.now = s.ledger.now

variable {b old : Nat} {d : Land.Decision}

theorem deriveCut (ok : Sound edge inside tree s) (current : Current tree s d b old) :
    Decision.AtCut edge inside s.world s.db d old := by
  constructor
  · rw [current.trees]
    exact ok.publications
  · rw [current.evolog]
    exact ok.history _ _
  · intro r known
    rw [current.evolog] at known
    obtain ⟨k,loggedKey,_⟩ := ok.exactLog _ _ _ known
    exact ⟨k,loggedKey⟩
  · obtain ⟨k,loggedKey,_⟩ := ok.branches _ _ _ current.branch
    exact ⟨k,loggedKey⟩
  · rw [current.evolog]
    exact ok.frontier _ _

-- Model installation of an initial Branch from a published Revision as
-- a trusted bootstrap event. Subsequent movement requires a full Landing.
inductive Action (edge : Nat → Nat → Prop) (inside : P → Nat → Prop)
    (tree : Nat → Nat) : State P → State P → Prop where
  | hold (s) : Action edge inside tree s s
  | storage {s : State P} (t : World Nat P) (same : t.idx = s.world.idx)
      (physical : ∀ p, Physical.Move (key s.world p) (key t p))
      (capture : ∀ i, t.retained i → s.world.retained i ∨ i = snapshot s.world) :
      Action edge inside tree s {s with world := t}
  | seed {s : State P} (owner : Nat) (added : P → Prop)
      (staged : Install.ready s.world added owner) (online : s.world.idx.job = none) :
      Action edge inside tree s {s with world := Install.seed s.world added owner}
  | session {s : State P} {l : Session.Ledger Nat} (op : Session.Action s.ledger l) :
      Action edge inside tree s (sessions s l)
  | publish {s : State P} (req : Request) (r : Session.Row Nat) (new : P → Prop)
      (grant : Session.Authorized s.ledger req r)
      (unused : s.db.records req.key = none)
      (exactHeads : s.db.heads req.key.repo req.change = req.expected)
      (freshRev : ¬ logged s.db req.key.repo req.revision)
      (base : ∀ b, r.base b → s.world.idx.roots b)
      (supplied : ∀ b, Visit edge r.base (tree req.revision) b →
        Has inside new b ∨ Has inside s.world.idx.active b)
      (confirmed : Install.ready s.world new req.session) :
      Action edge inside tree s (commit s edge inside tree req r new)
  | bootstrap {s : State P} (a b r : Nat) (first : s.tips a b = none)
      (origin : logged s.db a r) : Action edge inside tree s (tip s a b r)
  | land {s : State P} (decision : Land.Decision) (branch old : Nat)
      (current : Current tree s decision branch old) (allowed : Land.Allows decision old) :
      Action edge inside tree s (tip s decision.facts.repo branch decision.final)

theorem preserve {t : State P} (ok : Sound edge inside tree s)
    (step : Action edge inside tree s t) : Sound edge inside tree t := by
  cases step with
  | hold => exact ok
  | storage t same physical capture =>
    exact background ok (.normal (by rw [same]; exact .hold _) physical capture)
      (by rw [same]; exact fun _ h => h)
  | seed _ _ ready online =>
    exact background ok (Install.seedStep ready online) (fun _ h => h)
  | session op => exact sessionUpdate ok op
  | publish _ _ _ grant unused heads freshRev base supplied confirmed =>
    exact commitUpdate ok grant unused heads freshRev base supplied confirmed
  | bootstrap _ _ _ _ origin => exact tipUpdate ok origin
  | land vote _ _ current allowed =>
    have head := (allowed.1.2.2.1 vote.final).mpr rfl
    rw [current.evolog] at head
    have known := ((Evolog.allHistories (ok.history _ _)).frontier _).mp head
    exact tipUpdate ok (ok.exactLog _ _ _ known.1)

inductive History (edge : Nat → Nat → Prop) (inside : P → Nat → Prop)
    (tree : Nat → Nat) : State P → Prop where
  | start : History edge inside tree boot
  | step {s t : State P} : History edge inside tree s → Action edge inside tree s t →
      History edge inside tree t

theorem always (h : History edge inside tree s) : Sound edge inside tree s := by
  induction h with
  | start => exact init
  | step _ act ih => exact preserve ih act

theorem branchReadable (h : History edge inside tree s)
    {repo : Nat} (visible : s.tips repo b = some old) :
    Decision.Bytes edge inside s.world (tree old) := by
  have inv := always h
  obtain ⟨k,event,_⟩ := inv.branches _ _ _ visible
  have joint := Joint.joint inv.publications
  exact fun _ path => readable joint.history (.inl ⟨_,joint.roots k _ event,path⟩)

theorem landSafe (h : History edge inside tree s) (current : Current tree s d b old)
    (allowed : Land.Allows d old) :
    History edge inside tree (tip s d.facts.repo b d.final) ∧
    Land.Justified d old ∧ Decision.Bytes edge inside s.world d.ctx.candidate ∧
    Decision.Bytes edge inside s.world d.ctx.base ∧
    (∃ start, Approval.Reviewed d.facts start ∧ Reach d.facts.log.parent d.final start ∧
      Decision.Bytes edge inside s.world (tree start)) := by
  have cut := deriveCut (always h) current
  obtain ⟨_,candidate,base,reviewed,_⟩ := Decision.landing cut allowed
  obtain ⟨a,ok,path,archive⟩ := reviewed
  rw [current.trees] at archive
  exact ⟨.step h (.land _ _ _ current allowed),(Land.exact _ _).mp allowed,candidate,base,
    a,ok,path,archive⟩

-- The witness Pack is the original key, even when a SeedPack also contains it.
theorem appendOnly (a : Action edge inside tree s t) (active : s.world.idx.active p) :
    t.world.idx.active p := by
  cases a with
  | storage _ same _ _ => simpa only [same] using active
  | seed => exact .inl active
  | publish => exact .inl active
  | hold | session | bootstrap | land => exact active

#print axioms init
#print axioms sessionUpdate
#print axioms commitUpdate
#print axioms tipUpdate
#print axioms background
#print axioms deriveCut
#print axioms preserve
#print axioms always
#print axioms branchReadable
#print axioms landSafe
#print axioms appendOnly
end Wvn.Service
