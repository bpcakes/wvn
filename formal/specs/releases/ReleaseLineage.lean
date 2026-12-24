import LandingGroup
import CheckHistory
import RetractionRange

/- PS-WIRE-LOG-05, PS-MUT-REL-01. Project one Repository and branch
   from the previously accepted frames. Preserve every landed row,
   including the interior of a batch. Evaluate a retraction against the
   prefix ending at expected_tip, before installing the new window. -/
namespace Wvn.ReleaseLineage
open WireCbor (Data)
open SequenceWire (Digest)
open LandingGroup (Branch Window)
open CheckHistory (History)
open RetractionRange (Binding)

abbrev Member := Digest × ByteArray

structure State where
  sequence : List Digest
  live : List Member
  paths : List (Digest × List Digest)

def empty : State := ⟨[],[],[]⟩

def interval (s : State) (r : Binding) :=
  s.sequence.dropWhile fun d => decide (d ≠ r.start)

def removal (s : State) (r : Binding) (scopes : List Digest) : Option (List Digest) := do
  let span := interval s r
  guard (RetractionRange.admitted r span scopes)
  return span

-- Exact affected-scope validation uses the unprojected check history.
-- Here the branch projection needs only the validated revision interval.
def removed (s : State) : Data → Option (List Digest)
  | .null => some []
  | v => do
    let r ← RetractionRange.parse (← JournalCbor.encodeAt 32 v)
    removal s r r.change.scopes

def publish (s : State) (drop : List Digest) (rows : List Member) : State :=
  ⟨s.sequence ++ rows.map Prod.fst,
    (s.live.filter fun pair => decide (pair.1 ∉ drop)) ++ rows,s.paths⟩

-- Track paths through the immutable base_revision links in every
-- accepted window of this Repository. A fork inherits its history
-- through its actual base only. Its release index starts empty.
def origin (s : State) : Option Digest → Option (List Digest)
  | none => some []
  | some d => s.paths.lookup d

def index (pre : List Digest) (rows : List Digest) :=
  rows.zipIdx.map fun (d,i) => (d,pre ++ rows.take (i+1))

def observe (b : Branch) (s : State) (w : Window) (ret : Data) (raw : ByteArray) : Option State := do
  let first ← w.rows.head?
  let pre ← origin s first.base
  let remembered := index pre (w.rows.map LandingGroup.Row.revision) ++ s.paths
  if w.branch ≠ b then return {s with paths := remembered}
  guard (w.prior.map LandingGroup.Tip.revision = s.sequence.getLast? ∧
    (w.prior.isSome → pre = s.sequence))
  let drop ← removed s ret
  guard (drop.isEmpty || (w.prior.isSome && w.rows.length == 1))
  let here := {s with paths := remembered, sequence := pre}
  return publish here drop (w.rows.map fun row => (row.revision,raw))

def advance (b : Branch) (s : State) (e : Data) : Option State := do
  let .array [.text repo,.nat 17,.array [_,.array [_,_,_,_,_,_,_,_,_,_,_,ret],_,_,_,_,_]] := e
    | return s
  if repo ≠ b.1 then return s
  observe b s (← LandingGroup.unpack e) ret (← JournalCbor.encodeAt 32 e)

theorem fork (yes : observe b s w ret raw = some t) (here : w.branch = b)
    (first : w.rows.head? = some x) (base : x.base = some d) :
    ∃ pre, s.paths.lookup d = some pre ∧
      t.sequence = pre ++ w.rows.map LandingGroup.Row.revision := by
  simp [observe,first,base,origin,here,guard,Option.bind_eq_some_iff] at yes
  obtain ⟨pre,hit,_,_,_,_,rfl⟩ := yes
  exact ⟨_,hit,by simp [publish,Function.comp_def]⟩

theorem foreign (yes : observe b s w ret raw = some t) (other : w.branch ≠ b) :
    t.sequence = s.sequence ∧ t.live = s.live := by
  simp [observe,other,Option.bind_eq_some_iff] at yes
  obtain ⟨_,_,_,_,rfl⟩ := yes
  exact ⟨rfl,rfl⟩

def state (h : History) (b : Branch) :=
  LogReplay.replay (advance b) empty (h.flatMap CheckHistory.Block.slots)

def present (h : History) (b : Branch) (k : Member) :=
  (state h b).any fun s => s.live.any (fun m => decide (k.1 = m.1 ∧ k.2.data = m.2.data))

theorem inclusive (ok : removal s r scopes = some xs) :
    xs = interval s r ∧ xs.head? = some r.start ∧
    RetractEpoch.covers r.change scopes = true ∧
    RetractionRange.admitted r xs scopes = true := by
  simp [removal,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨a,rfl⟩ := ok
  have yes := RetractionRange.scopeCut a
  exact ⟨rfl,yes.1,yes.2,a⟩

theorem overlong (ok : removal s r scopes = some xs) (cap : 65536 < xs.length)
    :
    r.change.all = true ∧ r.change.scopes = [] ∧ r.tips.length = 2 := by
  have g := RetractionRange.global cap (inclusive ok).2.2.2
  exact ⟨g.1,g.2.1,g.2.2.1⟩

theorem eligibility :
    k ∈ (publish s dropped rows).live ↔
      (k ∈ s.live ∧ k.1 ∉ dropped) ∨ k ∈ rows := by simp [publish]

theorem advanced (yes : k ∈ s.live) (rows : List Member) :
    k ∈ (publish s [] rows).live :=
  eligibility.mpr (.inl ⟨yes,by simp⟩)

theorem withdrawn (ok : removal s r scopes = some xs)
    (hit : k.1 ∈ interval s r) (old : k ∉ rows) :
    k ∉ (publish s xs rows).live := by
  rw [← (inclusive ok).1] at hit
  exact fun m => (eligibility.mp m).elim (fun p => p.2 hit) old

theorem recorded (ok : present h b k = true) :
    ∃ s, state h b = some s ∧ k ∈ s.live := by
  simp only [present,Option.any_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨s,run,⟨a,⟨bs⟩⟩,m,h1,h2⟩ := ok
  obtain ⟨u,⟨ys⟩⟩ := k
  change u = a at h1
  change ys = bs at h2
  exact ⟨s,run,h1.symm ▸ h2.symm ▸ m⟩

theorem trace (ok : LogReplay.replay (advance b) s es = some t)
    (mem : k ∈ t.live) : k ∈ s.live ∨
    ∃ e ∈ es, ∃ w, LandingGroup.unpack e = some w ∧ w.branch = b ∧
      JournalCbor.encodeAt 32 e = some k.2 ∧ ∃ x ∈ w.rows, x.revision = k.1 := by
  induction es generalizing s with
  | nil => simp [LogReplay.replay] at ok; exact .inl (ok.symm ▸ mem)
  | cons e es ih =>
    rw [show e :: es = [e] ++ es from rfl,LogReplay.append,Option.bind_eq_some_iff] at ok
    obtain ⟨m,step,tail⟩ := ok
    rcases ih tail with prev|⟨a,ma,evidence⟩
    · change advance b s e = some m at step
      unfold advance at step
      split at step
      · split at step
        · simp at step; exact .inl (step.symm ▸ prev)
        · simp [Option.bind_eq_some_iff] at step
          obtain ⟨w,unpacked,bs,raw,seen⟩ := step
          by_cases branch : w.branch = b
          · simp [observe,branch,guard,Option.bind_eq_some_iff] at seen
            obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := seen
            rcases eligibility.mp prev with left|right
            · exact .inl left.1
            · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp right
              exact .inr ⟨_,List.Mem.head _,w,unpacked,branch,raw,x,mx,rfl⟩
          · rw [(foreign seen branch).2] at prev
            exact .inl prev
      · simp at step; exact .inl (step.symm ▸ prev)
    · exact .inr ⟨a,List.mem_cons_of_mem _ ma,evidence⟩

theorem witness (ok : present h b k = true) :
    ∃ block ∈ h, ∃ e ∈ block.slots, ∃ w, LandingGroup.unpack e = some w ∧ w.branch = b ∧
      JournalCbor.encodeAt 32 e = some k.2 ∧ ∃ x ∈ w.rows, x.revision = k.1 := by
  obtain ⟨s,run,mem⟩ := recorded ok
  obtain yes|⟨e,em,u⟩ := trace run mem
  · simp [empty] at yes
  obtain ⟨block,hm,hit⟩ := List.mem_flatMap.mp em
  exact ⟨block,hm,e,hit,u⟩

#print axioms inclusive
#print axioms overlong
#print axioms eligibility
#print axioms advanced
#print axioms withdrawn
#print axioms fork
#print axioms foreign
#print axioms recorded
#print axioms trace
#print axioms witness

end Wvn.ReleaseLineage
