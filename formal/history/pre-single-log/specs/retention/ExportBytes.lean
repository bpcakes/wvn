import ExportCommit
import ReadWire
/- sharded MUT-S07-01. Join per-interval group commits to the cut proof.
   A Pack can span arbitrarily many intervals. The final seal is a
   separate renewal after the copying sequence, even on an empty cut. -/
namespace Wvn.ExportBytes
open ReaderPins PrivateRead ExportCommit Copy Store Graph
open JournalFrame (maxSQL)
abbrev Bytes := List UInt8

def released (i : Nat) (v : View) (b : Bytes) : Option (Table × Bytes) := do
  guard (v.bytes = b.length)
  return (← release i v,b)

theorem each (ok : released i v b = some (u,out)) :
    release i v = some u ∧ out = b ∧ v.bytes = b.length ∧ b.length ≤ 16777216 ∧
    Current v ∧ Committed v := by
  simp [released,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨len,_,rel,rfl,rfl⟩ := ok
  exact ⟨rel,rfl,len,len ▸ (cap rel).2,(exact.mp rel).2.1,(exact.mp rel).2.2.1⟩

theorem privateUntilCommit {v : View} (b : Bytes)
    (bad : ¬Committed v ∨ ¬Current v ∨ 16777216 < b.length ∨ v.bytes ≠ b.length) :
    released i v b = none := by
  cases h : released i v b with
  | none => rfl
  | some p =>
    obtain ⟨t,out⟩ := p
    obtain ⟨_,_,len,sz,current,committed⟩ := each h
    grind

theorem concatenate (a : Trace s t) (b : Trace t u) : Trace s u := by
  induction b with
  | start => exact a
  | next _ step ih => exact .next ih step

inductive Intervals (i : Nat) (s : Table) :
    Table → Bytes → List Bytes → View → Prop where
  | only {v : View} (prior : Trace s v.pins) (cert : released i v b = some (u,out)) :
      Intervals i s u b [out] v
  | more {v : View} (run : Intervals i s t data parts last) (prior : Trace t v.pins)
      (cert : released i v b = some (u,out)) :
      Intervals i s u (data ++ b) (parts ++ [out]) v

theorem joined (h : Intervals i s t data parts v) :
    Trace s v.pins ∧ release i v = some t ∧
      parts.flatten = data ∧ ∀ x ∈ parts, x.length ≤ 16777216 := by
  induction h with
  | only prior cert =>
    obtain ⟨rel,rfl,_,bound,_⟩ := each cert
    exact ⟨prior,rel,by simp,by simp [bound]⟩
  | more _ prior cert ih =>
    obtain ⟨hist,auth,eq,sizes⟩ := ih
    obtain ⟨rel,rfl,_,bound,_⟩ := each cert
    refine ⟨concatenate (.next hist (.extend _ _ _ (ExportCommit.exact.mp auth).2.2.2)) prior,rel,by simp [eq],?_⟩
    intro x h
    simp only [List.mem_append,List.mem_singleton] at h
    rcases h with hit | rfl
    · exact sizes x hit
    · exact bound

theorem continuousCopy (h : Intervals i s t data parts v) (start : live s i epoch)
    (l : Trace s mid) (r : Trace mid v.pins) : live mid i epoch ∧ s.now ≤ mid.now ∧ mid.now ≤ t.now :=
  continuous (interval start (joined h).1 (joined h).2.1) l r

variable {M P : Type} {s : World M P} {child : M → M → Prop} {inside : P → M → Prop}
variable {source : P → Bytes} {i epoch : Nat}

inductive Files (i epoch : Nat) (s : World M P) (source : P → Bytes) :
    Table → Progress P Bytes → Prop where
  | init {t : Table} (fresh : t.rows i = .unused) (alive : t.now < e) (bounded : e < maxSQL) :
      Files i epoch s source (put t i (.issued ⟨epoch,e⟩)) (initial t.now e)
  | copy {v : View} (prev : Files i epoch s source a p) (key : P)
      (listed : s.idx.active key) (io : Intervals i a u (source key) parts v) :
      Files i epoch s source u (add p key parts.flatten v.pins.now v.expiry)

theorem stages (h : Files i epoch s source t p) : Staged i epoch s source t p := by
  induction h with
  | init fresh alive bounded => exact .takeCut fresh alive bounded
  | copy _ key listed io ih =>
    obtain ⟨history,cert,bytes,_⟩ := joined io
    rw [bytes]
    exact .copy ih history cert key listed

theorem standalone (history : Store.History child inside s)
    (copied : Files i epoch s source t p) (enumerated : Final (snapshot s) p)
    {v : View} (pending : Trace t v.pins) (last : release i v = some u) (flushed : done f = true) :
    (∀ k, s.idx.active k ↔ p.copied k = some (source k)) ∧
    (∀ m, From child s.idx.roots m → ∃ k, inside k m ∧ p.copied k = some (source k)) ∧
    (∀ mid, Trace t mid → Trace mid v.pins → live mid i epoch) ∧ Current v ∧ Committed v ∧
    f.stagingParent = true ∧ f.completeParent = true := by
  obtain ⟨keys,closure,continuity,now,group,_,_,_,_,_,durable⟩ :=
    complete history ⟨stages copied,enumerated,pending,last,flushed⟩
  exact ⟨keys,closure,continuity,now,group,durable⟩

def checkedView (v : View) (verify : TokenWire.Verify) (auth : TokenWire.Live) (req : ReadWire.Use)
    (caller ticket : ByteArray) : View :=
  {v with permitted := decide (req.now = v.pins.now) && ReadWire.redeem verify auth req caller ticket}

theorem currentRead
    (ok : released i (checkedView v verify auth req caller ticket) bytes = some (t,out)) :
    req.now = v.pins.now ∧ ReadWire.redeem verify auth req caller ticket = true ∧
    out = bytes ∧ bytes.length ≤ 16777216 ∧ Committed v := by
  obtain ⟨_,eq,_,sz,current,comm⟩ := each ok
  have yes := current.2.2.1
  simp only [checkedView,Bool.and_eq_true,decide_eq_true_eq] at yes
  exact ⟨yes.1,yes.2,eq,sz,comm⟩

#print axioms each
#print axioms privateUntilCommit
#print axioms concatenate
#print axioms joined
#print axioms continuousCopy
#print axioms stages
#print axioms standalone
#print axioms currentRead
end Wvn.ExportBytes
