import CheckedFrame
import RunnerPrefix
import RetractEpoch

/- PS-PROJ-05. Derive time, authorizations, revocations and counter
   coordinates from a supplied ADMITTED log prefix. Writer signatures,
   the hash chain, slot admission, affected-set completeness and the
   physical history at each slot are separate premises. The projection
   keeps the full ordinal and slot, even in a co-framed settlement. -/
namespace Wvn.CheckHistory
open WireCbor (Data)
open SequenceWire (Digest)
open ReceiptCut (Entry)
open ReceiptRule (Enrollment)
open RetractEpoch (Counts Change)
open RunnerPrefix (Fact)

structure Block where
  head : CheckedFrame.Fields
  slots : List Data
  grants : RunnerPrefix.Log
  changes : List (String × Change)

def auth (i : Nat) (e : Data) : Option RunnerPrefix.Log := do
  let .array [_,.nat tag,body] := e | none
  if tag < 2 || 8 < tag then return []
  let .array [.array [.bytes bs,_,_]] := body | none
  RunnerPrefix.extract i tag bs

def taint : Data → Option (List (String × Change))
  | .array [.text repo,.nat 20,_] => some [(repo,⟨true,[]⟩)]
  | .array [.text repo,.nat 17,.array [_,.array [_,_,_,_,_,_,_,_,_,_,_,x],_,_,_,_,_]] => do
    match x with
    | .null => return []
    | _ =>
      let c ← RetractEpoch.parse x
      guard (RetractEpoch.covers c c.scopes)
      return [(repo,c)]
  | .array [_,.nat t,_] => if t = 20 ∨ t = 17 then none else some []
  | _ => none

def block (i : Nat) (bs : ByteArray) : Option Block := do
  let p ← LogSchemas.parts bs
  let h ← CheckedFrame.extract p.head
  guard (h.ordinal = i)
  let fs ← p.entries.mapM (auth i)
  let cs ← p.entries.mapM taint
  return ⟨h,p.entries,fs.flatten,cs.flatten⟩

abbrev History := List Block
abbrev Position := Nat × Nat

def read : Nat → List ByteArray → Option History
  | _,[] => some []
  | i,x::xs => return (← block i x) :: (← read (i+1) xs)

def facts (h : History) := h.flatMap Block.grants
def edits (h : History) (repo : String) :=
  (h.flatMap Block.changes).filterMap fun c => if c.1 = repo then some c.2 else none

def counts (h : History) (repo : String) (k : Digest) :=
  LogReplay.replay (fun s c => RetractEpoch.update s c k) (Counts.mk 0 0) (edits h repo)

def rawAt (h : History) (p : Position) (bs : ByteArray) :=
  (h[p.1]?).any fun b =>
    (b.slots[p.2]?).any fun x => RecordEquality.agrees bs x

def recorded (h : History) (p : Position) (e : Entry) :=
  rawAt h p e.raw && (h[p.1]?).any fun b =>
    decide (b.head.clock = e.recorded ∧ b.head.epoch = e.epoch)

def current (h : History) (n : Nat) :=
  decide (n < LogBounds.M-100000000) && h.all (fun b => decide (b.head.clock ≤ n))

theorem decoded (ok : block i raw = some b) :
    ∃ p fs cs, LogSchemas.parts raw = some p ∧ CheckedFrame.extract p.head = some b.head ∧
      b.head.ordinal = i ∧ b.slots = p.entries ∧ p.entries.mapM (auth i) = some fs ∧
      p.entries.mapM taint = some cs ∧ b.grants = fs.flatten ∧ b.changes = cs.flatten := by
  simp [block,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨p,h,head,fields,eq,fs,keys,cs,updates,rfl⟩ := ok
  exact ⟨_,_,_,h,fields,eq,rfl,keys,updates,rfl,rfl⟩

theorem projected (ok : read i xs = some h) :
    h.length = xs.length ∧ ∀ j b, h[j]? = some b →
      ∃ raw, xs[j]? = some raw ∧ block (i+j) raw = some b := by
  induction xs generalizing i h with
  | nil => simp [read] at ok; simp [ok]
  | cons x xs ih =>
    simp [read,Option.bind_eq_some_iff] at ok
    obtain ⟨b,one,ys,many,rfl⟩ := ok
    obtain ⟨len,more⟩ := ih many
    refine ⟨by simp [len],?_⟩
    rintro (_|j) y hit
    · simp at hit
      exact ⟨x,rfl,by rw [← hit]; exact one⟩
    · obtain ⟨bs,atIndex,part⟩ := more j y (by simpa using hit)
      exact ⟨bs,by simpa using atIndex,by simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using part⟩

theorem original (ok : rawAt h p raw = true) :
    p.1 < h.length ∧ ∃ b x, h[p.1]? = some b ∧ b.slots[p.2]? = some x ∧
      RecordCbor.decode raw = some x := by
  simp only [rawAt,Option.any_eq_true,RecordEquality.matchesIff] at ok
  obtain ⟨b,hit,x,slot,read⟩ := ok
  obtain ⟨lim,_⟩ := List.getElem?_eq_some_iff.mp hit
  exact ⟨lim,_,_,hit,slot,read⟩

theorem anchored (before : read 0 xs = some h) (ok : recorded h p e = true) :
    p.1 < xs.length ∧ ∃ bs s f x,
      xs[p.1]? = some bs ∧ LogSchemas.parts bs = some s ∧
      CheckedFrame.extract s.head = some f ∧ f.ordinal = p.1 ∧ f.clock = e.recorded ∧
      f.epoch = e.epoch ∧ s.entries[p.2]? = some x ∧ RecordCbor.decode e.raw = some x := by
  obtain ⟨same,clock⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lim,b,x,atFrame,atSlot,value⟩ := original same
  simp only [atFrame,Option.any_some,decide_eq_true_eq] at clock
  obtain ⟨len,fromRaw⟩ := projected before
  obtain ⟨bs,atBytes,body⟩ := fromRaw _ _ atFrame
  obtain ⟨s,_,_,wire,hdr,ord,slots,_⟩ := decoded body
  rw [slots] at atSlot
  exact ⟨len ▸ lim,_,_,_,_,atBytes,wire,hdr,by simpa using ord,clock.1,clock.2,atSlot,value⟩

theorem append (xs ys : History) : edits (xs ++ ys) repo = edits xs repo ++ edits ys repo := by
  simp [edits]

def tally (cs : List Change) (k : Digest) :=
  (cs.filter fun c => c.all || decide (k ∈ c.scopes)).length

theorem sum (ok : LogReplay.replay (fun s c => RetractEpoch.update s c k) u cs = some t) :
    RetractEpoch.total t = RetractEpoch.total u + tally cs k := by
  induction cs generalizing u with
  | nil => cases ok; rfl
  | cons x xs ih =>
    obtain ⟨v,h,tail⟩ := LogReplay.committedPrefixes _ u t (before := [x]) (after := xs) ok
    have eq := (RetractEpoch.exact (show RetractEpoch.update u x k = some v from h)).2
    rw [ih tail,eq]
    by_cases hit : x.all = true ∨ k ∈ x.scopes
    · simp only [tally, List.filter_cons, Bool.or_eq_true,decide_eq_true_eq,hit,if_true,List.length_cons]
      omega
    · simp only [tally, List.filter_cons, Bool.or_eq_true,decide_eq_true_eq,hit,if_false]
      omega

theorem snapshot (ok : counts h repo k = some t) :
    RetractEpoch.total t = tally (edits h repo) k := by simpa [RetractEpoch.total] using sum ok

theorem stale (ok : counts (xs ++ ys) repo k = some t) (pre : counts xs repo k = some u)
    (e : c ∈ edits ys repo) (hit : c.all = true ∨ k ∈ c.scopes) :
    RetractEpoch.total u < RetractEpoch.total t := by
  rw [snapshot ok,snapshot pre,append]
  have yes : c ∈ (edits ys repo).filter (fun a => a.all || decide (k ∈ a.scopes)) :=
    List.mem_filter.mpr ⟨e,by simpa using hit⟩
  simp only [tally,List.filter_append,List.length_append]
  exact Nat.lt_add_of_pos_right (List.length_pos_of_mem yes)

#print axioms decoded
#print axioms projected
#print axioms original
#print axioms anchored
#print axioms append
#print axioms sum
#print axioms snapshot
#print axioms stale

end Wvn.CheckHistory
