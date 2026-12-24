import ProjectionCapacity
import ExportBytes
/- sharded WIRE-READ-02 with null for root. A trusted stream context binds the caller and the commitment
   to the projected bytes. No unprojected content digest is needed. -/
namespace Wvn.ProjectedStream
open WireCbor
abbrev Bytes := List UInt8
def maxPart := 8388608
def maxTotal := 134217728

structure Header where
  path : Option String
  direct : Bool
  total : Nat
  digest : ByteArray
  deriving DecidableEq

def pathField (h : Header) := field (h.path.map Data.text)

def valid (h : Header) :=
  h.path.all (fun s => (RepoPath.normalized s.toUTF8).isSome) &&
    decide (0 < h.total ∧ h.total ≤ maxTotal ∧ h.digest.size = 32)

theorem root : pathField h = .null ↔ h.path = none := by
  cases h with
  | mk path d n digest => cases path <;> simp [pathField,field]

theorem noEmpty (ok : valid h = true) : h.path ≠ some "" := by
  intro empty
  have wrong : (RepoPath.normalized "".toUTF8).isSome = false := by decide
  simp [valid,empty,wrong] at ok

structure Part where
  header : Header
  offset : Nat
  payload : Bytes
  deriving DecidableEq

def wire (p : Part) : Data := .array [.nat 1,pathField p.header,.flag p.header.direct,
  .nat p.header.total,.bytes p.header.digest,.nat p.offset,.bytes (ByteArray.mk p.payload.toArray)]

def fields : Data → Option Part
  | .array [.nat 1,.null,.flag z,.nat n,.bytes d,.nat pos,.bytes raw] =>
    some ⟨⟨none,z,n,d⟩,pos,raw.data.toList⟩
  | .array [.nat 1,.text path,.flag z,.nat n,.bytes d,.nat pos,.bytes raw] =>
    some ⟨⟨some path,z,n,d⟩,pos,raw.data.toList⟩
  | _ => none

theorem codec (p : Part) : fields (wire p) = some p := by
  rcases p with ⟨⟨path,z,n,d⟩,offset,bytes⟩
  cases path <;> simp [fields,wire,pathField,field]

theorem inverse (ok : fields x = some p) : wire p = x := by
  unfold fields at ok
  split at ok
  · obtain rfl := Option.some.inj ok
    simp [wire,pathField,field]
  · obtain rfl := Option.some.inj ok
    simp [wire,pathField,field]
  · contradiction

def parse (raw : ByteArray) : Option Part :=
  (ProtocolCbor.read raw).bind fields

theorem canonical : parse raw = some p ↔ ProtocolCbor.Canonical raw (wire p) := by
  simp only [parse,Option.bind_eq_some_iff,←ProtocolCbor.exact]
  constructor
  · rintro ⟨x,yes,ok⟩
    rw [inverse ok]
    exact yes
  · intro yes
    exact ⟨_,yes,codec p⟩

def start (p : Part) (h : Header) (n cap : Nat) :=
  decide (p.header = h ∧ p.offset = n ∧ n < h.total ∧
          p.payload.length = min cap (h.total - n))

def contiguous (cap : Nat) (h : Header) (n : Nat) : List Part → Bool
  | [] => decide (n = h.total)
  | p :: ps => start p h n cap && contiguous cap h (n + p.payload.length) ps

def flatten (ps : List Part) := (ps.map Part.payload).flatten

theorem lengths (eq : contiguous cap h n ps = true) :
    n + (flatten ps).length = h.total := by
  induction ps generalizing n with
  | nil => simpa [flatten,contiguous] using eq
  | cons p ps ih =>
    obtain ⟨_,rest⟩ := Bool.and_eq_true _ _ |>.mp eq
    simpa [flatten,Nat.add_assoc] using ih rest

theorem endpoints (head : contiguous cap h n (p :: ps) = true) :
    p.offset = n ∧ p.header = h ∧ n < h.total ∧
    p.payload.length = min cap (h.total - n) ∧ n + p.payload.length ≤ h.total := by
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp head).1
  exact ⟨b,a,c,d,by omega⟩

theorem everyPart (ok : contiguous cap h n ps = true) (pos : 0 < cap)
    (bound : cap ≤ maxPart) (hit : p ∈ ps) :
    p.header = h ∧ n ≤ p.offset ∧ p.offset + p.payload.length ≤ h.total ∧
    0 < p.payload.length ∧ (ByteArray.mk p.payload.toArray).size ≤ maxBlob := by
  induction ps generalizing n with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp hit with rfl|later
    · obtain ⟨rfl,same,lt,len,limit⟩ := endpoints ok
      refine ⟨same,Nat.le_refl _,limit,by omega,?_⟩
      simp [ByteArray.size]
      unfold maxBlob
      unfold maxPart at bound
      omega
    · obtain ⟨a,b,c⟩ := ih (Bool.and_eq_true _ _ |>.mp ok).2 later
      exact ⟨a,by omega,c⟩

theorem properPrefix (ok : contiguous cap h n (xs ++ p :: ps) = true) :
    contiguous cap h n xs = false := by
  induction xs generalizing n with
  | nil => simp [contiguous,Nat.ne_of_lt (endpoints ok).2.2.1]
  | cons x xs ih =>
    have step := Bool.and_eq_true _ _ |>.mp ok
    simp [contiguous,ih step.2]

theorem repeatPart (pos : 0 < cap) :
    contiguous cap h n (p :: p :: ps) = false := by
  apply Bool.eq_false_iff.mpr
  intro both
  have a := endpoints both
  have b := endpoints (Bool.and_eq_true _ _ |>.mp both).2
  omega

def divide (cap : Nat) (h : Header) : Nat → Nat → Bytes → List Part
  | 0,_,_ => []
  | f+1,n,bs =>
    if bs.isEmpty then []
    else ⟨h,n,bs.take cap⟩ :: divide cap h f (n + cap) (bs.drop cap)

theorem divided (f : Nat) (n : Nat) (bs : Bytes)
    (room : bs.length ≤ f * cap) (total : n + bs.length = h.total) :
    contiguous cap h n (divide cap h f n bs) = true ∧
    flatten (divide cap h f n bs) = bs := by
  induction f generalizing bs n with
  | zero =>
    have e : bs = [] := by simpa using room
    subst bs
    simp_all [divide,contiguous,flatten]
  | succ f ih =>
    rw [divide]
    split
    · rename_i empty
      have e : bs = [] := by simpa using empty
      subst bs
      simp_all [contiguous,flatten]
    · rename_i ne
      have gt : 0 < bs.length := List.length_pos_iff.mpr (by simpa using ne)
      have head : start ⟨h,n,bs.take cap⟩ h n cap = true := by
        simp [start,←total,gt]
      simp only [contiguous,head,Bool.true_and,List.length_take,flatten,List.map_cons,List.flatten_cons]
      rw [Nat.succ_mul] at room
      have rest := ih (n + min cap bs.length) (bs.drop cap)
        (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega)
      have same : divide cap h f (n+cap) (bs.drop cap) =
          divide cap h f (n+min cap bs.length) (bs.drop cap) := by
        by_cases short : cap ≤ bs.length
        · rw [Nat.min_eq_left short]
        · rw [List.drop_eq_nil_of_le (by omega)]
          cases f <;> simp [divide]
      rw [same]
      exact ⟨rest.1,by simpa [flatten] using
        (congrArg (fun tail => bs.take cap ++ tail) rest.2).trans (List.take_append_drop cap bs)⟩

def publish (h : Header) (bytes : Bytes) := divide maxPart h 16 0 bytes

def finish (verify : Header → Bytes → Bool) (cap : Nat) (h : Header)
    (ps : List Part) : Option Bytes := do
  guard (valid h ∧ 0 < cap ∧ cap ≤ maxPart ∧ contiguous cap h 0 ps)
  let result := flatten ps
  guard (verify h result)
  return result

theorem roundtrip (ok : valid h = true) (len : bs.length = h.total)
    (verified : check h bs = true) :
    finish check maxPart h (publish h bs) = some bs := by
  have bound : bs.length ≤ 16 * maxPart := by
    obtain ⟨_,_,sz,_⟩ := (show _ ∧ 0 < h.total ∧ h.total ≤ maxTotal ∧ h.digest.size = 32 from
      by simpa [valid] using ok)
    rw [len]
    exact sz
  have e := divided (cap := maxPart) (h := h) 16 0 bs bound (by simp [len])
  simp [publish,finish,guard,ok,e.1,e.2,verified,show 0 < maxPart by decide]

theorem exact (done : finish check cap h ps = some result) :
    valid h = true ∧ check h result = true ∧ result = flatten ps ∧ result.length = h.total ∧
    ∀ p ∈ ps, p.header = h ∧ p.offset + p.payload.length ≤ h.total ∧
      0 < p.payload.length ∧ (ByteArray.mk p.payload.toArray).size ≤ maxBlob := by
  simp [finish,guard,Option.bind_eq_some_iff] at done
  obtain ⟨⟨good,pos,bound,ok⟩,matchId,rfl⟩ := done
  refine ⟨good,matchId,rfl,by simpa using lengths ok,?_⟩
  intro p mem
  obtain ⟨a,_,b⟩ := everyPart ok pos bound mem
  exact ⟨a,b⟩

theorem authentic (sound : ∀ bytes, check h bytes = true → bytes = authorized)
    (done : finish check cap h ps = some result) : result = authorized :=
  sound _ (exact done).2.1

theorem noTruncation (done : finish check cap h (xs ++ p :: ps) = some result) :
    finish check cap h xs = none := by
  simp [finish,guard,Option.bind_eq_some_iff] at done
  have no := properPrefix done.1.2.2.2
  simp [finish,guard,no,failure]

theorem fromPrivateIntervals (done : finish check cap h ps = some result)
    (cuts : ExportBytes.Intervals i s t data (ps.map Part.payload) v)
    (pin : ReaderPins.live s i epoch) (before : ReaderPins.Trace s mid)
    (after : ReaderPins.Trace mid v.pins) :
    result = data ∧ ReaderPins.live mid i epoch ∧ s.now ≤ mid.now ∧ mid.now ≤ t.now := by
  have same := (ExportBytes.joined cuts).2.2.1
  exact ⟨(exact done).2.2.1.trans same,ExportBytes.continuousCopy cuts pin before after⟩

theorem cancelled (cancel : v.cancelled = true) :
    ExportBytes.released i v bs = none := by
  apply ExportBytes.privateUntilCommit
  exact .inr (.inl (fun h => by simp [ExportCommit.Current,cancel] at h))

def packets (r : ProjectionWire.Request) (encode : List Nat → Bytes) (digest : Bytes → ByteArray)
    (path : Option String) (raw : Bytes) (s : ProjectionWire.Snapshot) :=
  let (direct,bs) := ProjectionWire.render r encode raw s
  (publish ⟨path,direct,bs.length,digest bs⟩ bs).map wire

theorem hidden (equal : a.visible = b.visible)
    (stable : ProjectionWire.eligible r = true → raw = raw') :
    packets r fn digest path raw a = packets r fn digest path raw' b := by
  simp only [packets,ProjectionWire.independent equal stable (fn := fn)]

#print axioms root
#print axioms noEmpty
#print axioms codec
#print axioms inverse
#print axioms canonical
#print axioms lengths
#print axioms endpoints
#print axioms everyPart
#print axioms properPrefix
#print axioms repeatPart
#print axioms divided
#print axioms roundtrip
#print axioms exact
#print axioms authentic
#print axioms noTruncation
#print axioms fromPrivateIntervals
#print axioms cancelled
#print axioms hidden
end Wvn.ProjectedStream
