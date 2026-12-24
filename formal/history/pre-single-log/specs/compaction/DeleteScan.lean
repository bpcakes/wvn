import DeleteInventory
import LocalNames
/- sharded WIRE-DEL-01, sharded MUT-GC-01. Enumerate the immutable delete log.
   Each attempted transmission has its own intent. Even an earlier
   attempt without a matching done record keeps a physical key fenced. -/
namespace Wvn.DeleteScan
open DeleteInventory WireCbor

def nibble (xs : List Nat) := String.mk (xs.map Char.ofNat)

def repository (localDisk : Bool) (id : String) : List String :=
  if localDisk then
    let pair := LocalNames.stored id
    [nibble pair.1,nibble pair.2]
  else [id]

def address (localDisk complete : Bool) (a : Attempt) : List String :=
  ["authority","deletes"] ++ repository localDisk a.repo ++
    [PackWire.dir a.kind,a.incarnation,a.attempt ++ (if complete then ".done.cbor" else ".intent.cbor")]

theorem sameGrammar (a : Attempt) :
    address false false a = journal a ∧ address false true a = doneKey a := ⟨rfl,rfl⟩

theorem decoded {xs : List Nat} (ok : LocalNames.Safe xs) :
    (nibble xs).toList.map Char.toNat = xs := by
  change (xs.map Char.ofNat).map Char.toNat = xs
  rw [List.map_map]
  refine Eq.trans ?_ (List.map_id _)
  apply List.map_congr_left
  intro x hx
  have bound := ok.2.2.1 x hx
  have valid : Nat.isValidChar x := Or.inl (by omega)
  change (Char.ofNat x).toNat = x
  simp [Char.ofNat,valid,Char.ofNatAux,Char.toNat]

theorem invert {r : String} (ok : WireFields.identifier true r = true) :
    let pair := LocalNames.stored r
    LocalNames.restore ((nibble pair.1).toList.map Char.toNat)
      ((nibble pair.2).toList.map Char.toNat) = r.toUTF8.data.toList := by
  have ⟨a,b⟩ := LocalNames.legal ok
  have l : LocalNames.Safe (LocalNames.stored r).1 := by
    simpa [LocalNames.stored,a.2.2.2]
  have h : LocalNames.Safe (LocalNames.stored r).2 := by
    simpa [LocalNames.stored,b.2.2.2]
  simp only [decoded l,decoded h,LocalNames.asBytes ok]

theorem exactName (l : WireFields.identifier true x = true)
    (r : WireFields.identifier true y = true)
    (h : repository localDisk x = repository localDisk y) :
    x.toUTF8.data.toList = y.toUTF8.data.toList := by
  cases localDisk with
  | false => simp [repository] at h; rw [h]
  | true =>
    simp [repository] at h
    rw [←invert l,←invert r]
    rw [h.1,h.2]

structure Object where
  path : List String
  bytes : ByteArray

def origin (disk : Bool) (x : Object) : Option Attempt := do
  let a ← parse x.bytes
  guard (x.path = address disk false a)
  return a

def confirms (disk : Bool) (a : Attempt) (x : Object) :=
  decide (x.path = address disk true a) && (ProtocolCbor.read x.bytes).any
    (PackWire.matched a.intent)

def recognized (disk : Bool) (x : Object) (rows : List Object) :=
  (origin disk x).isSome || rows.any (fun y => (origin disk y).any fun a => confirms disk a x)

def checked (disk : Bool) (rows : List Object) :=
  decide (rows.map Object.path).Nodup && rows.all (fun r => recognized disk r rows)

def unsettled (disk : Bool) (rows : List Object) (p : String) :=
  rows.any fun x => (origin disk x).any fun a =>
    decide (p = a.physical) && !rows.any (confirms disk a)

-- Reject inconsistent listings and unpaired completions. A failed
-- scan has no permission to reopen, even for an unrelated key.
def recover (disk : Bool) (pages : List (List Object)) (p : String) : Option Bool := do
  let rows := pages.flatten
  guard (checked disk rows)
  return unsettled disk rows p

theorem provenance (h : origin disk x = some a) :
    x.path = address disk false a ∧ ProtocolCbor.Canonical x.bytes a.intent ∧
    PackWire.intent a.intent = true ∧ (a.kind = 1 ∨ a.kind = 2) := by
  unfold origin at h
  obtain ⟨z,ok,h⟩ := Option.bind_eq_some_iff.mp h
  by_cases eq : x.path = address disk false z
  · simp [eq,guard] at h
    cases h
    exact ⟨eq,DeleteInventory.canonical ok⟩
  · simp [eq,guard,failure] at h

theorem resolved (h : confirms disk a x = true) :
    x.path = address disk true a ∧ ∃ v t, ProtocolCbor.read x.bytes =
      some (.array [.nat 1,.text a.physical,.text a.attempt,v,t]) ∧
        WireFields.num 0 1 v = true ∧ WireFields.sql t = true := by
  simp only [confirms,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1,?_⟩
  have ok := h.2
  cases e : ProtocolCbor.read x.bytes with
  | none => simp [e] at ok
  | some z =>
    simp only [e,Option.any_some,PackWire.matched,Bool.and_eq_true] at ok
    have d := ok.1.2
    unfold PackWire.done at d
    split at d
    · rename_i k id v t
      have g := ok.2
      unfold Attempt.intent at g
      split at g
      · simp at g
        simp at d
        exact ⟨v,t,by simp_all,d.1.2,d.2⟩
      · contradiction
    · contradiction

theorem equation (ok : recover disk pages p = some b) :
    checked disk pages.flatten = true ∧ b = unsettled disk pages.flatten p := by
  by_cases h : checked disk pages.flatten = true
  · simp [recover,h,guard] at ok
    exact ⟨h,ok.symm⟩
  · simp [recover,h,guard,failure] at ok

theorem outstanding {pages : List (List Object)} (ok : recover disk pages p = some b) :
    b = true ↔ ∃ x ∈ pages.flatten, ∃ a, origin disk x = some a ∧ p = a.physical ∧
      ∀ y ∈ pages.flatten, confirms disk a y = false := by
  rw [(equation ok).2]
  generalize pages.flatten = rows
  simp [unsettled,Option.any_eq_true]

theorem coverage (ok : recover disk pages p = some b)
    (logged : x ∈ pages.flatten) (entry : origin disk x = some a)
    (key : p = a.physical) (absent : ∀ y ∈ pages.flatten, confirms disk a y = false) : b = true :=
  (outstanding ok).mpr ⟨x,logged,a,entry,key,absent⟩

theorem allSettled (ok : recover disk pages p = some false) (seen : x ∈ pages.flatten)
    (entry : origin disk x = some a) (key : p = a.physical) :
    ∃ y ∈ pages.flatten, confirms disk a y = true := by
  apply Classical.byContradiction
  intro no
  apply Bool.false_ne_true
  apply coverage ok seen entry key
  intro y mem
  cases h : confirms disk a y with
  | false => rfl
  | true => exact False.elim (no ⟨y,mem,h⟩)

def key (a : Attempt) := (a.physical,a.attempt)

theorem oneAttempt (u : confirms disk a y = true)
    (v : confirms disk b y = true) : key a = key b := by
  obtain ⟨_,_,_,ha,_⟩ := resolved u
  obtain ⟨_,_,_,hb,_⟩ := resolved v
  rw [ha] at hb
  simp at hb
  exact Prod.ext hb.1 hb.2.1

theorem separate (opened : origin disk x = some a)
    (finished : confirms disk b x = true) : False := by
  have u := ProtocolCbor.exact.mpr (provenance opened).2.1
  obtain ⟨_,_,_,v,_⟩ := resolved finished
  rw [u] at v
  simp [Attempt.intent] at v

-- Store is outside the database cut. The last two fields below are
-- proof observers for the two provider events, never read by recovery.
abbrev Id := String × String

structure Log where
  rows : Object → Prop
  issued : Id → Prop
  arrived : Id → Prop

def empty : Log := ⟨fun _ => False,fun _ => False,fun _ => False⟩

def add {α : Type} (s : α → Prop) (x y : α) := s y ∨ y = x

def put (l : Log) (x : Object) := {l with rows := add l.rows x}

inductive Event (disk : Bool) : Log → Log → Prop where
  | mirror {l a x} (ok : origin disk x = some a)
      (fresh : ∀ y, l.rows y → x.path ≠ y.path) :
      Event disk l (put l x)
  | send {l : Log} {a x} (durable : l.rows x) (ok : origin disk x = some a)
      (first : ¬ l.issued (key a)) :
      Event disk l {l with issued := add l.issued (key a)}
  | effect {l : Log} {i} (sent : l.issued i) (once : ¬l.arrived i) :
      Event disk l {l with arrived := add l.arrived i}
  | done {l : Log} {a x} (settled : l.arrived (key a)) (ok : confirms disk a x)
      (fresh : ∀ y, l.rows y → x.path ≠ y.path) :
      Event disk l (put l x)
  | idle (l : Log) : Event disk l l

inductive Run (disk : Bool) (start : Log) : Log → Prop where
  | zero : Run disk start start
  | next {s t} (h : Run disk start s) (ev : Event disk s t) : Run disk start t

structure Sound (disk : Bool) (l : Log) : Prop where
  logged : ∀ i, l.issued i → ∃ x a, l.rows x ∧ origin disk x = some a ∧ i = key a
  transmitted : ∀ i, l.arrived i → l.issued i
  confirmed : ∀ y a, l.rows y → confirms disk a y → l.arrived (key a)

theorem preserved (h : Sound disk l) (ev : Event disk l t) : Sound disk t := by
  cases ev with
  | idle => exact h
  | send durable parsed _ =>
    refine ⟨?_,fun i hi => .inl (h.transmitted i hi),h.confirmed⟩
    rintro i (old|rfl)
    · exact h.logged i old
    · exact ⟨_,_,durable,parsed,rfl⟩
  | effect sent _ =>
    refine ⟨h.logged,?_,fun y a hy c => .inl (h.confirmed y a hy c)⟩
    rintro i (old|rfl)
    · exact h.transmitted i old
    · exact sent
  | mirror parsed _ =>
    refine ⟨?_,h.transmitted,?_⟩
    · intro i sent
      obtain ⟨x,a,m,o,r⟩ := h.logged i sent
      exact ⟨x,a,.inl m,o,r⟩
    · rintro y a (old|rfl) c
      · exact h.confirmed y a old c
      · exact False.elim (separate parsed c)
  | done arrived completion _ =>
    refine ⟨?_,h.transmitted,?_⟩
    · intro i sent
      obtain ⟨x,a,m,o,r⟩ := h.logged i sent
      exact ⟨x,a,.inl m,o,r⟩
    · rintro y a (old|rfl) c
      · exact h.confirmed y a old c
      · rw [oneAttempt c completion]
        exact arrived

theorem sound (h : Run disk empty s) : Sound disk s := by
  induction h with
  | zero => exact ⟨by simp [empty],by simp [empty],by simp [empty]⟩
  | next _ ev ih => exact preserved ih ev

theorem append (s0 : Run disk empty s) (later : Run disk s t) : Run disk empty t := by
  induction later with
  | zero => exact s0
  | next _ ev ih => exact .next ih ev

-- A complete scan may include a completion written between pages.
-- In particular, it need not be a single atomic listing snapshot.
structure Listing (s t : Log) (pages : List (List Object)) : Prop where
  before : ∀ x, s.rows x → x ∈ pages.flatten
  after : ∀ x ∈ pages.flatten, t.rows x

theorem delayed (h : Run disk empty s) (later : Run disk s t)
    (scan : Listing s t pages) (ok : recover disk pages p = some b)
    (offline : ∀ i, t.issued i → s.issued i)
    (sent : t.issued (p,attempt)) (late : ¬t.arrived (p,attempt)) : b = true := by
  obtain ⟨x,a,old,opened,eq⟩ := (sound h).logged _ (offline _ sent)
  refine coverage ok (scan.before x old) opened (congrArg Prod.fst eq) ?_
  intro y mem
  cases c : confirms disk a y with
  | false => rfl
  | true =>
    have effect := (sound (append h later)).confirmed y a (scan.after y mem) c
    exact False.elim (late (eq.symm ▸ effect))

theorem safeReopen (h : Run disk empty s) (later : Run disk s t)
    (scan : Listing s t pages) (ok : recover disk pages p = some false)
    (offline : ∀ i, t.issued i → s.issued i)
    (sent : t.issued (p,attempt)) : t.arrived (p,attempt) :=
  Classical.byContradiction fun late => Bool.false_ne_true (delayed h later scan ok offline sent late)

theorem settledRegardlessOfCut (h : Run disk empty s) (later : Run disk s t)
    (scan : Listing s t pages) (ok : recover disk pages p = some b)
    (offline : ∀ i, t.issued i → s.issued i)
    (cut : String → Prop) (unfenced : ¬ (cut p ∨ b = true))
    (sent : t.issued (p,attempt)) : t.arrived (p,attempt) :=
  Classical.byContradiction fun late => unfenced (.inr (delayed h later scan ok offline sent late))

#print axioms sameGrammar
#print axioms decoded
#print axioms invert
#print axioms exactName
#print axioms provenance
#print axioms resolved
#print axioms equation
#print axioms outstanding
#print axioms coverage
#print axioms allSettled
#print axioms oneAttempt
#print axioms separate
#print axioms preserved
#print axioms sound
#print axioms append
#print axioms delayed
#print axioms safeReopen
#print axioms settledRegardlessOfCut
end Wvn.DeleteScan
