import QueueJournal
import ReviewHistory

/- PS-MUT-QUE-01, PS-WIRE-TOK-01. A caller withdrawal removes the
   admission that allowed autonomous landing. Keep any later Enqueue
   explicit. QueueStop proves when the caller can restore that permission.
   Signed approvals and their clear ordinals are checked separately. -/
namespace Wvn.QueueRevocation
open QueueCohort (Position identifies lookup)
open QueueProjection (Row)
open QueueAuthority (Exit targets)
open QueueCut (State Block apply free)

def withdraw (p : Position) : Exit :=
  ⟨p.repo,some p.branch,p.change,.withdraw,false,none,none⟩

def addr (e : Exit) := (e.repo,e.change)

theorem oneExit {es : List Exit} (distinct : (es.map addr).Nodup) (a : e ∈ es) (b : f ∈ es)
    (key : addr e = addr f) : e = f := by
  induction es with
  | nil => simp at a
  | cons y ys ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp a with rfl|tailE
    · rcases List.mem_cons.mp b with rfl|tailF
      · rfl
      · exact False.elim (distinct.1 (key.symm ▸ List.mem_map_of_mem tailF))
    · rcases List.mem_cons.mp b with rfl|tailF
      · exact False.elim (distinct.1 (key ▸ List.mem_map_of_mem tailE))
      · exact ih distinct.2 tailE tailF

theorem reserved (ok : free b = true) (m : withdraw p ∈ b.exits) :
    (b.exits.map addr).Nodup ∧ ∀ x ∈ b.fresh, ¬ identifies p x = true := by
  unfold free at ok
  have disjoint := (List.nodup_append.mp (List.nodup_append.mp (of_decide_eq_true ok).2).1)
  refine ⟨disjoint.2.1,?_⟩
  intro x member hit
  apply disjoint.2.2 _ (List.mem_map_of_mem member) _ (List.mem_map_of_mem m)
  simp [identifies,QueueProjection.same] at hit
  simp [withdraw,hit]

theorem removed (ok : free b = true) (m : withdraw p ∈ b.exits) (hit : identifies p x = true) :
    QueueFrame.advance b x = none := by
  have picked : b.exits.find? (targets x) = some (withdraw p) := by
    have target : targets x (withdraw p) = true := by
      simp [identifies,QueueProjection.same] at hit
      simp [targets,withdraw,hit]
    cases h : b.exits.find? (targets x) with
    | none => exact False.elim (List.find?_eq_none.mp h _ m target)
    | some e =>
      have test := List.find?_some h
      have eq : addr e = addr (withdraw p) := by
        simp [targets] at test
        simp [identifies,QueueProjection.same] at hit
        simp [addr,withdraw,← test.1.1,← test.1.2,hit]
      rw [oneExit (reserved ok m).1 (List.mem_of_find?_eq_some h) m eq]
  simp [QueueFrame.advance,QueueAuthority.transform,picked,withdraw]

theorem same (a : QueueFrame.advance b x = some y) :
    identifies p x = identifies p y := by
  obtain ⟨r,k,c,_⟩ := QueueFrame.sameSite a
  simp [identifies,QueueProjection.same,r,k,c]

theorem cleared (ok : free b = true) (m : withdraw p ∈ b.exits) :
    lookup (apply s b).live p = none := by
  apply List.find?_eq_none.mpr
  intro y mem found
  rcases List.mem_append.mp mem with old|fresh
  · obtain ⟨x,_,step⟩ := List.mem_filterMap.mp old
    have no := removed ok m ((same step).trans found)
    simp [step] at no
  · exact (reserved ok m).2 y fresh found

def noEnqueue (p : Position) (bs : List Block) :=
  ∀ b ∈ bs, ∀ x ∈ b.fresh, ¬ identifies p x = true

theorem persists (empty : lookup s.live p = none) (absent : noEnqueue p bs) :
    lookup (bs.foldl apply s).live p = none := by
  induction bs generalizing s with
  | nil => exact empty
  | cons b bs ih =>
    rw [List.foldl_cons]
    refine ih ?_ (fun u hu => absent u (List.mem_cons_of_mem _ hu))
    apply List.find?_eq_none.mpr
    intro y mem found
    rcases List.mem_append.mp mem with old|fresh
    · obtain ⟨x,m,step⟩ := List.mem_filterMap.mp old
      exact List.find?_eq_none.mp empty x m ((same step).trans found)
    · exact absent b (by simp) y fresh found

theorem through (ok : free b = true) (m : withdraw p ∈ b.exits)
    (absent : noEnqueue p bs) :
    lookup ((b::bs).foldl apply s).live p = none :=
  persists (s := apply s b) (cleared ok m) absent

theorem denied (ok : free b = true) (m : withdraw p ∈ b.exits)
    (absent : noEnqueue p bs) (automatic : p.automatic = true) (slot : p ∈ window) :
    QueueLanding.full h prior ((b::bs).foldl apply s).live window = false ∧
    QueueLanding.filtered prior
      (QueueCut.view p.repo ((b::bs).foldl apply s)).live window n attests = false := by
  have missing := through (s := s) ok m absent
  have localMissing := (QueueLanding.sameLookup (p := p) (r := p.repo) rfl).trans missing
  constructor
  · apply Bool.eq_false_iff.mpr
    intro yes
    have live := (List.all_eq_true.mp yes p slot)
    have valid := (Bool.and_eq_true_iff.mp live).1
    have can := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
    exact Bool.false_ne_true ((QueueLanding.withdrawn automatic missing).symm.trans can)
  · apply Bool.eq_false_iff.mpr
    intro yes
    have live := List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 p slot
    have valid := (Bool.and_eq_true_iff.mp live).1
    have can := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
    exact Bool.false_ne_true ((QueueLanding.withdrawn automatic localMissing).symm.trans can)

-- A fresh Enqueue is necessary for later autonomous permission.
theorem reentry (ok : free b = true) (m : withdraw p ∈ b.exits)
    (automatic : p.automatic = true)
    (can : QueueLanding.permission ((b::bs).foldl apply s).live p = true) :
    ∃ later ∈ bs, ∃ x ∈ later.fresh, identifies p x = true := by
  apply Classical.byContradiction
  intro absent
  have no : noEnqueue p bs := fun c cm x xm same => absent ⟨c,cm,x,xm,same⟩
  exact Bool.false_ne_true ((QueueLanding.withdrawn automatic
    (through (s := s) ok m no)).symm.trans can)


-- Read an actual caller withdrawal. Authentication is a separate
-- premise at the authority cut. A writer tag cannot take this path.
open WireCbor (Data)
open QueuePacket (collect)
open EntryMerkle (Item)

def command (p : Position) (actor sponsor idem request : Data)
    (mode : Nat) (auth : Data) : Data :=
  .array [.text p.repo,.nat 16,.array [.array [.nat 1,.array [.text p.branch,.text p.change]],
    actor,sponsor,idem,request,.array [.nat mode,auth]]]

theorem decoded (wire : QueueProjection.read raw = some (command p a s i d k args))
    (caller : k = 0 ∨ k = 1) :
    QueueAuthority.readExit raw = some (withdraw p) := by
  rcases caller with rfl|rfl <;> simp [QueueAuthority.readExit,wire,command,withdraw]

theorem collected {entries : List Item} (ok : collect h fetch entries = some b)
    (m : e ∈ entries) (read : QueuePacket.read h fetch e = some part) (hit : w ∈ part.exits) :
    w ∈ b.exits := by
  induction entries generalizing b with
  | nil => simp at m
  | cons y ys ih =>
    simp [collect,Option.bind_eq_some_iff] at ok
    obtain ⟨this,here,other,rest,rfl⟩ := ok
    rcases List.mem_cons.mp m with rfl|earlier
    · cases Option.some.inj (read.symm.trans here)
      exact List.mem_append_left _ hit
    · exact List.mem_append_right _ (ih rest earlier)

-- A later block of QueueTransition entries preserves an already
-- logged approval. This says nothing about changes to the signer's
-- grants, the clock or other admission conditions.
theorem vote {tail : CheckHistory.History}
    (old : ReviewHistory.admitted history index row = true)
    (events : ∀ f ∈ tail, ∀ e ∈ f.slots, ∃ r body, e = Data.array [.text r,.nat 16,body]) :
    ReviewHistory.admitted (history ++ tail) index row = true ∧
    ReviewHistory.inForce (history ++ tail) index row = true := by
  obtain ⟨logged,others⟩ := Bool.and_eq_true_iff.mp old
  have bound : index < history.length := by
    simp only [ReviewHistory.recorded,Option.any_eq_true] at logged
    obtain ⟨_,pos,_⟩ := logged
    exact (List.getElem?_eq_some_iff.mp pos).choose
  have kept : ReviewHistory.recorded (history ++ tail) index row.envelope = true := by
    simpa only [ReviewHistory.recorded,List.getElem?_append_left bound] using logged
  simp only [Option.any_eq_true] at others
  obtain ⟨v,target,source⟩ := others
  have later : ReviewHistory.compatible row.approval v index tail = true := by
    apply List.all_eq_true.mpr
    intro f m
    apply List.all_eq_true.mpr
    intro e mem
    obtain ⟨r,body,rfl⟩ := events f m e mem
    rfl
  have together : ReviewHistory.compatible row.approval v index (history ++ tail) = true := by
    unfold ReviewHistory.compatible
    rw [List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨source,later⟩
  simp [ReviewHistory.admitted,ReviewHistory.inForce,kept,target,together]

theorem fromWire {e : Item} (owner : e.scope = some p.repo)
    (rawEntry : e.body = command p a s i d k args)
    (shape : LogSchemas.inspect e.body = some 16)
    (encode : JournalCbor.encodeAt 32 e.body = some raw)
    (decode : QueueProjection.read raw = some e.body) (caller : k = 0 ∨ k = 1) :
    QueuePacket.read h fetch e = some ⟨[withdraw p],[],[]⟩ := by
  have act := decoded (decode.trans (congrArg some rawEntry)) caller
  simp only [QueuePacket.read,QueuePacket.action,shape,encode]
  rw [rawEntry]
  simp [command,QueuePacket.oneExit,act,QueuePacket.belongs,withdraw,owner,guard]

theorem signed {e : Item} (ok : QueueJournal.step anchor state frame = some next)
    (wire : LogSchemas.parts frame.raw = some parts)
    (cells : QueueJournal.items parts = some es) (slot : e ∈ es)
    (exit : QueuePacket.read frame.hash frame.fetch e = some ⟨[withdraw p],[],[]⟩)
    (absent : noEnqueue p rest) :
    lookup (rest.foldl apply next.queue).live p = none := by
  obtain ⟨_,fields,items,block,decoded,read,parsed,transition,_⟩ := QueueJournal.components ok
  cases Option.some.inj (decoded.symm.trans wire)
  cases Option.some.inj (read.symm.trans cells)
  have present := collected parsed slot exit (w := withdraw p) (by simp)
  have after := QueueCut.accepted transition
  simp [QueueCut.replay,guard,Option.bind_eq_some_iff] at transition
  have allowed := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp transition.1).1).1).1
  rw [← after]
  exact persists (s := apply state.queue block) (cleared allowed present) absent

#print axioms oneExit
#print axioms reserved
#print axioms removed
#print axioms same
#print axioms cleared
#print axioms persists
#print axioms through
#print axioms denied
#print axioms reentry
#print axioms decoded
#print axioms collected
#print axioms vote
#print axioms fromWire
#print axioms signed
end Wvn.QueueRevocation
