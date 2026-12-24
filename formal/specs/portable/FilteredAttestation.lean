import FilteredLanding
import ScopeCapacity
import DisclosureCut

/- PS-WIRE-JF-01 and PS-MUT-LAND-01. A filtered packet with a landing
   is neither a genesis nor a takeover. Use the existing epoch owner
   and the live writer key at the preceding verified prefix. Count
   hidden slots in this exact packet. The writer attests to the
   satisfaction of consumer duties that the reader cannot recompute. -/
namespace Wvn.FilteredAttestation
open WireCbor (Data)
open SequenceWire (Digest)
open EntryMerkle (Hash Item Context)
open SignatureBinding (Verify)
open ScopeDisclosure (Cell Bound cells)
open FilteredLanding (Request filtered full request)
open LandingGroup (Window)
open BundleScope (visible)

def hidden : List Cell → Nat
  | [] => 0
  | .stub _ :: rest => hidden rest + 1
  | .openEntry _ :: rest => hidden rest

def foreignName (repo : String) (x : Item) :=
  if visible (some repo) x then none else x.scope

variable {h : Hash} {v : Verify}

theorem count (bound : Bound h c a n entries slots)
    (openings : cells h c a (some r) n slots = some ns) :
    (entries.filterMap (foreignName r)).length ≤ hidden slots := by
  induction bound generalizing ns with
  | nil => simp
  | opened _ ih =>
    obtain ⟨selected,_,rest⟩ := ScopeDisclosure.one openings
    simp only [ScopeDisclosure.allow] at selected
    simp [foreignName,selected,hidden]
    exact ih rest
  | hidden _ _ ih =>
    obtain ⟨_,_,rest⟩ := ScopeDisclosure.one openings
    have le := ih rest
    rw [hidden,List.filterMap_cons]
    split <;> simp <;> omega

theorem references (ok : request h w base next = some q) :
    ∃ last, w.rows.getLast? = some last ∧
      q.source = (w.branch.1,w.branch.2,w.post.revision,last.root) := by
  simp [request,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,last,eq,_,_,_,_,_,_,_,_,rfl⟩ := ok
  exact ⟨last,eq,rfl⟩

theorem label (slot : LandingGroup.unpack e = some w) :
    EntryMerkle.disclose e = some ⟨some w.branch.1,e⟩ := by
  simp [LandingGroup.unpack,guard,Option.bind_eq_some_iff] at slot
  obtain ⟨_,rest⟩ := slot
  split at rest
  · simp [Option.bind_eq_some_iff] at rest
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := rest
    rfl
  · contradiction

theorem capacity (bound : Bound h c a n entries slots)
    (openings : cells h c a (some w.branch.1) n slots = some ns)
    (names : raw.mapM EntryMerkle.disclose = some entries)
    (grouped : (LandingGroup.selected raw).mapM LandingGroup.unpack = some ws)
    (selected : request h w before after = some q)
    (ok : full q (FilteredLanding.others ws w) test = true) :
    q.co.length ≤ hidden slots := by
  obtain ⟨_,_,source⟩ := references selected
  obtain ⟨_,unique,all,_⟩ := FilteredLanding.optIn
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have incl : ∀ repo ∈ q.co.map Prod.fst, repo ∈ entries.filterMap (foreignName w.branch.1) := by
    intro repo m
    obtain ⟨b,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨t,mt,_,rfl,_⟩ := FilteredLanding.sameGroup ok mem
    obtain ⟨event,inFrame,slot⟩ := EvidenceClosure.allOutputs grouped mt
    obtain ⟨x,hit,decode⟩ := EvidenceClosure.allInputs names (List.mem_filter.mp inFrame).1
    cases Option.some.inj (decode.symm.trans (label slot))
    have different := (all _ mem).2
    rw [source] at different
    exact List.mem_filterMap.mpr ⟨_,hit,by simp [foreignName,visible,different]⟩
  have lim := Nat.le_trans (ScopeCapacity.enough unique incl) (count bound openings)
  simpa using lim

theorem retains (bound : Bound h c a n entries slots)
    (openings : cells h c a (some w.branch.1) n slots = some ns)
    (names : raw.mapM EntryMerkle.disclose = some entries)
    (grouped : (LandingGroup.selected raw).mapM LandingGroup.unpack = some ws)
    (selected : request h w before after = some q)
    (ok : full q (FilteredLanding.others ws w) test = true) :
    filtered q (hidden slots) true = true :=
  FilteredLanding.projection ok (capacity bound openings names grouped selected ok)

def auth (hash : Hash) (verify : Verify) (s : WriterAuthority.Pre) (cursor : LogOrder.Cursor)
    (raw : ByteArray) : Option CheckedFrame.Fields := do
  let e ← LogSchemas.envelope (← RecordCbor.decode raw)
  let f ← CheckedFrame.extract (← RecordCbor.decode e.bytes)
  guard (0 < cursor.len ∧ f.ordinal = cursor.len ∧ f.previous.map CheckedFrame.key = cursor.last ∧
    f.epoch = cursor.epoch ∧ s.node = some f.writer ∧ cursor.clock ≤ f.clock)
  let kid ← Digest.read e.kid
  let vk ← s.active f.writer kid
  guard (SignatureBinding.accept hash verify 14 e.bytes kid vk e.sig)
  return f

def read (hash : Hash) (verify : Verify) (s : WriterAuthority.Pre) (cursor : LogOrder.Cursor)
    (r : String) (seed raw : ByteArray) (i : Nat) (before : Option ByteArray) (after : ByteArray) :
    Option (Request × Nat) := do
  guard (seed.size = 32)
  let _ ← auth hash verify s cursor raw
  let xs ← ScopeDisclosure.packet hash (some r) [(r,seed)] raw
  let some (.openEntry e) := xs[i]? | none
  let w ← LandingGroup.unpack e.body
  guard (w.branch.1 = r ∧ e.scope = some r)
  let q ← request hash w before after
  guard (filtered q (hidden xs) true)
  return (q,hidden xs)

theorem signed (ok : auth h v s cursor raw = some f) :
    f.ordinal = cursor.len ∧ f.previous.map CheckedFrame.key = cursor.last ∧
    f.epoch = cursor.epoch ∧ s.node = some f.writer ∧
    ∃ e : LogSchemas.Envelope, ∃ kid vk header, RecordCbor.decode raw = some e.wire ∧
      RecordCbor.decode e.bytes = some header ∧ CheckedFrame.extract header = some f ∧
      Digest.read e.kid = some kid ∧ s.active f.writer kid = some vk ∧
      SignatureBinding.accept h v 14 e.bytes kid vk e.sig = true := by
  simp [auth,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨d,a,e,b,header,head,_,fields,⟨_,n,prev,epoch,owner,_⟩,kid,k,vk,live,sig,rfl⟩ := ok
  rw [LogSchemas.outer b] at a
  exact ⟨n,prev,epoch,owner,_,_,_,_,a,head,fields,k,live,sig⟩

theorem verified (ok : read h v s cursor r seed raw i before after = some (q,n)) :
    q.source.1 = r ∧ q.co.length ≤ n ∧
      (∀ ref ∈ q.refs, ref.1 ∈ q.rules.map FilteredLanding.Rule.target) ∧
      ∃ f xs e w, auth h v s cursor raw = some f ∧
        ScopeDisclosure.packet h (some r) [(r,seed)] raw = some xs ∧
        xs[i]? = some (.openEntry e) ∧ LandingGroup.unpack e.body = some w ∧
        request h w before after = some q ∧ n = hidden xs := by
  simp [read,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,⟨f,sig⟩,xs,packet,rest⟩ := ok
  split at rest
  · simp [Option.bind_eq_some_iff] at rest
    obtain ⟨w,slot,⟨repo,_⟩,_,request',passed,rfl,rfl⟩ := rest
    obtain ⟨_,names,capacity,_⟩ := FilteredLanding.attestation passed
    obtain ⟨_,_,source⟩ := references request'
    exact ⟨by rw [source]; exact repo,capacity,(FilteredLanding.optIn names).2.2.2,
      f,xs,_,w,sig,packet,by assumption,slot,request',rfl⟩
  · contradiction

#print axioms count
#print axioms references
#print axioms label
#print axioms capacity
#print axioms retains
#print axioms signed
#print axioms verified

end Wvn.FilteredAttestation
