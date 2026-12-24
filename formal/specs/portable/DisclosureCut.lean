import MemberScope
import LandingGroup

/- PS-WIRE-REL-01. Supply the selected Repository's authenticated
   catalog and the canonical entries exposed by ScopeDisclosure. The
   only exception for typed foreign names is a downstream rule read
   from the exact policy digest recorded at this landing. Historical
   membership and the validity of the policy change are separate. -/
namespace Wvn.DisclosureCut
open WireCbor (Data)
open SequenceWire (Digest)
open LandingGroup (Tip Window)
open EntryMerkle (Hash)
open PackLookup (Codec Cut)
open ScopeDisclosure
open NestedNames (downstream targets)
open BundleScope (visible)

def policy (h : Hash) (c : Codec) (ps : Cut) (d : Digest) : Option Data :=
  (PackLookup.member h c ps d 13).bind RecordCbor.decode

def prior (h : Hash) (c : Codec) (ps : Cut) : Option Tip → Option (Option Data)
  | none => some none
  | some t => return some (← policy h c ps t.policy)

def votes (h : Hash) (c : Codec) (ps : Cut) (v : Data) : Bool :=
  if LogSchemas.inspect v = some 17 then
    (LandingGroup.unpack v).any fun w =>
      (prior h c ps w.basis).any fun before =>
        (policy h c ps w.post.policy).any fun after =>
          NestedNames.consent before after v
  else true

def item (h : Hash) (c : Codec) (repo : String) (ps : Cut) (v : Data) : Bool :=
  (EntryMerkle.disclose v).any (visible (some repo)) && (LogSchemas.inspect v).isSome &&
  NestedNames.grants repo v && votes h c ps v

def check (h : Hash) (c : Codec) (repo : String) (inputs : List CatalogFrame.Source)
    (visibleRows : List Data) : Option Cut := do
  let ps ← MemberScope.verify h c repo inputs
  guard (visibleRows.all (item h c repo ps))
  return ps

variable {h : Hash} {c : Codec} {ps : Cut} {inputs : List CatalogFrame.Source}

theorem withMembers (ok : check h c r inputs vs = some ps) :
    MemberScope.verify h c r inputs = some ps ∧
      ∀ v ∈ vs, item h c r ps v = true := by
  simpa [check,guard,Option.bind_eq_some_iff] using ok

theorem labels (ok : check h c r inputs vs = some ps) (m : v ∈ vs) :
    (∃ e, EntryMerkle.disclose v = some e ∧ (e.scope = none ∨ e.scope = some r)) ∧
    (LogSchemas.inspect v).isSome = true ∧ NestedNames.grants r v = true ∧
    votes h c ps v = true := by
  have good := (withMembers ok).2 v m
  simpa [item,Option.any_eq_true,visible,and_assoc] using good

theorem projection (bound : Bound h ctx alg n es xs)
    (authenticated : cells h ctx alg (some r) n xs = some ns)
    (checked : check h c r inputs ((xs.filterMap reveal).map (·.body)) = some ps) :
    MemberScope.verify h c r inputs = some ps ∧
      ∀ e ∈ es, visible (some r) e = true → item h c r ps e.body = true := by
  rw [exactProjection bound authenticated] at checked
  obtain ⟨verified,all⟩ := withMembers checked
  exact ⟨verified,fun e m yes => all _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨m,yes⟩))⟩

theorem loading (ok : policy h c ps d = some p) :
    ∃ bs, PackLookup.member h c ps d 13 = some bs ∧
      MemberInput.identify h d.alg 13 bs = some d ∧ RecordCbor.decode bs = some p := by
  obtain ⟨bs,read,parsed⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨bs,read,(PackLookup.readMember read).1,parsed⟩

def governs (w : Window) (d : Digest) : Prop :=
  (∃ b, w.basis = some b ∧ b.policy = d) ∨ w.post.policy = d

theorem authorized (ok : votes h c ps v = true) (lands : LogSchemas.inspect v = some 17)
    (found : targets v = some xs) (hit : Data.array [.text f,.text br,sid,nonce] ∈ xs) :
    ∃ w d p cs rules mode, LandingGroup.unpack v = some w ∧ governs w d ∧
      policy h c ps d = some p ∧ downstream p = some cs ∧
      Data.array [.text f,.text br,rules,mode] ∈ cs := by
  simp only [votes,lands,if_true,Option.any_eq_true] at ok
  obtain ⟨w,unpacked,b,old,t,new,permit⟩ := ok
  obtain ⟨rules,mode,p,which,cs,items,mem⟩ := NestedNames.optIn permit found hit
  cases which with
  | inl eq =>
    subst b
    cases how : w.basis with
    | none => simp [how,prior] at old
    | some base =>
      simp [how,prior,Option.bind_eq_some_iff] at old
      exact ⟨w,base.policy,p,cs,rules,mode,unpacked,Or.inl ⟨base,how,rfl⟩,old,items,mem⟩
  | inr eq =>
    subst t
    exact ⟨w,w.post.policy,p,cs,rules,mode,unpacked,Or.inr rfl,new,items,mem⟩

theorem namedByPolicy (ok : check h c r inputs vs = some ps) (m : v ∈ vs)
    (lands : LogSchemas.inspect v = some 17) (found : targets v = some xs)
    (hit : Data.array [.text f,.text br,sid,nonce] ∈ xs) :
    ∃ w d bytes p cs rules mode, LandingGroup.unpack v = some w ∧ governs w d ∧
      PackLookup.member h c ps d 13 = some bytes ∧
      MemberInput.identify h d.alg 13 bytes = some d ∧
      RecordCbor.decode bytes = some p ∧ downstream p = some cs ∧
      Data.array [.text f,.text br,rules,mode] ∈ cs := by
  obtain ⟨w,d,p,cs,rules,mode,read,source,loaded,members,declared⟩ :=
    authorized (labels ok m).2.2.2 lands found hit
  obtain ⟨bs,pack,verified,decoded⟩ := loading loaded
  exact ⟨w,d,bs,p,cs,rules,mode,read,source,pack,verified,decoded,members,declared⟩

#print axioms withMembers
#print axioms labels
#print axioms projection
#print axioms loading
#print axioms authorized
#print axioms namedByPolicy

end Wvn.DisclosureCut
