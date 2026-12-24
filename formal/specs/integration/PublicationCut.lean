import PublicationHeads
import RepositoryAccess
import RedactionClosure
import PackLifecycle
/- PS-MUT-PUB-01. The resolver authenticates RepoPath edits, current
   upload ownership and the content of each .widx row. A failed append
   activates no staged keys. The log retains the entire accepted delta. -/
namespace Wvn.PublicationCut
open RedactionClosure RepositoryAccess

structure Reservation where
  session : Nat
  writer : Nat
  phase : PackLifecycle.Phase

structure Cut where
  now : Nat
  writer : Nat
  frameTime : Nat
  session : Nat
  pending : Nat → Option Reservation
  lanes : Lanes
  verifiedSubmit : Bool

structure Store where
  view : PublicationHeads.View
  tree : Snapshot Nat
  active : Catalog
  erased : Tombstones

structure Delta where
  offer : PublicationHeads.Offer
  publishedHeads : List Nat
  treeId : Nat
  intent : Nat
  copies : List Path
  files : Nat
  directories : Nat
  paths : List Path
  proposed : Snapshot Nat
  keys : List Nat
  added : Catalog

def sessionOK (owner writer born ends now clock : Nat) :=
  decide (0 < writer ∧ writer < LogBounds.M ∧ owner = writer) &&
    PackLifecycle.live born ends now && PackLifecycle.live born ends clock &&
    LogBounds.clockOK clock

def eligible (cut : Cut) (k : Nat) :=
  (cut.pending k).any fun r =>
    match r.phase with
    | .staged born expiry modified =>
      decide (r.session = cut.session ∧ modified ≤ cut.now) &&
      sessionOK r.writer cut.writer born expiry cut.now cut.frameTime
    | _ => false

def roots (x : Delta) : List Member :=
  [⟨x.offer.revision,6⟩,⟨x.treeId,1⟩,⟨x.intent,7⟩]

def fresh (s : Store) (x : Delta) :=
  decide (0 < x.keys.length ∧ x.keys.length ≤ 256 ∧ x.keys.Nodup ∧
    x.files ≤ 1048576 ∧ x.directories ≤ 1048576) &&
  x.keys.all (fun k => !s.active.any (fun row => row.key == k) &&
    x.added.any (fun row => row.key == k)) &&
  x.added.all (fun row => x.keys.contains row.key && !s.erased.contains row.member.id)

def valid (s : Store) (x : Delta) :=
  fresh s x && (roots x).all (covered (s.active ++ x.added) s.erased 2) &&
    decide (x.publishedHeads = PublicationHeads.compute s.view x.offer)

def project (s : Store) (x : Delta) : Option Store := do
  guard (valid s x)
  let view ← PublicationHeads.step s.view x.offer
  return ⟨view,splice s.tree x.paths x.proposed,s.active ++ x.added,s.erased⟩

def issue (c : Cut) (s : Store) (x : Delta) : Option Store :=
  if (c.verifiedSubmit && mutates x.copies c.lanes) && mutates x.paths c.lanes && x.keys.all (eligible c)
  then project s x else none

theorem single (ok : issue c s x = some t) : project s x = some t ∧
    mutates x.paths c.lanes = true ∧ ∀ k ∈ x.keys, eligible c k = true := by
  unfold issue at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true,List.all_eq_true] at h
    exact ⟨ok,h.1.2,h.2⟩
  · contradiction

theorem custody (ok : issue c s x = some t) (m : k ∈ x.keys) :
    ∃ born expiry created, c.pending k = some ⟨c.session,c.writer,.staged born expiry created⟩ ∧
      PackLifecycle.live born expiry c.now = true ∧ created ≤ c.now ∧
      PackLifecycle.live born expiry c.frameTime = true ∧ LogBounds.clockOK c.frameTime = true := by
  have hit := (single ok).2.2 _ m
  simp only [eligible,Option.any_eq_true] at hit
  obtain ⟨⟨u,w,phase⟩,h,q⟩ := hit
  cases phase <;> try contradiction
  simp only [sessionOK,Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨⟨rfl,b⟩,⟨⟨⟨_,_,rfl⟩,live⟩,clock⟩,cap⟩ := q
  exact ⟨_,_,_,h,live,b,clock,cap⟩

theorem copyRights (ok : issue c s x = some t) (src : p ∈ x.copies) :
    write p c.lanes = true := by
  unfold issue at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true,mutates,List.all_eq_true] at h
    exact h.1.1.2 p src
  · contradiction

theorem closedSession (late : ends ≤ clock ∨ ends ≤ now ∨ owner ≠ writer) :
    sessionOK owner writer born ends now clock = false := by
  simp only [sessionOK,PackLifecycle.live,← Bool.not_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem activated (ok : project s x = some t) :
    valid s x = true ∧ PublicationHeads.step s.view x.offer = some t.view ∧
      t.tree = splice s.tree x.paths x.proposed ∧ t.active = s.active ++ x.added ∧
      t.erased = s.erased := by
  simp [project,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨v,m,h,rfl⟩ := ok
  exact ⟨v,h,rfl,rfl,rfl⟩

theorem closure (ok : project s x = some t) (member : m ∈ roots x) :
    covered t.active t.erased 2 m = true := by
  obtain ⟨v,_,_,catalog,tomb⟩ := activated ok
  rw [catalog,tomb]
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp v).1).2 m member

theorem mandatory (ok : project s x = some t) :
    covered t.active t.erased 2 ⟨x.intent,7⟩ = true ∧
    x.files ≤ 1048576 ∧ x.directories ≤ 1048576 := by
  have h := (activated ok).1
  simp only [valid,fresh,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨closure ok (by simp [roots]),h.1.1.1.1.2.2.2⟩

theorem noOverwrite (ok : issue c s x = some t) (denied : write p c.lanes = false) :
    t.tree p = s.tree p := by
  rw [(activated (single ok).1).2.2.1]
  exact preserve (single ok).2.1 denied

#print axioms single
#print axioms custody
#print axioms copyRights
#print axioms closedSession
#print axioms activated
#print axioms closure
#print axioms mandatory
#print axioms noOverwrite

end Wvn.PublicationCut
