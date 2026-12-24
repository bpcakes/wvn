import RootAction
import LogReplay
/- PS-CORE-04 and PS-MUT-LOG-02. A key corresponds to the complete
   algorithm-tagged KeyId. A retired key remains assigned to its original
   owner in history. An AgentActor is an attributed actor, separate from
   its key-holding Human or Fleet Sponsor. -/
namespace Wvn.EntityRing
open SequenceWire (Digest)
open RootAction (Signer Command)
open WireCbor (Data)

structure Owner where
  kind : Nat
  name : String
  deriving DecidableEq

structure Entity where
  owner : Owner
  active : List Digest
  revoked : Bool
  admin : Bool
  deriving DecidableEq

structure Registry where
  entities : List Entity
  issued : List Digest
  deriving DecidableEq

def eligible (e : Entity) :=
  decide (e.owner.kind ≤ 3 ∧ 1 ≤ e.active.length ∧ e.active.length ≤ 8 ∧
    e.active.Nodup ∧ (e.admin = true → e.owner.kind = 0))

def liveAdmin (e : Entity) := !e.revoked && e.admin

def good (s : Registry) :=
  decide ((s.entities.map (fun x => x.owner.name)).Nodup ∧ s.issued.Nodup) &&
  s.entities.all eligible && s.entities.any liveAdmin &&
  decide ((s.entities.flatMap Entity.active).Nodup) &&
  (s.entities.flatMap Entity.active).all (fun k => decide (k ∈ s.issued))

theorem invariants (ok : good s = true) :
    (s.entities.map (fun x => x.owner.name)).Nodup ∧ s.issued.Nodup ∧
    (∀ e ∈ s.entities, e.owner.kind ≤ 3 ∧ 1 ≤ e.active.length ∧ e.active.length ≤ 8 ∧
       e.active.Nodup ∧ (e.admin = true → e.owner.kind = 0)) ∧
    (∃ e ∈ s.entities, e.revoked = false ∧ e.admin = true) ∧
    (s.entities.flatMap Entity.active).Nodup ∧ ∀ k ∈ s.entities.flatMap Entity.active, k ∈ s.issued := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,
    eligible,liveAdmin,Bool.not_eq_true',and_assoc] at ok
  exact ok

def resolves (s : Registry) (p : Signer) :=
  s.entities.any fun e => decide (e.owner = ⟨p.kind,p.name⟩ ∧ e.revoked = false ∧
    e.admin = p.globalAdmin ∧ p.kid ∈ e.active)

theorem active (ok : resolves s p = true) :
    ∃ e ∈ s.entities, e.owner = ⟨p.kind,p.name⟩ ∧ e.revoked = false ∧
      e.admin = p.globalAdmin ∧ p.kid ∈ e.active := by
  simpa only [resolves,List.any_eq_true,decide_eq_true_eq] using ok

structure Rotation where
  owner : Owner
  add : Option Digest
  retire : Option Digest

def update (r : Rotation) (e : Entity) :=
  {e with active := r.add.toList ++ e.active.filter (fun k => decide (some k ≠ r.retire))}

def select (s : Registry) (who : Owner) :=
  s.entities.find? fun e => decide (e.owner = who ∧ e.revoked = false)

def installed (s : Registry) (old fresh : Entity) (more : List Digest) : Registry :=
  ⟨fresh :: s.entities.filter (fun e => decide (e.owner ≠ old.owner)), more ++ s.issued⟩

def rotate (s : Registry) (r : Rotation) : Option Registry := do
  let e ← select s r.owner
  guard (r.add.toList.all (fun k => decide (k ∉ s.issued)))
  guard (r.retire.toList.all (fun k => decide (k ∈ e.active)))
  let next := installed s e (update r e) r.add.toList
  guard (good next)
  return next

theorem rotated (ok : rotate s r = some t) :
    ∃ e ∈ s.entities, e.owner = r.owner ∧ e.revoked = false ∧
      (∀ k ∈ r.add.toList, k ∉ s.issued) ∧ (∀ k ∈ r.retire.toList, k ∈ e.active) ∧
      t = installed s e (update r e) r.add.toList ∧ good t = true := by
  simp only [rotate,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨e,found,_,fresh,_,old,_,live,eq⟩ := ok
  cases eq
  have one := List.find?_some found
  simp only [decide_eq_true_eq] at one
  exact ⟨e,List.mem_of_find?_eq_some found,one.1,one.2,by split at fresh <;> simp_all,
    by split at old <;> simp_all,rfl,by split at live <;> simp_all⟩

theorem unchanged (ok : rotate s r = some t) (other : b.owner ≠ r.owner) :
    b ∈ t.entities ↔ b ∈ s.entities := by
  obtain ⟨e,_,name,_,_,_,rfl,_⟩ := rotated ok
  have ne : b ≠ update r e := fun eq => other (eq ▸ name)
  simp [installed,ne,name,other]

theorem retained (ok : rotate s r = some t) :
    t.issued = r.add.toList ++ s.issued ∧
    ∀ k ∈ s.issued, k ∈ t.issued ∧ r.add ≠ some k := by
  obtain ⟨e,_,_,_,fresh,_,rfl,_⟩ := rotated ok
  refine ⟨rfl,fun k h => ⟨List.mem_append_right _ h,?_⟩⟩
  intro eq
  exact fresh k (by simp [eq]) h

theorem continuity (init : good s = true) (ok : rotate s r = some t) :
    ∃ e ∈ t.entities, e.owner = r.owner ∧ e.revoked = false ∧
      1 ≤ e.active.length ∧ e.active.length ≤ 8 ∧ e.active.Nodup ∧
      ∀ k, r.retire = some k → k ∉ e.active := by
  obtain ⟨e,member,name,live,fresh,old,rfl,wf⟩ := rotated ok
  obtain ⟨_,lo,hi,nd,_⟩ := (invariants wf).2.2.1 (update r e) List.mem_cons_self
  refine ⟨update r e,List.mem_cons_self,name,live,lo,hi,nd,?_⟩
  intro k retired
  have used := old k (by simp [retired])
  have issued := (invariants init).2.2.2.2.2 k (List.mem_flatMap.mpr ⟨e,member,used⟩)
  have different : r.add ≠ some k := fun eq => fresh k (by simp [eq]) issued
  simp [update,retired,different]

theorem liveAfter (ok : LogReplay.replay rotate s events = some t) (init : good s = true) :
    good t = true ∧ ∀ k ∈ s.issued, k ∈ t.issued := by
  induction events generalizing s with
  | nil => cases ok; exact ⟨init,fun _ h => h⟩
  | cons r rs ih =>
    obtain ⟨m,left,right⟩ :=
      LogReplay.committedPrefixes rotate s t (before := [r]) (after := rs) ok
    have h : rotate s r = some m := left
    obtain ⟨_,_,_,_,_,_,_,step⟩ := rotated h
    obtain ⟨w,kept⟩ := ih right step
    exact ⟨w,fun k mem => kept k ((retained h).2 k mem).1⟩

#print axioms invariants
#print axioms active
#print axioms rotated
#print axioms unchanged
#print axioms retained
#print axioms continuity
#print axioms liveAfter

end Wvn.EntityRing
