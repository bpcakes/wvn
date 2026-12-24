import StorageSafety
import Publication
/- Normal-service composition. One lineage between explicit disaster
   restores. A publication consumes its own session. The actor checks
   every DeltaMember against the active plus newly registered Packs. -/
namespace Wvn.Joint
open Wvn.Graph Wvn.Index Wvn.Store Wvn.Publication
variable {M P : Type}

structure Admission (child : M → M → Prop) (inside : P → M → Prop)
    (s : World M P) (root : M) (owner : Nat) where
  base : M → Prop
  added : P → Prop
  remaining : M → Prop
  baseRetained : ∀ b, base b → s.idx.roots b
  accounted : ∀ b, Visit child base root b →
    Has inside added b ∨ Has inside s.idx.active b
  consume : ∀ b, remaining b → s.idx.pins b

variable {child : M → M → Prop} {inside : P → M → Prop}
variable {s t : World M P} {root : M} {owner : Nat}

theorem deriveClosure
    (a : Admission child inside s root owner) :
    ∀ b, Visit child a.base root b → Has inside (extend s.idx a.added) b := by
  intro b visit
  rcases a.accounted b visit with ⟨p, new, content⟩ | reused
  · exact ⟨p, .inr new, content⟩
  · obtain ⟨p,active,content⟩ := reused
    exact ⟨p,.inl active,content⟩

def Names (d : DB) := d.log.map Prod.fst

-- 'tree' maps immutable Revision identities to their root Tree. Additional
-- TTL roots may enter or leave between writes. Permanent roots cannot be
-- selected by the TTL expiry operation. Hold covers denial, replay, expiry,
-- lost acknowledgement and restart without a new WAL commit.
inductive Run (child : M → M → Prop) (inside : P → M → Prop) (tree : Nat → M) :
    World M P → DB → Prop where
  | start (d : DB) (records : ∀ k, d.records k = none) (log : d.log = [])
      (epoch : d.epoch = 0) : Run child inside tree empty d
  | background {s t : World M P} {d : DB} (prior : Run child inside tree s d)
      (step : Step child inside s t)
      (retain : ∀ k r, (k,r) ∈ d.log → s.idx.roots (tree r) → t.idx.roots (tree r)) :
      Run child inside tree t d
  -- The DB projection omits row payloads. Service.lean derives this
  -- availability bit from the Upload session ledger.
  | sessions {s : World M P} {d : DB} (prior : Run child inside tree s d)
      (openRows : Nat → Prop) : Run child inside tree s {d with sessions := openRows}
  | write {s t : World M P} {d : DB} (prior : Run child inside tree s d)
      (x : Input) (changed : (decide d x).1 ≠ d)
      (a : Admission child inside s (tree x.req.revision) x.req.session)
      (registration : t.idx = publish s.idx child inside a.base (tree x.req.revision)
        a.added a.remaining)
      (keys : ∀ p, Physical.Move (key s p) (key t p))
      (stable : t.retained = s.retained) :
      Run child inside tree t (decide d x).1

structure Invariant (child : M → M → Prop) (inside : P → M → Prop) (tree : Nat → M)
    (s : World M P) (d : DB) : Prop where
  history : History child inside s
  roots : ∀ k r, (k,r) ∈ d.log → s.idx.roots (tree r)
  count : d.epoch = d.log.length
  unique : (Names d).Nodup
  records : ∀ k, k ∈ Names d ↔ d.records k ≠ none

variable {tree : Nat → M} {d : DB}

theorem joint (run : Run child inside tree s d) : Invariant child inside tree s d := by
  induction run with
  | start d recs log epoch =>
    exact ⟨.start, by simp [log], by simp [epoch, log], by simp [Names, log],
      by simp [Names, log, recs]⟩
  | background prior step retain ih =>
    exact ⟨.next ih.history step, fun k r h => retain k r h (ih.roots k r h),
      ih.count, ih.unique, ih.records⟩
  | sessions _ _ ih => exact ⟨ih.history,ih.roots,ih.count,ih.unique,ih.records⟩
  | @write s t d prior x changed a registration keys stable ih =>
    obtain ⟨_, absent, _, _, _, eq⟩ := mutation changed
    have hist : History child inside t := by
      refine .next ih.history (.normal ?_ keys (fun i h => .inl (stable ▸ h)))
      rw [registration]
      exact .commit _ _ _ _ a.baseRetained a.consume (deriveClosure a)
    have freshKey : x.req.key ∉ Names d := fun h => (ih.records x.req.key).mp h absent
    rw [eq]
    constructor
    · exact hist
    · intro k r hit
      rw [registration]
      rcases List.mem_cons.mp hit with pair | old
      · exact .inr (congrArg tree (congrArg Prod.snd pair))
      · exact .inl (ih.roots k r old)
    · simp [Publication.insert, ih.count]
    · exact List.nodup_cons.mpr ⟨freshKey, ih.unique⟩
    · intro k
      change k ∈ x.req.key :: Names d ↔ (if k = x.req.key then _ else d.records k) ≠ none
      by_cases same : k = x.req.key
      · simp [same]
      · simp [same, ih.records k]

theorem recordedReadable (run : Run child inside tree s d)
    {k : Key} {digest bytes : Nat} (row : d.records k = some (digest,bytes)) :
    ∃ r, (k,r) ∈ d.log ∧ ∀ b, Reach child (tree r) b → ReadableAt inside s b := by
  have inv := joint run
  have logged := (inv.records k).mpr (by simp [row])
  obtain ⟨⟨k',r⟩, ev, eq⟩ := List.mem_map.mp logged
  change k' = k at eq
  subst k'
  exact ⟨r, ev, fun _ path => readable inv.history (.inl ⟨_, inv.roots k r ev, path⟩)⟩

#print axioms deriveClosure
#print axioms joint
#print axioms recordedReadable
end Wvn.Joint
