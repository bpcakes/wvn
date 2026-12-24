import Publication
import AuthorityLog
import Delivery
/- Explicit rollback boundary for requests and event cursors. A candidate
   policy rejects old-generation retries that are absent from the installed
   cut. Lost publications need a separate recovery decision. -/
namespace Wvn.Lineage
open Publication AuthorityLog
def blank : DB := ⟨fun _ => none,fun _ _ _ => False,fun _ => False,[],0⟩
def resumed (owner : Nat) : DB := {blank with sessions := (· = owner)}
def request (owner hash reply rev : Nat) : Input :=
  ⟨⟨⟨1,2,3⟩,hash,reply,1,fun _ => False,rev,owner⟩,True,True,True⟩

theorem accepted (o h reply rev : Nat) :
    Publication.decide (resumed o) (request o h reply rev) =
      (insert (resumed o) (request o h reply rev).req,.accepted reply) :=
  fresh True.intro rfl rfl True.intro rfl True.intro

theorem forgotten :
    let a := request 1 4 5 6
    let b := request 2 7 8 9
    let committed := insert (resumed 1) a.req
    a.req.key = b.req.key ∧ a.req.hash ≠ b.req.hash ∧
    Publication.decide (resumed 1) a = (committed,.accepted 5) ∧
    Publication.decide committed b = (committed,.conflict) ∧
    Publication.decide blank a = (blank,.expired) ∧
    (Publication.decide (resumed 2) b).2 = .accepted 8 := by
  refine ⟨rfl,by decide,accepted _ _ _ _,?_,?_,?_⟩
  · have seen := retryFirst (x := request 2 7 8 9) (s := insert (resumed 1) (request 1 4 5 6).req)
      (d := 4) (r := 5) True.intro rfl
    exact seen
  · simp [blank,Publication.decide,request]
  · rw [accepted]

-- If a reply asserts a durable Revision, replaying only old response
-- bytes into a cut missing the Revision cannot satisfy that promise.
theorem lostRevision (db : DB) (q : Request) (missing : (q.key,q.revision) ∉ db.log) :
    ¬ ((db.records q.key = some (q.hash,q.reply)) ∧
      (db.records q.key = some (q.hash,q.reply) → (q.key,q.revision) ∈ db.log)) :=
  fun ok => missing (ok.2 ok.1)

open Classical in
noncomputable def guarded (s : Rollback.State) (token : Nat) (db : DB) (req : Input) :=
  if Rollback.Allowed s token then some (Publication.decide db req) else none

theorem olderRequest (ops more : List Op) (db : DB) (req : Input) :
    guarded (replay (ops ++ .barrier :: more)).authority
      (replay ops).authority.generation db req = none := by simp [guarded,staleGeneration]

structure Cursor where
  generation : Nat
  offset : Nat
  deriving DecidableEq

variable {E : Type}
def resumeAt (epoch : Nat) (log : List E) (visible : E → Bool) (atC : Cursor) (limit : Nat) :=
  if atC.generation = epoch ∧ atC.offset ≤ log.length ∧ 0 < limit then
    let raw := Delivery.page log atC.offset limit
    some (raw.filter visible,Cursor.mk epoch (atC.offset + raw.length))
  else none

theorem page {epoch count : Nat} {xs : List E} {visible : E → Bool} {pos next : Cursor}
    {out : List E} (ok : resumeAt epoch xs visible pos count = some (out,next)) :
    pos.generation = epoch ∧ next.generation = epoch ∧
    out = (Delivery.page xs pos.offset count).filter visible ∧
    next.offset ≤ xs.length ∧ (pos.offset < xs.length → pos.offset < next.offset) := by
  unfold resumeAt at ok
  split at ok
  · rename_i h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    refine ⟨h.1,rfl,rfl,?_⟩
    simp only [Delivery.page,List.length_take,List.length_drop]
    omega
  · contradiction

theorem oldCursor (ops more : List Op) (log : List E) (visible : E → Bool) (offset n : Nat) :
    resumeAt (replay (ops ++ .barrier :: more)).authority.generation log visible
      ⟨(replay ops).authority.generation,offset⟩ n = none := by
  have wrong : (replay ops).authority.generation ≠
      (replay (ops ++ .barrier :: more)).authority.generation :=
    fun eq => staleGeneration ops more ⟨(invariant _).1,eq⟩
  simp [resumeAt,wrong]

theorem sameLength :
    Delivery.page [7] 1 1 = ([] : List Nat) ∧ Delivery.page [8] 1 1 = ([] : List Nat) ∧
    resumeAt 2 [8] (fun _ => true) ⟨1,1⟩ 1 = none ∧
    resumeAt 2 [8] (fun _ => true) ⟨2,0⟩ 1 = some ([8],⟨2,1⟩) := by decide

#print axioms accepted
#print axioms forgotten
#print axioms lostRevision
#print axioms olderRequest
#print axioms page
#print axioms oldCursor
#print axioms sameLength
end Wvn.Lineage
