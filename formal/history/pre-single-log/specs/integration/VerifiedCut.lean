import PackCatalog
import AuthorityLog
import ServiceExample
/- A single Repository cut. Instantiate the service read theorem with
   actual version-8 directory records and the decision's scope counters
   from an external journal prefix. These interfaces are premises, not
   inferred from the presence of files in an object store. -/
namespace Wvn.VerifiedCut
open Evidence PhysicalKey PackCatalog Graph Store
variable {P : Type} {edge : Nat → Nat → Prop} {inside : P → Nat → Prop}
variable {s : Service.State P} {tree : Nat → Nat} {d : Land.Decision} {branch old : Nat}

structure Catalog (P : Type) where
  digest : Digest
  objects : Objects
  key : P → Key

def refines (c : Catalog P) (repo : Nat) (s : Service.State P) (loc : P → Nat → Prop) :=
  ∀ pack id, s.world.idx.active pack → loc pack id →
    (c.key pack).repo = repo ∧ listed c.digest c.objects (c.key pack) id

def stored (c : Catalog P) (repo : Nat) (s : Service.State P)
    (edge : Nat → Nat → Prop) (root : Nat) :=
  ∀ m, Reach edge root m → ∃ pack body i row, s.world.idx.active pack ∧
    s.world.bytes pack ∧ ¬ s.world.deleting pack ∧ (c.key pack).repo = repo ∧
    Located c.digest c.objects (c.key pack) m body i row

theorem material {c : Catalog P} {repo root : Nat}
    (catalog : refines c repo s inside) (readable : Decision.Bytes edge inside s.world root) :
    stored c repo s edge root := by
  intro id path
  obtain ⟨k,active,mem,data,available⟩ := readable _ path
  obtain ⟨same,hit⟩ := catalog _ _ active mem
  obtain ⟨body,i,r,row⟩ := locate hit
  exact ⟨k,body,i,r,active,data,available,same,row⟩

def synchronized (log : List AuthorityLog.Op) (ctx : Context) :=
  ctx.taintGen = (AuthorityLog.replay log).scopes ∧
  ctx.taintedSigner = (AuthorityLog.replay log).revoked

def qualifying (log : List AuthorityLog.Op) (d : Land.Decision) (old : Nat) :=
  ∀ c, c ∈ d.policy old ∨ c ∈ d.policy d.final →
    ∃ r w, r ∈ d.receipts ∧ Matches d.ctx c r w ∧ r.settled ≤ d.ctx.now ∧
      w.taintGen = (AuthorityLog.replay log).scopes d.ctx.repo w.scope ∧
      ¬ (AuthorityLog.replay log).revoked d.ctx.repo r.signer

theorem bothPolicies {log : List AuthorityLog.Op} (sync : synchronized log d.ctx)
    (checked : Land.Justified d old) : qualifying log d old := by
  intro c needed
  have present : ∃ r, r ∈ d.receipts ∧ Accepts d.ctx c r :=
    needed.elim (checked.baseChecks c) (checked.candidateChecks c)
  obtain ⟨r,selected,w,m⟩ := present
  rw [← sync.1,← sync.2]
  exact ⟨r,w,selected,m,m.timely.1.1,m.bound.2.2.2.2,m.timely.2⟩

theorem landing {log : List AuthorityLog.Op} {c : Catalog P}
    (h : Service.History edge inside tree s)
    (current : Service.Current tree s d branch old) (allowed : Land.Allows d old)
    (catalog : refines c d.ctx.repo s inside) (sync : synchronized log d.ctx) :
    Service.History edge inside tree (Service.tip s d.ctx.repo branch d.final) ∧
    qualifying log d old ∧ stored c d.ctx.repo s edge d.ctx.candidate ∧
    stored c d.ctx.repo s edge d.ctx.base ∧
    (∃ start, Approval.Reviewed d.facts start ∧ Reach d.facts.log.parent d.final start ∧
      stored c d.ctx.repo s edge (tree start)) := by
  obtain ⟨after,j,candidate,base,a,reviewed,path,bytes⟩ := Service.landSafe h current allowed
  have repo := j.current.2.2.2.2.1
  rw [← repo] at after
  exact ⟨after,bothPolicies sync j,material catalog candidate,material catalog base,
          a,reviewed,path,material catalog bytes⟩

-- Structural witness, with the two logical IDs used in ServiceExample.
-- Payload contents, digest and signatures are uninterpreted test facts.
open PackBytes PackFormat PackDirectory

def zero : Id := ⟨0 :: List.replicate 31 0,by simp⟩
def one : Id := ⟨1 :: List.replicate 31 0,by simp⟩
def rows : List Row := [⟨0,8,5,1⟩,⟨8,8,5,1⟩]
def data : Bytes := [1,0,1,132,1,244,244,128,1,0,1,132,1,244,244,128]
def witness (digest : Digest) : Body :=
  ⟨data,[zero,one],rows,⟨.tree,⟨[1,0,0],rfl⟩,2,16,1122,
    digest (data ++ index [zero,one] rows)⟩⟩
def table (digest : Digest) : Catalog Unit :=
  ⟨digest,fun _ => bytes (witness digest),fun _ =>
    ⟨1,.tree,readLE (witness digest).footer.digest.val,15⟩⟩

theorem valid (digest : Digest) : Valid digest (witness digest) := by
  refine ⟨?_,rfl,rfl,rfl,?_,?_,?_,?_,rfl⟩
  · have eq : (witness digest).rows.length = (witness digest).ids.length := rfl
    have foot : (footerBytes (witness digest)).length = 64 :=
      footerSize ((parsesIff _ _).mpr rfl)
    rw [bytes,List.length_append,List.length_append,directoryBytes,indexSize eq,foot]
    exact ⟨(by decide : 16 ≤ Windows.limit),rfl,rfl,rfl,by change 1 ≤ 2 ∧ 2 ≤ 262144; decide⟩
  · change [zero,one].Pairwise before
    exact .cons (by intro a h; rw [List.mem_singleton.mp h]; exact .rel (by decide))
      (.cons (by simp) .nil)
  · intro r hr
    change r ∈ [⟨0,8,5,1⟩,⟨8,8,5,1⟩] at hr
    change 0 < r.packed ∧ r.packed < 2^32 ∧ r.plain < 2^32 ∧ r.kind < 2^8 ∧
      r.offset ≤ 16 ∧ r.packed ≤ 16 - r.offset
    simp at hr
    rcases hr with rfl|rfl <;> decide
  · change ∀ r ∈ [⟨0,8,5,1⟩,⟨8,8,5,1⟩], compatible .tree r
    simp [compatible,limit]
  · change [⟨0,8,5,1⟩,⟨8,8,5,1⟩].Pairwise apart
    decide

theorem model (digest : Digest) :
    refines (table digest) Witness.land.ctx.repo ServiceExample.ready Witness.inside := by
  intro pack m _ mem
  refine ⟨rfl,?_⟩
  rcases mem with rfl | rfl
  · exact ⟨witness digest,zero,valid digest,rfl,rfl,rfl,.head _,by decide⟩
  · exact ⟨witness digest,one,valid digest,rfl,rfl,rfl,.tail _ (.head _),by decide⟩

theorem exampleCut (digest : Digest) :
    qualifying [] Witness.land 0 ∧
    stored (table digest) 1 ServiceExample.ready Witness.children 1 ∧
    stored (table digest) 1 ServiceExample.ready Witness.children 0 := by
  have current : Service.Current id ServiceExample.ready Witness.land 7 0 := ⟨rfl,rfl,rfl,rfl⟩
  have ok := landing ServiceExample.submitted current Witness.allowed (model digest)
    (log := []) ⟨rfl,rfl⟩
  exact ⟨ok.2.1,ok.2.2.1,ok.2.2.2.1⟩

#print axioms material
#print axioms bothPolicies
#print axioms landing
#print axioms valid
#print axioms model
#print axioms exampleCut
end Wvn.VerifiedCut
