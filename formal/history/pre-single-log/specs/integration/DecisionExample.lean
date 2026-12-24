import DecisionSafety
import Sessions
/-
Non-vacuity of the shared proof. The first publication installs a Pack
with two members. Revision 1 later reuses the second member and depends
on Revision 0's root. Its new policy requires a different environment.
The example uses symbolic identities for two externally verified Receipts.
-/
namespace Wvn.Witness
open Wvn.Store Wvn.Publication Wvn.Index Wvn.Graph Wvn.Evidence
abbrev S := World Nat Unit

def children (a b : Nat) := a = 1 ∧ b = 0
def inside (_ : Unit) (b : Nat) := b = 0 ∨ b = 1
def base (b : Nat) := b = 0
def no (_ : Nat) := False
def createDB : DB := ⟨fun _ => none,fun _ _ => no,fun i => i < 2,[],0⟩
def q0 : Request := ⟨⟨1,2,0⟩,10,20,0,no,0,0⟩
def q1 : Request := ⟨⟨1,2,1⟩,11,21,1,no,1,1⟩
def input (q : Request) : Input := ⟨q,True,True,True⟩
def old : DB := Publication.insert createDB q0
def db : DB := Publication.insert old q1
def reserved : S := {empty with pending := fun _ n => n = 0}
def written : S :=
  {reserved with bytes := fun _ => True, confirmed := reserved.pending}
def cached : S :=
  {empty with bytes := fun _ => True
              idx := publish empty.idx children inside no 0 (fun _ => True) no}

theorem firstRead : Joint.Run children inside id cached old := by
  have boot : Joint.Run children inside id empty createDB :=
    .start createDB (fun _ => rfl) rfl rfl
  have a : Joint.Run children inside id reserved createDB := by
    refine .background boot (.normal (.hold _) ?_ (fun _ h => False.elim h)) (fun _ _ _ h => h)
    intro p
    simpa [key,reserved,empty] using
      (Physical.Move.reserve (c := key (empty : S) p) 0 (fun h => h))
  have b : Joint.Run children inside id written createDB := by
    refine .background a (.normal (.hold _) ?_ (fun _ h => False.elim h)) (fun _ _ _ h => h)
    intro p
    simpa [key,written,reserved,empty] using
      (Physical.Move.put (c := key reserved p) 0 rfl)
  let a0 : Joint.Admission children inside written 0 0 :=
    {base := no, added := fun _ => True, remaining := no,
     baseRetained := fun _ h => False.elim h, consume := fun _ h => False.elim h,
     accounted := by
       intro b visit
       have path := (pruned.mp visit).1
       cases path with
       | root => exact .inl ⟨(),True.intro,.inl rfl⟩
       | edge _ e => exact .inl ⟨(),True.intro,.inl e.2⟩ }
  have eq : Publication.decide createDB (input q0) = (old,.accepted 20) :=
    fresh True.intro rfl (by change 0 < 2; decide) True.intro rfl True.intro
  have diff : (Publication.decide createDB (input q0)).1 ≠ createDB := by
    rw [eq]
    exact fun h => (by decide : (1:Nat) ≠ 0) (congrArg DB.epoch h)
  have change : Joint.Run children inside id cached (Publication.decide createDB (input q0)).1 := by
    refine .write b _ diff a0 rfl ?_ rfl
    intro p
    simpa [key,cached,written,reserved,empty,publish,extend,clean,Physical.release,funext_iff] using
      (Physical.Move.activate (c := key written p) 0 rfl)
  rw [eq] at change
  exact change

def row : Session.Row Nat := ⟨2,1,base,0,10⟩
def ledger : Session.Ledger Nat := ⟨5,fun i => i = 1,fun i => if i = 1 then some row else none⟩
def finalState : S :=
  {cached with idx := publish cached.idx children inside base 1 (fun _ => False) cached.idx.pins}

theorem secondRead : Joint.Run children inside id finalState db := by
  have actor : Session.Authorized ledger q1 row := ⟨⟨rfl,by decide⟩,rfl,rfl⟩
  have supplied : ∀ b, Visit children base 1 b →
      Has inside (fun _ => False) b ∨ Has inside cached.idx.active b := by
    intro b visit
    refine .inr ⟨(),.inr True.intro,?_⟩
    cases (pruned.mp visit).1 with
    | root => exact .inr rfl
    | edge _ e => exact .inl e.2
  let a1 := Session.admission (s := cached) actor
    (fun _ h => .inr h) (fun _ => False) supplied
  have eq : Publication.decide old (input q1) = (db,.accepted 21) :=
    fresh True.intro rfl (by change 1 < 2 ∧ (1:Nat) ≠ 0; decide) True.intro rfl True.intro
  have diff : (Publication.decide old (input q1)).1 ≠ old := by
    rw [eq]
    exact fun h => (by decide : (2:Nat) ≠ 1) (congrArg DB.epoch h)
  have change : Joint.Run children inside id finalState (Publication.decide old (input q1)).1 := by
    refine .write firstRead _ diff a1 rfl ?_ rfl
    intro p
    simp [key,finalState,publish,extend]
    exact .hold _
  rw [eq] at change
  exact change

def emptyLocks : Approval.Locks := ⟨no,no,no,no,no,no,no,no,no,no,no⟩

noncomputable def facts : Approval.Facts where
  repo := 1
  change := 1
  log := Evolog.add Evolog.start 1 no
  tree := id
  base := fun _ => 0
  review repo change rev tree baseTree :=
    repo = 1 ∧ change = 1 ∧ rev = 1 ∧ tree = 1 ∧ baseTree = 0
  cleanRebase := fun _ _ _ => none
  sameMetadata := fun _ _ => False
  content := fun _ _ => none
  site := fun _ _ _ => ⟨.unknown,false,false,false,false⟩
  allowProse := False
  output := fun _ _ _ _ => ⟨False,False,False,False,False,False,emptyLocks⟩
  protectedChecks := no
  windowTip := 1

def bind : Binding := ⟨1,false,17,1,1,some 0,0⟩
def receipt (env : Nat) : Receipt :=
  ⟨12,13,true,14,15,some 16,18,some bind,19,some env,98,11,1⟩
def check (env : Nat) : Check :=
  ⟨11,13,14,(· = 15),16,18,false,17,true,0,(· = env),some 2,true,some 1⟩

def ctx : Context where
  repo := 1
  candidate := 1
  base := 0
  now := 100
  verified r := r = receipt 0 ∨ r = receipt 1
  enrolled repo platform _ signer := repo = 1 ∧ platform = 14 ∧ signer = 12
  successful r := r = receipt 0 ∨ r = receipt 1
  digest tree _ := tree
  staging _ _ _ := 19
  taintGen := fun _ _ => 0
  taintedSigner := fun _ _ => False

noncomputable def land : Land.Decision where
  facts := facts
  expected := 0
  final := 1
  ctx := ctx
  conflicts := no
  policy rev := [check rev]
  needsOwner _ _ := True
  ownerSignoff tip change rev := tip = 0 ∧ change = 1 ∧ rev = 1
  receipts := [receipt 0,receipt 1]

theorem evidence (env : Nat) (permitted : env = 0 ∨ env = 1) :
    Accepts ctx (check env) (receipt env) := by
  have signed : receipt env = receipt 0 ∨ receipt env = receipt 1 :=
    permitted.imp (congrArg receipt) (congrArg receipt)
  refine ⟨bind, signed, ⟨⟨rfl,rfl,rfl⟩,rfl⟩,signed,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,
    ⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,fun _ => rfl,rfl,rfl,⟨env,rfl,rfl⟩,⟨?_,?_⟩,⟨rfl,by simp [check,receipt]⟩⟩
  · exact ⟨by change 98 ≤ 100; decide,by simp [check,ctx,receipt]⟩
  · exact fun h => h

theorem distinct : ¬∃ r, Accepts ctx (check 0) r ∧ Accepts ctx (check 1) r := by
  rintro ⟨r,⟨_,a⟩,⟨_,b⟩⟩
  obtain ⟨x,xe,xok⟩ := a.env
  obtain ⟨y,ye,yok⟩ := b.env
  have eq := Option.some.inj (xe.symm.trans ye)
  exact (by decide : (0:Nat) ≠ 1) ((show x = 0 from xok).symm.trans (eq.trans yok))

theorem allowed : Land.Allows land 0 := by
  refine ⟨⟨rfl,rfl,?_,fun h => h,rfl,rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩,?_,?_⟩
  · intro h
    change ((False ∧ ¬ False) ∨ h = 1) ↔ h = 1
    simp
  · exact ⟨1,⟨.inr rfl,rfl,rfl,rfl,rfl,rfl⟩,.inl rfl⟩
  · apply (exactDecision _ _ _ _).mpr
    constructor
    · intro c member
      have eq : c = check 0 := List.mem_singleton.mp member
      subst c
      exact ⟨receipt 0,.head _,evidence 0 (.inl rfl)⟩
    · intro c member
      have eq : c = check 1 := List.mem_singleton.mp member
      subst c
      exact ⟨receipt 1,.tail _ (.head _),evidence 1 (.inr rfl)⟩

theorem linked : Decision.AtCut children inside finalState db land 0 := by
  constructor
  · exact secondRead
  · exact .append .empty (fun h => h) (fun _ h => False.elim h)
  · intro x known
    change False ∨ x = 1 at known
    rcases known with impossible | eq
    · contradiction
    · subst x
      exact ⟨q1.key,.head _⟩
  · exact ⟨q0.key,.tail _ (.head _)⟩
  · funext x
    change (x = 1) = ((False ∧ ¬ False) ∨ x = 1)
    simp

theorem success :
    Land.advance 0 [land] = some 1 ∧
    Decision.Bytes children inside finalState 1 ∧
    Decision.Bytes children inside finalState 0 := by
  have result := Decision.landing linked allowed
  exact ⟨(Land.prefixSafety _ _ _).mpr (.cons ((Land.exact _ _).mp allowed) (.refl _)),
    result.2.1,result.2.2.1⟩

#print axioms firstRead
#print axioms secondRead
#print axioms evidence
#print axioms distinct
#print axioms allowed
#print axioms linked
#print axioms success
end Wvn.Witness
