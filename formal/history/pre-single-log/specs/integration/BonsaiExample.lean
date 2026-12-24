import BonsaiCommit
import DecisionExample
/- A nonempty restricted submit. Revision 0 has readable path 7 and
   hidden path 8. The only edit toggles path 7's executable bit. Its
   data already exists. Only the server needs to stage a TreePack. -/
namespace Wvn.BonsaiExample
open Service Store Graph Index BonsaiCommit Witness

def oldTree : Key := ⟨1,.tree,10,1⟩
def data : Key := ⟨1,.data,11,2⟩
def newTree : Key := ⟨1,.tree,12,3⟩
def initial (p : Key) := p = oldTree ∨ p = data
def nextPack (p : Key) := p = newTree
def index (p : Key) (b : Nat) :=
  (p = oldTree ∧ b = 0) ∨ (p = data ∧ (b = 2 ∨ b = 3)) ∨ (p = newTree ∧ b = 1)
def depends (a b : Nat) := (a = 0 ∨ a = 1) ∧ (b = 2 ∨ b = 3)
def leaves (t : Nat) (p : Nat) : Option Bonsai.TreeEntry :=
  if p = 7 then some (.file 2 (t == 1) 4)
  else if p = 8 then some (.file 3 false 8) else none

def grant : Authority.Grant :=
  ⟨1,2,9,400,fun v => v = 1 ∨ v = 2,fun p => p = 7,no,fun _ => True⟩
def client : Fetch.Client := ⟨⟨grant,2,0,1⟩,44,1⟩

def deadline (p : Key) (owner : Nat) :=
  if p = newTree ∧ owner = 1 then some 200 else none

def row : Session.Row Nat := ⟨2,1,base,0,200⟩
def life : UploadCommit.Lifetime Key := ⟨1,row,fun p => p == newTree,deadline⟩
def record (p : Key) : Reaper.Record where
  row := .absent
  now := 0
  modified := 0
  verifiedBytes := True
  handles := False
  pendingExpiry := deadline p
  planRow := no
  disjoint := fun _ _ _ h => h
  landingPinned := False
  journalActive := False
  confirmed i := i = 1
  backups := fun _ => none
  restoreHolds := no
  readers := fun _ => False
  deleting := False

def req : Request where
  client := client
  writeGrant := grant
  writeVerb := 2
  request := q1
  base := 0
  edits := [(7,.upsertFile 2 true 4 none none)]
  descendants := fun _ _ => False
  references := fun _ _ => False
  submodules := False
  supplied := no
  tree := id
  leaves := leaves
  edge := depends
  index := index
  initial := life
  upload := life
  rows := record
  generation := 1

abbrev H := Service.History depends (member req) id

-- Construct actual reserve and verified PUT steps from any clean cut.
def reserve (s : Cut) (packs : Key → Prop) (i : Nat) :=
  {s with world := {s.world with
    pending := fun p j => s.world.pending p j ∨ packs p ∧ j = i}}

def put (s : Cut) (packs : Key → Prop) (i : Nat) :=
  {s with world := {s.world with
    bytes := fun p => s.world.bytes p ∨ packs p
    confirmed := fun p j => s.world.confirmed p j ∨ packs p ∧ j = i}}

theorem stage (s : Cut) (packs : Key → Prop) (i : Nat) (history : H s)
    (clear : ∀ p, packs p → ¬s.world.deleting p) :
    H (put (reserve s packs i) packs i) := by
  let r := reserve s packs i
  have middle : H r := by
    refine .step history (.storage r.world rfl ?_ (fun _ h => .inl h))
    intro p
    by_cases hit : packs p
    · have move := Physical.Move.reserve (c := key s.world p) i (clear p hit)
      simpa [r,reserve,key,hit] using move
    · simpa [r,reserve,key,hit] using Physical.Move.hold (key s.world p)
  refine .step middle (.storage (put r packs i).world rfl ?_ (fun _ h => .inl h))
  intro p
  by_cases hit : packs p
  · have move := Physical.Move.put (c := key r.world p) i (.inr ⟨hit,rfl⟩)
    simpa [put,key,hit] using move
  · simpa [put,key,hit] using Physical.Move.hold (key r.world p)

def start (s : Cut) (i : Nat) (root : Nat → Prop) :=
  sessions s (Session.start s.ledger i 2 1 200 root)

noncomputable def before := put (reserve (start boot 0 no) initial 0) initial 0
noncomputable def old := Service.commit before depends (member req) id q0 ⟨2,1,no,0,200⟩ initial
noncomputable def openSession := start old 1 base
noncomputable def current := put (reserve openSession nextPack 1) nextPack 1

theorem initialHistory : H old := by
  have h : H (start boot 0 no) :=
    .step .start (.session (.openRow 0 2 1 200 no id (by decide) (by decide)))
  have staged : H before := stage _ _ _ h (fun _ _ => id)
  refine .step staged (.publish q0 ⟨2,1,no,0,200⟩ initial
    ⟨⟨rfl,by decide⟩,rfl,rfl⟩ rfl rfl ?_ (fun _ h => False.elim h) ?_
    (fun p hit => .inr ⟨hit,rfl⟩))
  · exact fun ⟨_,hit,_⟩ => List.not_mem_nil hit
  · intro b visit
    cases (pruned.mp visit).1 with
    | root => exact .inl ⟨oldTree,.inl rfl,rfl,.inl ⟨rfl,rfl⟩⟩
    | edge _ e => exact .inl ⟨data,.inr rfl,rfl,.inr (.inl ⟨rfl,e.2⟩)⟩

theorem now : H current := by
  have h : H openSession := by
    refine .step initialHistory (.session (.openRow 1 2 1 200 base ?_ (by decide) (by decide)))
    exact fun h => h.elim id (by decide)
  exact stage _ _ _ h (fun _ _ => id)

theorem covered : Complete current req := by
  intro b hit
  cases (pruned.mp hit).1 with
  | root => exact .inl ⟨newTree,rfl,rfl,.inr (.inr ⟨rfl,rfl⟩)⟩
  | edge _ e => exact .inr ⟨data,.inr (.inr rfl),rfl,.inr (.inl ⟨rfl,e.2⟩)⟩

theorem pending :
    Reaper.cell (record newTree) = key current.world newTree := by
  simp [Reaper.cell,Reaper.current,Reaper.reader,record,deadline,key,current,put,reserve,
    nextPack,openSession,start,sessions,old,Service.commit,Install.submit,Install.install,
    Install.clear,before,boot,empty,clean,Index.publish,extend,initial,no,newTree,oldTree,data]
  constructor <;> funext i <;> by_cases h : i = 1 <;> simp [h]

theorem edits : Bonsai.Admitted (rights current req) req.base req.edits req.descendants := by
  have one : ∀ p change, req.edits.lookup p = some change →
      p = 7 ∧ change = .upsertFile 2 true 4 none none := by
    intro p c hit
    by_cases h : p = 7
    · subst p
      exact ⟨rfl,(Option.some.inj hit).symm⟩
    · simp [req,List.lookup,show (p == 7) = false from by simpa using h] at hit
  have read : Fetch.effective client 7 :=
    ⟨trivial,by decide,rfl,rfl,.inl rfl,rfl,id⟩
  have edit : write req 7 :=
    ⟨trivial,by decide,rfl,rfl,.inr rfl,rfl,id⟩
  refine ⟨⟨q0.key,.head _,rfl⟩,by simp [req,Bonsai.Sorted],?_,?_,?_,?_⟩
  · intro p c hit
    obtain ⟨rfl,_⟩ := one p c hit
    exact ⟨read,edit⟩
  · intro p c origin hit present
    obtain ⟨_,rfl⟩ := one p c hit
    contradiction
  · exact fun _ _ _ _ h => False.elim h
  · intro p c hit
    obtain ⟨rfl,rfl⟩ := one p c hit
    exact ⟨.inr ⟨0,7,⟨q0.key,.head _,rfl⟩,rfl,read⟩,fun _ h => by contradiction⟩

theorem ready : Ready current req 1 no := by
  refine ⟨⟨⟨rfl,by decide⟩,rfl,rfl⟩,rfl,id,rfl,rfl,rfl,by decide,
    ⟨rfl,rfl,.inr rfl,rfl⟩,trivial,by decide,edits,?_,rfl,.start ⟨by decide,?_⟩,?_,?_,fun _ h => False.elim h,
    rfl,rfl,?_,fun _ => Iff.rfl⟩
  · funext p
    by_cases h : p = 7
    · subst p
      rfl
    · simp [req,leaves,Bonsai.splice,List.lookup,h,show (p == 7) = false from by simpa using h]
  · intro p
    simp [req,life,row,deadline]
  · intro p hit
    have same : p = newTree := by simpa [staged,req,life] using hit
    subst p
    exact ⟨rfl,rfl,pending,rfl,rfl⟩
  · intro p hit
    have same : p = newTree := by simpa [staged,req,life] using hit
    subst p
    change ¬ (key current.world newTree).deleting
    rw [← pending]
    exact id
  · rintro ⟨k,hit,_⟩
    change (k,1) ∈ [(q0.key,0)] at hit
    simp at hit

theorem treeOnly :
    let done := submit current req
    H done ∧ Fetch.IsReadRestricted client ∧
    leaves 1 7 = some (.file 2 true 4) ∧ leaves 1 8 = some (.file 3 false 8) ∧
    (∀ p, staged req p → p.kind = .tree) ∧ done.world.idx.active newTree ∧
    done.world.idx.active data ∧ ¬done.world.pending newTree 1 ∧
    done.db.records q1.key = some (11,21) ∧ done.ledger.rows 1 = none := by
  obtain ⟨result,_,gone,replay,_,hidden,_⟩ := BonsaiCommit.publish now ready covered
  obtain ⟨_,active,free,_⟩ := transfer ready (p := newTree) rfl
  have deny : ¬Fetch.effective client 8 := fun h => (by decide : (8:Nat) ≠ 7) h.2.2.2.2.2.1
  refine ⟨result,fun full => deny (full 8),rfl,hidden 8 deny,?_,active,
    .inl (.inr (.inr rfl)),free,replay,gone⟩
  intro p h
  have same : p = newTree := by simpa [staged,req,life] using h
  rw [same]
  rfl

#print axioms stage
#print axioms initialHistory
#print axioms now
#print axioms covered
#print axioms pending
#print axioms edits
#print axioms ready
#print axioms treeOnly
end Wvn.BonsaiExample
