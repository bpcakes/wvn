import PolicyCut
/- §7.3. A canonical Definition supplies one identity for its entire
   decoded body except the Check ID and max_age_ms. The identity includes
   all variant, driver, environment, scope and discovery settings. -/
namespace Wvn.PolicyDecision
open Evidence PolicyCut

structure Definition where
  id : Nat
  body : Nat
  age : Option Nat
  deriving DecidableEq

structure Config where
  owners : List Nat
  autonomy : Nat
  drivers : Nat
  other : Nat
  defs : List Definition
  ready : List Definition
  landing : List Definition
  advisory : List Definition

def decode (d : Definition) : Check :=
  ⟨d.id,d.body,0,fun _ => False,0,0,false,0,false,0,fun _ => False,d.age,false,none⟩

def encode (c : Check) : Definition := ⟨c.id,c.project,c.maxAge⟩
def items (ds : List Definition) := ds.map decode
def policy (a : Config) : Policy :=
  ⟨0,a.owners,a.autonomy,a.drivers,items a.ready,items a.landing,items a.advisory,items a.defs,a.other⟩

theorem inverse (xs : List Definition) : (items xs).map encode = xs := by
  induction xs <;> simp_all [items,Function.comp_def,decode,encode]

theorem same {a b : List Definition} : items a = items b ↔ a = b :=
  ⟨fun h => by simpa [inverse] using congrArg (List.map encode) h,congrArg items⟩

def added (ds xs ys : List Definition) : Bool :=
  ds.any fun d =>
    (xs.all fun old => decide (old.id ≠ d.id)) &&
    (List.range (xs.length+1)).any fun i => decide (ys = xs.take i ++ d :: xs.drop i)

theorem inserted {ds xs ys : List Definition} :
    added ds xs ys = true ↔ InsertId (items ds) (items xs) (items ys) := by
  simp only [added,List.any_eq_true,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range]
  constructor
  · rintro ⟨d,hd,fresh,i,_,rfl⟩
    refine ⟨decode d,items (xs.take i),items (xs.drop i),List.mem_map_of_mem hd,?_,?_,?_⟩
    · intro c member
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp member
      exact fresh _ h
    · simp [items]
    · simp [items]
  · rintro ⟨c,l,r,member,fresh,before,after⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp member
    have old := congrArg (List.map encode) before
    have new := congrArg (List.map encode) after
    simp only [inverse,List.map_append,List.map_cons] at old new
    refine ⟨d,hd,fun x h => fresh (decode x) (List.mem_map_of_mem h),(l.map encode).length,?_,?_⟩
    · rw [old,List.length_append]; omega
    · rw [old,new]; simp [encode,decode]

def update (k n : Nat) (d : Definition) :=
  if d.id = k then {d with age := some n} else d

def changed (k n : Nat) (a b : Config) :=
  decide (b.defs = a.defs.map (update k n) ∧ b.ready = a.ready.map (update k n) ∧
    b.landing = a.landing.map (update k n) ∧ b.advisory = a.advisory.map (update k n))

def reduceAge (a b : Config) : Bool :=
  a.defs.any fun d => b.defs.any fun e =>
    match d.age,e.age with
    | some old, some n => decide (n < old) && changed d.id n a b
    | _,_ => false

theorem mapped (xs : List Definition) (k n : Nat) :
    (items xs).map (lower k n) = items (xs.map (update k n)) := by
  simp only [items,List.map_map]
  apply List.map_congr_left
  intro d _
  by_cases h : d.id = k <;> simp [lower,update,decode,h]

theorem reduces {a b : Config} :
    reduceAge a b = true ↔ LowerAge (policy a) (policy b) := by
  simp only [reduceAge,List.any_eq_true,LowerAge,policy,mapped,same]
  constructor
  · rintro ⟨d,hd,e,_,ok⟩
    cases old : d.age <;> cases newer : e.age <;> simp [old,newer,changed] at ok
    exact ⟨decode d,List.mem_map_of_mem hd,_,_,old,ok.1,ok.2⟩
  · rintro ⟨c,present,old,n,h,lt,defs,ready,landing,advisory⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp present
    change d.age = some old at h
    refine ⟨d,hd,update d.id n d,?_,?_⟩
    · rw [defs]; exact List.mem_map_of_mem hd
    · have value : (update d.id n d).age = some n := by simp [update]
      rw [h,value]
      simp only [changed,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨lt,defs,ready,landing,advisory⟩

def lists (a b : Config) :=
  (decide (a.defs = b.defs) &&
    ((decide (a.ready = b.ready) && decide (a.landing = b.landing) &&
      (decide (a.advisory = b.advisory) || added a.defs a.advisory b.advisory)) ||
     (decide (a.ready = b.ready) && added a.defs a.landing b.landing && decide (a.advisory = b.advisory)) ||
     (added a.defs a.ready b.ready && decide (a.landing = b.landing) && decide (a.advisory = b.advisory)))) ||
  reduceAge a b

def allowed (a b : Config) :=
  decide (a.owners = b.owners ∧ a.autonomy = b.autonomy ∧ a.drivers = b.drivers ∧ a.other = b.other) &&
  lists a b

theorem exactPolicy (a b : Config) :
    allowed a b = true ↔ noWeaker (policy a) (policy b) := by
  simp only [allowed,lists,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,inserted,reduces,
    noWeaker,Lists,policy,same,and_assoc,or_assoc]

#print axioms inverse
#print axioms same
#print axioms inserted
#print axioms mapped
#print axioms reduces
#print axioms exactPolicy
end Wvn.PolicyDecision
