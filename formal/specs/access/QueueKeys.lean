import SlotAuthority

/- PS-MUT-00, PS-WIRE-TOK-01 and PS-WIRE-LOG-05. The selectors use the
   authorized Enqueue's credentials even if the head has been restacked.
   Resolve the token issuer at admission. A holder can sign a child. -/
namespace Wvn.QueueKeys
open SlotAuthority FrameIndependence
open WireCbor (Data)

def tokenKeys (s : Index) (sponsor : String) (rows : List Data) : Option (List Key) := do
  let gs ← rows.mapM grant
  let first ← gs.head?
  let owner ← owners s first.issuer
  return [.principal sponsor, .globalKey (CheckedFrame.key first.issuer), .keyOwner 1 owner] ++
    gs.flatMap fun g => .principal g.actor :: .tokenChain g.id ::
      (g.holder.toList.map fun d => .globalKey (CheckedFrame.key d))

def credentials (s : Index) (sponsor : String) : Data → Option (List Key)
  | .array [.nat 0,.array [k,_]] => return [.principal sponsor,.globalKey (← hexId k)]
  | .array [.nat 1,.array [.array xs,_,_]] => tokenKeys s sponsor xs
  | .array [.nat 2,.array []] => some []
  | _ => none

def groupId : Data → Option String
  | .array (.text g::_) => some g
  | _ => none

def atSite (r b c : String) (x : Admission) :=
  x.repo == r && x.branch == b && x.change == c

def item : Data → Option String
  | .array (.text c::_) => some c
  | _ => none

def landed (r b : String) (xs : List Data) (q : Admission) :=
  q.repo == r && q.branch == b && (xs.filterMap item).contains q.change

def fromWindow (q : List Admission) : Data → List Admission
  | .array [.text r,.nat 17,.array (_::.array (_::.text b::_::_::_::.array xs::_)::_)] =>
    q.filter (landed r b xs)
  | _ => []

def reservations (a : Admission) :=
  a.credentials ++ a.sponsor.toList.flatMap fun p => RoleMatrix.reads a.repo p 16

def autoReads (q : List Admission) (d : Data) :=
  match d with
  | .array [_,.nat 17,.array fs] =>
    match fs.getLast? with
    | some (.array [.nat 2,.array []]) => (fromWindow q d).flatMap reservations
    | _ => []
  | _ => []

def proposed : Data → Option String
  | .array [_,.nat 16,.array (.array [.nat 0,.array [_,_,_,_,_,g]]::_)] => groupId g
  | _ => none

def spent (q : List Admission) (es : List Data) :=
  (es.flatMap (fromWindow q)).filterMap Admission.group

def disjoint (q : List Admission) (es : List Data) :=
  let ids := spent q es
  (es.filterMap proposed).all fun g => !ids.contains g

-- The operator carries no Repository override. The visible envelope is
-- the only place that determines which queue the operation can modify.
inductive Mutation
  | keep
  | enqueue (branch change : String) (group sponsor : Option String) (credentials : List Key)
  | erase (target : Admission → Bool)

def Mutation.run (r : String) : Mutation → List Admission → List Admission
  | .keep => id
  | .enqueue b c g p ks => fun q => ⟨r,b,c,g,p,ks⟩ :: q.filter (fun x => !atSite r b c x)
  | .erase p => fun q => q.filter (fun x => !(x.repo == r && p x))

-- Every index update is selected at the same immutable prefix.
def mutation (s : Index) : Nat → List Data → Option Mutation
  | 16,[.array [.nat 0,.array [_,.text b,.text c,_,_,g]],_,.text sponsor,_,_,auth] => do
    let keys ← credentials s sponsor auth
    return .enqueue b c (groupId g) (if keys.isEmpty then none else some sponsor) keys
  | 16,.array [_,.array (.text b::.text c::_)]::_ =>
    some (.erase fun x => x.branch == b && x.change == c)
  | 17,_::.array (_::.text b::_::_::_::.array xs::_)::_ =>
    some (.erase fun x => x.branch == b && (xs.filterMap item).contains x.change)
  | 11,.text c::.nat a::_ =>
    if a == 0 then some .keep else some (.erase fun x => x.change == c)
  | 10,.text c::args =>
    match args.getLast? with
    | some (.array [.nat 2,_]) => some .keep
    | _ => some (.erase fun x => x.change == c)
  | _,_ => some .keep

def transition (s : Index) : Data → Option (List Admission → List Admission)
  | .array [.text r,.nat t,.array args] =>
    return Mutation.run r (← mutation s t args)
  | _ => some id

-- Only the issuer registry from the global cut is needed to reconstruct
-- admissions. No other selector may change the stored caller credentials.
def project (s : Index) (d : Data) (base : Step) : Option Step := do
  let f ← transition { issuers := s.issuers } d
  let reads := base.uses.reads ++ autoReads s.admissions d
  return ⟨⟨reads,base.uses.writes⟩,fun t =>
    {base.effect t with admissions := f t.admissions}⟩

theorem consumed (ok : disjoint q es = true) (enq : e ∈ es) (offer : proposed e = some g)
    (win : w ∈ es) (member : a ∈ fromWindow q w) (used : a.group = some g) : False := by
  have found := List.all_eq_true.mp ok g (List.mem_filterMap.mpr ⟨e,enq,offer⟩)
  have m : g ∈ spent q es :=
    List.mem_filterMap.mpr ⟨a,List.mem_flatMap.mpr ⟨w,win,member⟩,used⟩
  simp [m] at found

theorem orderFree {q : List Admission} (same : es.Perm fs) :
    disjoint q es = disjoint q fs := by
  have unchanged : ∀ a, a ∈ spent q es ↔ a ∈ spent q fs := by
    intro g
    simp only [spent,List.mem_filterMap,List.mem_flatMap,same.mem_iff]
  apply Bool.eq_iff_iff.mpr
  simp [disjoint,same.mem_iff,unchanged]

theorem direct (parsed : hexId k = some d) :
    credentials s p (.array [.nat 0,.array [k,sig]]) =
      some [.principal p,.globalKey d] := by simp [credentials,parsed]

theorem lineage (ok : tokenKeys s p rows = some ks) :
    ∃ gs first owner, rows.mapM grant = some gs ∧ gs.head? = some first ∧
      owners s first.issuer = some owner ∧
      Key.principal p ∈ ks ∧ Key.globalKey (CheckedFrame.key first.issuer) ∈ ks ∧
      Key.keyOwner 1 owner ∈ ks ∧
      ∀ a ∈ gs, Key.principal a.actor ∈ ks ∧ Key.tokenChain a.id ∈ ks ∧
        ∀ d ∈ a.holder, Key.globalKey (CheckedFrame.key d) ∈ ks := by
  simp [tokenKeys,Option.bind_eq_some_iff] at ok
  obtain ⟨gs,h,first,u,issuer,v,rfl⟩ := ok
  refine ⟨gs,first,issuer,h,u,v,by simp,by simp,by simp,?_⟩
  intro a m
  constructor
  · apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    exact ⟨a,m,by simp⟩
  constructor
  · apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    exact ⟨a,m,by simp⟩
  · intro d use
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    exact ⟨a,m,by simp [show a.holder = some d from use]⟩

theorem roleRead {a : Admission} (signed : a.sponsor = some p)
    (sel : k = Key.role none p 0 ∨ ∃ i ∈ RoleMatrix.required 16, k = Key.role (some a.repo) p i) :
    k ∈ reservations a := by
  rcases sel with rfl | ⟨i,m,rfl⟩
  · simp [reservations,signed,RoleMatrix.reads]
  · simp [reservations,signed,RoleMatrix.reads,m]

theorem reserved (d : Data) (taken : a ∈ fromWindow q d) (k : Key) (m : k ∈ reservations a)
    (auto : autoReads q d = (fromWindow q d).flatMap reservations) :
    k ∈ autoReads q d := auto ▸ List.mem_flatMap.mpr ⟨a,taken,m⟩

theorem revocation (k : Key) (read : k ∈ a.reads) (write : k ∈ b.writes) :
    independent a b = false ∧ independent b a = false := by
  have conflict : independent b a ≠ true :=
    fun ok => exclude (Bool.and_eq_true_iff.mp ok).1 write (Or.inl read)
  exact ⟨Bool.eq_false_iff.mpr (fun ok => conflict (FrameIndependence.symm ok)),
    Bool.eq_false_iff.mpr conflict⟩

#print axioms consumed
#print axioms orderFree
#print axioms direct
#print axioms lineage
#print axioms roleRead
#print axioms reserved
#print axioms revocation
end Wvn.QueueKeys
