import CallerGrant
import FrameSelectors

/- PS-WIRE-LOG-06, PS-MUT-00. Compare the authenticated leaf used to
   index replay with the actual selectors extracted from this entry.
   Opened path rules must not change actor or Sponsor attribution. -/
namespace Wvn.ModuleReplay
open WireCbor (Data)
open DelegatedGrant (Grant)
open SlotAuthority (grant Step plain)
open FrameIndependence (Key)

def parties (g : Grant) := (g.actor,g.sponsor)

theorem signed (ok : ApprovalAuthority.token h v c row = some g) : grant row = some g := by
  obtain ⟨raw,sig,vk,rfl,_,read⟩ := ApprovalAuthority.member ok
  simp [DelegatedGrant.read,guard,Option.bind_eq_some_iff] at read
  exact read.1

theorem extracted {rows : List Data} (ok : rows.mapM (ApprovalAuthority.token h v c) = some gs) :
    rows.mapM grant = some gs := by
  induction rows generalizing gs with
  | nil => exact ok
  | cons r rs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨g,head,tail,rest,rfl⟩ := ok
    simp [List.mapM_cons,signed head,ih rest]

theorem openings (ok : DelegatedGrant.attach gs rules = some xs) :
    xs.map parties = gs.map parties := by
  induction gs generalizing rules xs with
  | nil =>
    cases rules <;> simp [DelegatedGrant.attach] at ok
    rw [← ok]
  | cons g gs ih =>
    cases rules with
    | nil => simp [DelegatedGrant.attach] at ok
    | cons h t =>
      simp [DelegatedGrant.attach,Option.bind_eq_some_iff] at ok
      obtain ⟨a,first,as,more,rfl⟩ := ok
      have eq := congrArg parties (DelegatedGrant.opening first).1
      have same : parties g = parties a := eq
      simp only [List.map_cons,same,ih more]

theorem leaf (ok : CallerGrant.tokens c v rows rules = some xs)
    (last : xs.getLast? = some g) :
    ∃ ys u, rows.mapM grant = some ys ∧ ys.getLast? = some u ∧ parties u = parties g := by
  simp [CallerGrant.tokens,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨ys,ts,opened,_⟩ := ok
  have eq := congrArg List.getLast? (openings opened).symm
  simp only [List.getLast?_map,last,Option.map_some,Option.map_eq_some_iff] at eq
  obtain ⟨u,bound,same⟩ := eq
  exact ⟨ys,u,extracted ts,bound,same⟩

def fields (ns : String) (ver : Data) (k : String) (payload : Data)
    (added dropped : List Data) (idem : String) (auth : Data) : List Data :=
  [.text ns,ver,.text k,payload,.array added,.array dropped,.text idem,auth]

def entry (repo ns : String) (ver : Data) (k : String) (payload : Data)
    (added dropped : List Data) (idem : String) (rows rules : List Data) (sig : Data) :=
  Data.array [.text repo,.nat 21,.array (fields ns ver k payload added dropped idem
    (.array [.array rows,.array rules,sig]))]

theorem attribution (ok : CallerGrant.moduleGrant c v raw = some gs)
    (bytes : RecordCbor.decode raw = some (entry r ns ver k data add drop idem rows rules sig))
    (endOfChain : gs.getLast? = some actor) :
    ∃ ys u, rows.mapM grant = some ys ∧ ys.getLast? = some u ∧ parties u = parties actor := by
  obtain ⟨_,m,g,_,_,_,decoded,_,p,tokens,last,_⟩ := CallerGrant.authenticatedModule ok
  rw [bytes] at decoded
  cases decoded
  simp [entry,fields,CallerGrant.projectModule] at p
  obtain ⟨_,rfl⟩ := p
  exact leaf tokens endOfChain

theorem reserves (auth : CallerGrant.moduleGrant c v raw = some gs)
    (bytes : RecordCbor.decode raw = some (entry r ns ver k data add drop idem rows rules sig))
    (endOfChain : gs.getLast? = some actor)
    (row : WorkAccess.extensions s (some r) (fields ns ver k data add drop idem
      (.array [.array rows,.array rules,sig])) = some x) :
    Key.idem (some r) actor.actor idem ∈ x.uses.writes := by
  obtain ⟨ys,u,parsed,last,same⟩ := attribution auth bytes endOfChain
  simp [parties] at same
  simp [fields,WorkAccess.extensions,guard,parsed,last,Option.bind_eq_some_iff] at row
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := row
  simp [plain,WorkAccess.moduleKeys,same.1]

theorem writer (ok : WorkAccess.extensions s scope (fields ns ver event payload add drop key .null) = some x) :
    ∃ node, s.writer = some node ∧ Key.idem scope node key ∈ x.uses.writes := by
  simp [fields,WorkAccess.extensions,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,ok⟩ := ok
  split at ok
  · split at ok
    · simp [Option.bind_eq_some_iff] at ok
      obtain ⟨_,node,e,rfl⟩ := ok
      exact ⟨node,e,by simp [plain,WorkAccess.moduleKeys]⟩
    · contradiction
  · contradiction

-- The outer selector retains the reservation. It also tracks control
-- dependencies, which are orthogonal to the idempotency write.
theorem body (tag : LogSchemas.inspect (.array [.text r,.nat 21,.array fs]) = some 21)
    (ok : FrameSelectors.select s (.array [.text r,.nat 21,.array fs]) = some x) :
    ∃ y, WorkAccess.extensions s (some r) fs = some y ∧ y.uses.writes = x.uses.writes := by
  simp only [FrameSelectors.select,QueueKeys.project,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨raw,h,_,_,out⟩ := ok
  simp [FrameSelectors.core,tag,LogSchemas.overrideClock,FrameSelectors.body,
    SequenceWire.readString,Option.bind_eq_some_iff] at h
  obtain ⟨y,e,rfl⟩ := h
  cases out
  exact ⟨y,e,by simp [SlotAuthority.add,plain]⟩

theorem actual (ok : CallerGrant.moduleGrant c v raw = some gs)
    (bytes : RecordCbor.decode raw = some (entry r ns ver k data add drop idem rows rules sig))
    (endOfChain : gs.getLast? = some actor)
    (slot : FrameSelectors.select s (entry r ns ver k data add drop idem rows rules sig) = some x) :
    Key.idem (some r) actor.actor idem ∈ x.uses.writes := by
  obtain ⟨d,_,_,_,_,_,decoded,shape,_⟩ := CallerGrant.authenticatedModule ok
  rw [bytes] at decoded
  cases decoded
  obtain ⟨y,read,eq⟩ := body shape slot
  exact eq ▸ reserves ok bytes endOfChain read

-- This excludes a conflicting client anywhere in the frame and in either
-- relative order. pairwise_iff_forall_sublist also handles duplicate rows.
theorem protectedCell (ok : FrameSelectors.batch s es = some steps)
    (order : [x,y].Sublist steps ∨ [y,x].Sublist steps)
    (writes : Key.idem r actor key ∈ x.uses.writes)
    (also : Key.idem r actor key ∈ y.uses.writes) : False := by
  have all := (FrameSelectors.independentAtCut ok).2.2
  rw [List.pairwise_map,List.pairwise_iff_forall_sublist] at all
  have distinct : FrameIndependence.independent x.uses y.uses = true :=
    order.elim (fun h => all h) (fun h => FrameIndependence.symm (all h))
  exact FrameIndependence.exclude (Bool.and_eq_true_iff.mp distinct).1 writes (.inr also)

#print axioms signed
#print axioms extracted
#print axioms openings
#print axioms leaf
#print axioms attribution
#print axioms reserves
#print axioms writer
#print axioms body
#print axioms actual
#print axioms protectedCell

end Wvn.ModuleReplay
