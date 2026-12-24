import SlotAuthority

/- PS-WIRE-LOG-01..02. All entries use the same pre-frame identity
   index. Revocation keeps the historic key-to-issuer association.
   These selectors compute dependencies, not signature validity. -/
namespace Wvn.ControlAccess
open SlotAuthority FrameIndependence
open WireCbor (Data)
open SequenceWire (Digest readString readDigest)

def learn (d : Digest) (p : String) (s : Index) :=
  { s with issuers := (d,p) :: s.issuers }

def singleton : Step := plain [.epochFenceAll] [.epochFenceAll]

def genesis : Data → Option Step
  | .array (_::_::_::_::.text p::k::_::.text w::_) => do
    let d ← Digest.read k
    return {singleton with effect := fun s => learn d p {s with writer := some w}}
  | _ => none

def added : Data → Option (Option Digest)
  | .null => some none
  | .array [k,_] => return some (← Digest.read k)
  | _ => none

def newKey (d : Digest) : Key := .globalKey (CheckedFrame.key d)

def rotate (k : Nat) (p : String) (fresh old : Option Digest) : Step :=
  ⟨⟨[],.keyOwner k p :: (fresh.toList ++ old.toList).map newKey⟩,
    match fresh with
    | some d => if k = 1 then learn d p else id
    | none => id⟩

def revocation : Data → Option (List Key)
  | .array [.nat 0,d] => return [.globalKey (← hexId d)]
  | .array [.nat 1,.text p] => some [.principal p,.globalAdminSet]
  | .array [.nat 2,.array [.text p,_]] => some [.runner p,.keyOwner 2 p]
  | .array [.nat 3,.bytes id] => some [.tokenChain id.data.toList]
  | .array [.nat 4,.text p] => some [.keyOwner 1 p]
  | .array [.nat 5,.text p] => some [.keyOwner 3 p]
  | _ => none

def assign (r : Option String) (p : String) (k : Nat) : Step :=
  plain [.principal p] (.role r p k :: if k = 0 then [.globalAdminSet] else [])

def mutation : Nat → Data → Option Step
  | 2,.array [.text id,_,_] => some (plain [] [.globalId id,.repoRoster id])
  | 3,.array [.text id,_,.text sponsor,d] => do
    let ks := (← added d).toList.map newKey
    return plain (if id = sponsor then [] else [.principal sponsor])
      ([.globalId id,.principal id,.keyOwner 0 id] ++ ks)
  | 4,.array [.array [.nat k,.text id],new,old] =>
    return rotate k id (← added new) (← readDigest old)
  | 5,.array [.nat k,.array [.text p,d,_]] => do
    let kid ← Digest.read d
    return ⟨⟨[],[.globalId p,newKey kid,.keyOwner (if k = 0 then 1 else 3) p]⟩,
      if k = 0 then learn kid p else id⟩
  | 6,.array [.text p,d,_,_,_] =>
    return plain [] [.globalId p,.globalKey (← hexId d),.keyOwner 2 p,.runner p]
  | 7,.array [.nat 0,.array [_,r,.text p,.nat k]] => return assign (← readString r) p k
  | 7,.array [.nat 1,.array [_,.text r,.text p]] =>
    some (plain [.runner p] [.runnerRepo r p])
  | 7,.array [.nat 2,.array [.text r,.text br]] =>
    -- FrameSelectors adds the common RepoRoster read once per local entry.
    some (plain [.repoBranchTip r br] [.allBranchTips r])
  | 8,.array [sub,_] => return plain [] (← revocation sub)
  | _,_ => none

def operator (r : Option String) (t : Nat) (row : Data) : Option Step := do
  let (votes,payload) ← command r t row
  return add votes (← mutation t payload)

theorem enrolled : owners (learn d p s) d = some p := by
  simp [owners,learn]

theorem rotated : owners ((rotate 1 p (some d) old).effect s) d = some p := by
  exact enrolled

theorem revoker (claims : chain s xs = some ks) (here : row ∈ xs)
    (bound : grant row = some g) (resolved : owners s g.issuer = some who)
    (uses : ∀ k ∈ ks, k ∈ x.reads)
    (writes : revocation (.array [.nat 4,.text who]) = some ys)
    (full : ∀ k ∈ ys, k ∈ y.writes) : admit [y,x] = false := by
  simp [revocation] at writes
  subst ys
  apply Bool.eq_false_iff.mpr
  intro valid
  exact pairConflict valid (full _ (.head _)) (Or.inl (uses _ (issuerRead claims here bound resolved)))

theorem rotateReserves (k : Nat) : Key.keyOwner k p ∈ (rotate k p ds old).uses.writes :=
  .head _

theorem assignReserves : Key.role r p k ∈ (assign r p k).uses.writes := .head _

theorem selectPrimary :
    mutation 7 (.array [.nat 2,.array [.text r,.text br]]) =
      some (plain [.repoBranchTip r br] [.allBranchTips r]) := rfl

#print axioms selectPrimary
#print axioms enrolled
#print axioms rotated
#print axioms revoker
#print axioms rotateReserves
#print axioms assignReserves

end Wvn.ControlAccess
