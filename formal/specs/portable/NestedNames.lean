import ScopeDisclosure
import ApprovalAuthority
import CompanionRecords

/- PS-WIRE-TOK-01, PS-WIRE-REL-01. Verify the shape of the disclosed
   authority fields. Commitments replace plaintext lists. PolicyConfig
   may explicitly name a downstream Repository. Checking authorization
   uses a separate root-bound lookup. Hash confidentiality, application
   text, lengths and timing are outside this structural theorem. -/
namespace Wvn.NestedNames
open WireCbor (Data)
open ScopeDisclosure
open EntryMerkle (Item Hash)
open BundleScope (visible)
open DelegatedGrant (Grant extract)

def localGrant : Data → Bool
  | .array [.bytes bs,_] => (extract bs).isSome
  | _ => false

def approval : Data → Bool
  | .array [_,.array [.nat 0,_],_] => true
  | .array [_,.array [.nat 1,.array [.array xs,_]],_] => xs.all localGrant
  | _ => false

def caller : Data → Bool
  | .array [.nat 0,_] | .array [.nat 2,.array []] => true
  | .array [.nat 1,.array [.array xs,_,_]] => xs.all localGrant
  | _ => false

def landing : Data → Bool
  | .array (_::a::_) => approval a
  | _ => false

def grants (repo : String) : Data → Bool
  | .array [.text r,.nat 12,.array [a,_,_]] => decide (r = repo) && approval a
  | .array [.text r,.nat 17,.array [_,.array [_,_,_,_,_,.array xs,_,_,_,_,_,_],_,_,_,_,auth]] =>
    decide (r = repo) && xs.all landing && caller auth
  | .array [_,.nat 21,.array [_,_,_,_,_,_,_,.null]] => true
  | .array [_,.nat 21,.array [_,_,_,_,_,_,_,.array [.array xs,_,_]]] => xs.all localGrant
  | .array [.text r,.nat 18,.array [.nat 0,.array fs]]
  | .array [.text r,.nat 19,.array [_,.array fs]] =>
    decide (r = repo) && fs.getLast?.any caller
  | .array [_,.nat t,.array fs] =>
    if t ∈ [10,11,15,16] then fs.getLast?.any caller
    else decide (t ∉ [12,17,19,21])
  | _ => false

def task : Data → Bool
  | .array [.text _,.text _] => true
  | _ => false

def declared (b c : List Data) : Data → Bool
  | .array [.text r,.text branch,_,_] =>
    (b ++ c).any fun x => match x with
      | .array [.text id,.text s,_,_] => decide (id = r ∧ s = branch)
      | _ => false
  | _ => false

def member (repo : String) (kind : Nat) (bs : ByteArray) : Bool :=
  RepoPath.segment repo && (RecordCbor.decode bs).any fun d =>
    match kind,d with
    | 7,.array [_,_,.array xs,_] => SignedRecords.intent d && xs.all task
    | 13,_ => CompanionRecords.policy d
    | _,_ => false

def names (repo : String) (xs : List Cell) :=
  (xs.filterMap reveal).all (fun e => grants repo e.body)

variable {hash : Hash}

theorem projected (bound : Bound hash c a n es xs)
    (ok : cells hash c a (some r) n xs = some ns) :
    names r xs = true ↔ ∀ e ∈ es, visible (some r) e = true → grants r e.body = true := by
  rw [names,exactProjection bound ok]
  simp only [List.all_eq_true,List.mem_filter,and_imp]

theorem single (h : localGrant (.array [.bytes bs,s]) = true) :
    ∃ g, extract bs = some g := by
  cases result : extract bs with
  | none => simp [localGrant,result] at h
  | some g => exact ⟨g,rfl⟩

theorem everyAncestor (ok : approval
    (.array [raw,.array [.nat 1,.array [.array chain,rules]],sig]) = true)
    (atIndex : Data.array [.bytes bs,s] ∈ chain) :
    ∃ g, extract bs = some g :=
  single (List.all_eq_true.mp ok _ atIndex)

theorem required (bound : Bound hash c a n es xs)
    (ok : cells hash c a (some r) n xs = some ns)
    (mem : e ∈ es) (scope : e.scope = some r)
    (slot : e.body = .array [.text r,.nat 12,
      .array [.array [raw,.array [.nat 1,.array [.array chain,rules]],sig],idem,req]])
    (row : Data.array [.bytes bs,s] ∈ chain) (token : extract bs = none) :
    names r xs = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  have admissible := (projected bound ok).mp allowed e mem (by simp [visible,scope])
  rw [slot] at admissible
  obtain ⟨_,read⟩ := everyAncestor (raw := raw) (sig := sig) (rules := rules)
    (Bool.and_eq_true_iff.mp admissible).2 row
  rw [token] at read
  contradiction

theorem consumer (ok : declared b c (.array [.text r,.text br,receipt,nonce]) = true) :
    ∃ xs mode, Data.array [.text r,.text br,xs,mode] ∈ b ∨
      Data.array [.text r,.text br,xs,mode] ∈ c := by
  simp only [declared,List.any_eq_true] at ok
  obtain ⟨x,mem,hit⟩ := ok
  split at hit
  · obtain ⟨rfl,rfl⟩ := of_decide_eq_true hit
    exact ⟨_,_,List.mem_append.mp mem⟩
  · contradiction

theorem noRepoField (ok : member repo 7 bs = true)
    (read : RecordCbor.decode bs = some (.array [v,a,.array xs,b]))
    (ref : Data.array [system,r,name] ∈ xs) : False := by
  simp only [member,read,Option.any_some,Bool.and_eq_true] at ok
  have h := List.all_eq_true.mp ok.2.2 _ ref
  cases system <;> cases r <;> simp [task] at h

def downstream : Data → Option (List Data)
  | .array [_,_,_,_,_,_,_,_,_,.array xs,_] => some xs
  | _ => none

def receipts : Data → Option (List Data)
  | .array [_,.nat 17,.array (_::.array [_,_,_,_,_,_,_,.array xs,_,_,_,_]::_)] => some xs
  | _ => none

def coTargets : Data → Option (List Data)
  | .array [_,.nat 17,.array (_::.array [_,_,_,_,_,_,_,_,.array xs,_,_,_]::_)] => some xs
  | _ => none

def label : Data → Data
  | .array [r,b] => .array [r,b,.null,.null]
  | _ => .null

def targets (entry : Data) : Option (List Data) := do
  return (← receipts entry) ++ (← coTargets entry).map label

theorem targetNames (rows : receipts entry = some xs) (co : coTargets entry = some ys) :
    targets entry = some (xs ++ ys.map label) := by
  simp [targets,rows,co]

theorem sameGroup (rows : receipts entry = some xs) (co : coTargets entry = some ys)
    (visible : Data.array [.text r,.text b] ∈ ys) :
    ∃ zs, targets entry = some zs ∧ Data.array [.text r,.text b,.null,.null] ∈ zs := by
  exact ⟨_,targetNames rows co,List.mem_append_right _ (List.mem_map_of_mem (f:=label) visible)⟩

def consent (before : Option Data) (after entry : Data) : Bool :=
  let base := match before with
    | none => some []
    | some b => if CompanionRecords.policy b then downstream b else none
  base.any fun b => CompanionRecords.policy after &&
    (downstream after).any fun c => decide (LogSchemas.inspect entry = some 17) &&
      (targets entry).any fun xs => xs.all (declared b c)

theorem optIn (ok : consent before after entry = true)
    (rs : targets entry = some xs) (hit : Data.array [.text r,.text br,d,nonce] ∈ xs) :
    ∃ rules mode policy, (before = some policy ∨ after = policy) ∧
      ∃ cs, downstream policy = some cs ∧ Data.array [.text r,.text br,rules,mode] ∈ cs := by
  simp only [consent,Option.any_eq_true,Bool.and_eq_true,List.all_eq_true,rs,Option.some.injEq] at ok
  obtain ⟨b,base,_,c,read,_,_,rfl,allowed⟩ := ok
  obtain ⟨rules,mode,inB|inC⟩ := consumer (allowed _ hit)
  · cases before with
    | none => simp at base; simp [base] at inB
    | some p =>
      simp only at base
      split at base
      · exact ⟨_,_,p,.inl rfl,b,base,inB⟩
      · contradiction
  · exact ⟨_,_,after,.inr rfl,c,read,inC⟩

#print axioms projected
#print axioms single
#print axioms everyAncestor
#print axioms required
#print axioms consumer
#print axioms noRepoField
#print axioms targetNames
#print axioms sameGroup
#print axioms optIn

end Wvn.NestedNames
