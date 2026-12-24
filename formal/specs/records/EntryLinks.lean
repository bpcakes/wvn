import SignedRecords
import SequenceWire

/- PS-WIRE-LOG-02..06. Bind the outer disclosure label to fields inside
   the actual payload. Checking nested command bytes is essential since
   the signature covers those bytes, while filtering uses the outer label.
   Scope-bearing queue targets must match even when a dispatch is
   still pending. Policy-authorized consumer names are checked apart. -/
namespace Wvn.EntryLinks
open WireCbor (Data)
open RecordCbor

def agree : Data → Data → Bool
  | .text a,.text b => decide (a = b)
  | .null,.null => true
  | _,_ => false

def eqBytes (x y : Data) :=
  match JournalCbor.encodeAt 32 x, JournalCbor.encodeAt 32 y with
  | some a,some b => decide (a = b)
  | _,_ => false

def signedFields : Data → Option (List Data)
  | .array (.bytes bs :: _) => do
    let .array xs ← decode bs | none
    return xs
  | _ => none

def payload : Data → Option (List Data) := fun sig => do
  let [_,_,_,_,_,_,.array [_,.array fields]] ← signedFields sig | none
  return fields

def inside (scope : Data) (i : Nat) (fields : Option (List Data)) :=
  (fields.bind (·[i]?)).any (agree scope)

def grantScope (scope : Data) (cmd : Data) : Bool :=
  match payload cmd with
  | some [.nat 0,.array [_,r,_,.nat role]] =>
      agree scope r && (agree scope .null == decide (role = 0))
  | some [.nat 1,.array [_,r,_]] => agree scope r
  | some [.nat 2,.array [r,_]] => agree scope r
  | _ => false

def terminal (kind receipt : Data) : Bool :=
  match kind,receipt with
  | .nat 0,.null => false
  | .nat 0,_ => true
  | _,.null => true
  | _,_ => false

def covers (fields : List Data) (signature : Data) : Bool :=
  (payload signature).any (fun xs => eqBytes (.array xs) (.array fields))

def sameRepo (repo : Data) : Data → Bool
  | .array (_ :: r :: _) => agree repo r
  | _ => false

def localPacks (repo : Data) : Data → Bool
  | .array metas => metas.all (sameRepo repo)
  | _ => false

def lands (repo branch : Data) : Data → Bool
  | .array (change :: approval :: _) =>
      let fields := signedFields approval
      inside repo 1 fields && inside change 2 fields && inside branch 3 fields
  | _ => false

def overrideFor (repo branch tip bp cp : Data) : Data → Bool
  | .null => true
  | .array [waived,consumers,.array votes,reason] =>
    votes.all fun vote =>
      (payload vote).any fun fields =>
        match fields with
        | [r,b,t,base,cand,_,w,qualified,msg] =>
          agree repo r && agree branch b && eqBytes tip t && eqBytes bp base && eqBytes cp cand && eqBytes waived w &&
            eqBytes consumers qualified && agree reason msg
        | _ => false
  | _ => false

def rootBase : List Data → Bool
  | .array (_ :: _ :: _ :: .null :: _) :: _ => true
  | _ => false

def insideWindow : Data → Bool
  | .array [repo,branch,tip,bp,cp,.array items,_,_,_,pins,override,_] =>
    -- A new branch with a landed basis may spell the bootstrap
    -- digest as null. LandingGroup checks the resolved historical tip.
    (if agree tip .null then !rootBase items || agree bp .null else !agree bp .null) &&
    items.all (lands repo branch) && localPacks repo pins && overrideFor repo branch tip bp cp override
  | _ => false

def repository : Data → Data → Bool
  | repo,.array (inner :: _) => agree repo inner
  | _,_ => false

def localRefs (repo : Data) : Data → Bool
  | .array rows => rows.all (repository repo)
  | _ => false

def localTarget (scope : Data) : Data → Bool
  | .null => true
  | .array (repo :: _) => agree scope repo
  | _ => false

def effect (origin : List Data) (k : Data) :=
  match origin with
  | .nat 3 :: _ => digest k
  | _ => true

def linked (scope : Data) (tag : Nat) (body : Data) : Bool :=
  match tag,body with
  | 2,.array [cmd] => inside scope 0 (payload cmd)
  | 7,.array [cmd] => grantScope scope cmd
  | 10,.array (_ :: _ :: _ :: _ :: _ :: _ :: _ :: packs :: _) => localPacks scope packs
  | 12,.array (approval :: _) => inside scope 1 (signedFields approval)
  | 13,.array [.array (repo :: origin),.array [_,_,_,_,_,_,_,q,k,_]] =>
    agree scope repo && localTarget scope q && effect origin k
  | 13,_ => false
  | 14,.array [_,.array (repo :: _),kind,receipt,target,packs] =>
    agree scope repo && terminal kind receipt && localPacks scope packs &&
    localTarget scope target
  | 15,.array (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: packs :: _) => localPacks scope packs
  | 17,.array (_ :: .array (r :: rest) :: _) => agree scope r && insideWindow (.array (r :: rest))
  | 18,.array [.nat 1,.array [_,.nat 2,.array ids]] => !ids.isEmpty
  | 21,.array [_,_,_,_,.array added,.array retired,_,_] =>
    localPacks scope (.array added) && localRefs scope (.array retired) && (!agree scope .null || (added.isEmpty && retired.isEmpty))
  | 18,.array [.nat 0,.array (.array (_ :: repo :: _) :: pins :: _)] =>
    agree scope repo && localPacks scope pins
  | 20,.array [members,added,retired,reason,.array votes] =>
    localPacks scope added && localRefs scope retired && votes.all (covers [scope,members,added,retired,reason])
  | _,_ => true

theorem sameLabel (h : agree x y = true) : x = y := by
  cases x <;> cases y <;> simp_all [agree]

theorem dispatchScope (ok : linked scope 13
    (.array [.array (r :: o),.array [a,b,c,d,e,f,g,.array (q :: p),i,j]]) = true) :
    scope = r ∧ scope = q := by
  simp only [linked,localTarget,Bool.and_eq_true] at ok
  exact ⟨sameLabel ok.1.1,sameLabel ok.1.2⟩

theorem externalRequired (ok : linked scope 13
    (.array [.array (r :: .nat 3 :: o),.array [a,b,c,d,e,f,g,q,k,j]]) = true) :
    digest k = true := (Bool.and_eq_true_iff.mp ok).2

theorem pendingNotForeign (ne : scope ≠ q) :
    linked scope 13 (.array [.array (r :: o),.array [a,b,c,d,e,f,g,.array (q :: p),i,j]]) =
      false := by
  exact Bool.eq_false_iff.mpr fun ok => ne (dispatchScope ok).2

theorem everyRef (ok : localRefs scope (.array rows) = true)
    (member : Data.array (r :: rest) ∈ rows) : scope = r :=
  sameLabel (List.all_eq_true.mp ok _ member)

theorem signedLabel (h : inside scope i fs = true) :
    ∃ fields, fs = some fields ∧ fields[i]? = some scope := by
  simp only [inside,Option.any_eq_true,Option.bind_eq_some_iff] at h
  obtain ⟨entry,⟨xs,he,hi⟩,ok⟩ := h
  exact ⟨xs,he,(sameLabel ok).symm ▸ hi⟩

theorem runnerGrant (args : payload cmd = some [.nat 1,.array [g,r,runner]])
    (ok : linked scope 7 (.array [cmd]) = true) : scope = r := by
  simp only [linked,grantScope,args] at ok
  exact sameLabel ok

theorem globalAdminOnly (args : payload cmd = some [.nat 0,.array [g,r,user,.nat role]])
    (ok : linked .null 7 (.array [cmd]) = true) : r = .null ∧ role = 0 := by
  simp only [linked,grantScope,args,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨(sameLabel ok.1).symm,of_decide_eq_true ok.2.symm⟩

theorem globalEmpty (ok : linked .null 21 (.array [m,v,k,b,.array xs,.array ys,idem,auth]) = true) :
    xs = [] ∧ ys = [] := by
  simpa [linked,agree,localPacks] using (Bool.and_eq_true_iff.mp ok).2

theorem onlyPassed (k : Nat) : terminal (.nat k) .null = true ↔ k ≠ 0 := by
  cases k <;> simp [terminal]

theorem canonicalVote (h : covers expected vote = true) :
    ∃ xs raw, payload vote = some xs ∧ JournalCbor.encodeAt 32 (.array xs) = some raw ∧
      JournalCbor.encodeAt 32 (.array expected) = some raw := by
  simp only [covers,Option.any_eq_true] at h
  obtain ⟨xs,p,h⟩ := h
  unfold eqBytes at h
  split at h
  · rename_i a b ha hb
    exact ⟨xs,a,p,ha,(of_decide_eq_true h).symm ▸ hb⟩
  · contradiction

theorem everyVote (h : linked s 20 (.array [ids,add,ret,why,.array votes]) = true)
    (member : v ∈ votes) : covers [s,ids,add,ret,why] v = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 v member

theorem approvalBinding (h : lands r branch (.array (c :: a :: rest)) = true) :
    ∃ fields, signedFields a = some fields ∧ fields[1]? = some r ∧ fields[2]? = some c ∧
      fields[3]? = some branch := by
  obtain ⟨both,z⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨xs,read,repo⟩ := signedLabel x
  obtain ⟨ys,same,change⟩ := signedLabel y
  have eq := Option.some.inj (read.symm.trans same)
  subst ys
  obtain ⟨zs,parsed,br⟩ := signedLabel z
  have idem := Option.some.inj (read.symm.trans parsed)
  subst zs
  exact ⟨xs,read,repo,change,br⟩

theorem packBinding (h : localPacks r (.array pins) = true) (mem : Data.array (k :: s :: rest) ∈ pins) :
    r = s :=
  sameLabel (List.all_eq_true.mp h _ mem)

theorem eachWindow (ok : linked s 17 (.array (uid :: .array (r :: ws) :: rest)) = true) :
    s = r ∧ insideWindow (.array (r :: ws)) = true :=
  ⟨sameLabel (Bool.and_eq_true_iff.mp ok).1,(Bool.and_eq_true_iff.mp ok).2⟩

#print axioms sameLabel
#print axioms dispatchScope
#print axioms externalRequired
#print axioms pendingNotForeign
#print axioms everyRef
#print axioms signedLabel
#print axioms runnerGrant
#print axioms globalAdminOnly
#print axioms globalEmpty
#print axioms onlyPassed
#print axioms canonicalVote
#print axioms everyVote
#print axioms approvalBinding
#print axioms packBinding
#print axioms eachWindow

end Wvn.EntryLinks
