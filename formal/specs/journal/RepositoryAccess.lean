import GrantAncestry
import RepoPath

/- PS-WIRE-TOK-01 and PS-MUT-PUB-01. Read is a Repository capability.
   Writes operate on normalized path segments. A destructive operation on
   a parent must also authorize the affected descendants. -/
namespace Wvn.RepositoryAccess
open GrantAncestry

abbrev Path := List String
structure Lanes where
  allow : List Path
  deny : List Path
  deriving DecidableEq

def read (r : String) (verified : Bool) (t : Token) :=
  verified && t.read && t.repos.contains r

def write (p : Path) (l : Lanes) :=
  l.allow.any (fun a => a.isPrefixOf p) && !l.deny.any (fun d => d.isPrefixOf p)

def mutates (names : List Path) (l : Lanes) :=
  names.all fun p => write p l

theorem readAtEveryPath (h : permit f denials now r t = true) :
    read r (permit f denials now r t) t = true := by
  obtain ⟨mem,bit,_⟩ := repoBound h
  simp [read,h,bit,mem]

theorem outside {t : Token} (miss : r ∉ t.repos) : read r v t = false := by
  simp [read,miss]

theorem writeIff : write p l = true ↔
    (∃ pre ∈ l.allow, pre <+: p) ∧ (∀ d ∈ l.deny, ¬ d <+: p) := by
  simp [write]

theorem deniedBelow {lanes : Lanes} (h : denied ∈ lanes.deny) (tail : Path) :
    write (denied ++ tail) lanes = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact (writeIff.mp ok).2 denied h ⟨tail,rfl⟩

theorem rootGrantsAll (p : Path) : write p ⟨[[]],[]⟩ = true := by simp [write]
theorem rootDeniesAll (p : Path) (allow : List Path) : write p ⟨allow,[[]]⟩ = false := by simp [write]

theorem parentTouch :
    let lane := Lanes.mk [["src"]] [["src","owned"]]
    write ["src"] lane = true ∧
    mutates [["src"],["src","owned","lib"]] lane = false ∧
    write ["src2"] lane = false := by decide

abbrev Snapshot (α : Type) := Path → Option α

def splice (s : Snapshot α) (delta : List Path) (s' : Snapshot α) : Snapshot α :=
  fun p => if p ∈ delta then s' p else s p

theorem changedOnly (ok : mutates changes lanes = true)
    (diff : splice s changes post path ≠ s path) : write path lanes = true := by
  have incl : path ∈ changes := by
    by_cases h : path ∈ changes
    · exact h
    · exact False.elim (diff (if_neg h))
  exact List.all_eq_true.mp ok path incl

theorem preserve (ok : mutates changes lanes = true) (deny : write path lanes = false) :
    splice s changes post path = s path := by
  by_cases eq : splice s changes post path = s path
  · exact eq
  · exact False.elim (Bool.noConfusion (deny.symm.trans (changedOnly ok eq)))

theorem disjoint {left right : List Path} (s a b : Snapshot α) (apart : ∀ p ∈ left, p ∉ right) :
    splice (splice s left a) right b = splice (splice s right b) left a := by
  funext p
  by_cases l : p ∈ left
  · simp [splice,l,apart p l]
  · simp [splice,l]

structure Pack where
  repo : String
  owners : List String
  deriving DecidableEq

def canSend (requested : String) (t : Token) (live : Bool) (pack : Pack) :=
  read requested live t && requested == pack.repo && pack.owners.all (· == requested)

theorem noForeignBytes (ok : canSend r t live pack = true) :
    r ∈ t.repos ∧ (∀ owner ∈ pack.owners, owner = r) := by
  simp only [canSend,read,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1.1.2,ok.2⟩

-- The two ordering rules must act on different representations. A
-- deterministic encoded map cannot also be ordered by raw path bytes.
theorem distinctOrders :
    (["aa","b"] : List String).Pairwise (· < ·) ∧
    ([0x61,0x62] : List Nat) < [0x62,0x61,0x61] := by decide

#print axioms readAtEveryPath
#print axioms outside
#print axioms writeIff
#print axioms deniedBelow
#print axioms rootGrantsAll
#print axioms rootDeniesAll
#print axioms parentTouch
#print axioms changedOnly
#print axioms preserve
#print axioms disjoint
#print axioms noForeignBytes
#print axioms distinctOrders

end Wvn.RepositoryAccess
