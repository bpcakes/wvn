import FrameSelectors

/- PS-MUT-00, PS-PROJ-06/08. A bundle observer needs only the public
   pre-frame issuer registry and the entries visible at its Repository
   to reconstruct the admission credentials. No foreign queue or Pack
   opening is an input to this projection. -/
namespace Wvn.QueueDisclosure
open SlotAuthority (Admission Index Step)
open EntryMerkle (Item disclose)
open BundleScope (visible)
open WireCbor (Data)
open SequenceWire (Digest)
open QueueKeys (atSite transition Mutation)

abbrev Keys := List Admission
abbrev Registry := List (Digest × String)

def own (r : String) (q : Keys) := q.filter (fun x => x.repo == r)
def once (m : Registry) (q : Keys) (e : Item) : Option Keys :=
  return (← transition { issuers := m } e.body) q

def disclosed (r : String) (m : Registry) (q : Keys) (es : List Item) :=
  (es.filter (visible (some r))).foldlM (once m) q

def Restricted (k : String) (f : Keys → Keys) :=
  ∀ r q, own r (f q) = if k = r then f (own r q) else own r q

theorem remove (rule : Admission → Bool) (atRepo : ∀ a, rule a = true → a.repo = k) :
    Restricted k (fun xs => xs.filter (fun x => !rule x)) := by
  intro r q
  by_cases eq : k = r
  · simp [eq,own,List.filter_filter,Bool.and_comm]
  · simp only [eq,if_false,own]
    induction q with
    | nil => rfl
    | cons x q ih =>
      by_cases marked : rule x = true
      · simp [marked,ih,atRepo x marked,eq]
      · simp [marked,List.filter_cons,ih]

theorem single (k b c : String) :
    Restricted k (fun q => q.filter (fun a => !atSite k b c a)) :=
  remove _ (by simp [atSite]; intros; assumption)

theorem insert (a : Admission) :
    Restricted a.repo (fun q => a :: q.filter (fun x => !atSite a.repo a.branch a.change x)) := by
  intro r q
  have law := single a.repo a.branch a.change r q
  dsimp only at law
  by_cases eq : a.repo = r <;>
    simp [own,eq] at law ⊢ <;> exact law


theorem confined (k : String) (m : Mutation) :
    Restricted k (Mutation.run k m) := by
  cases m with
  | keep => intro r q; simp [Mutation.run]
  | enqueue b c g p ks => exact insert ⟨k,b,c,g,p,ks⟩
  | erase p => exact remove (fun x => x.repo == k && p x) (by simp; intros; assumption)

theorem projected (encoded : disclose d = some e)
    (act : transition s d = some f) (r : String) (q : Keys) :
    own r (f q) = if visible (some r) e then f (own r q) else own r q := by
  unfold transition at act
  split at act
  · rename_i k t args
    simp [Option.bind_eq_some_iff] at act
    obtain ⟨m,_,rfl⟩ := act
    simp [disclose,SequenceWire.readString] at encoded
    subst e
    simpa [visible] using (confined k m r q)
  · cases act; simp

theorem contribution (sel : FrameSelectors.select s d = some a)
    (enc : disclose d = some e) (j : Index) (r : String) :
    (if visible (some r) e then once s.issuers (own r j.admissions) e
      else some (own r j.admissions)) = some (own r (a.effect j).admissions) := by
  simp only [FrameSelectors.select,QueueKeys.project,bind,pure,Option.bind_eq_some_iff] at sel
  obtain ⟨_,_,f,act,out⟩ := sel
  cases out
  have law := projected enc act r j.admissions
  have same : e.body = d := by
    unfold disclose at enc
    split at enc
    · simp [Option.bind_eq_some_iff] at enc
      obtain ⟨_,_,rfl⟩ := enc
      rfl
    · contradiction
  change _ = some (own r (f j.admissions))
  rw [law]
  split <;> simp [once,same,act]

theorem slots {ds : List Data} {s : Index} (sel : ds.mapM (FrameSelectors.select s) = some steps)
    (enc : ds.mapM disclose = some es) (j : Index) (r : String) :
    disclosed r s.issuers (own r j.admissions) es =
      some (own r (steps.foldl (fun t entry => entry.effect t) j).admissions) := by
  induction ds generalizing es steps j with
  | nil =>
    simp at sel enc
    subst es steps
    rfl
  | cons d ds ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at sel enc
    obtain ⟨step,yes,rest,next,rfl⟩ := sel
    obtain ⟨e,good,tail,seen,rfl⟩ := enc
    specialize ih next seen (step.effect j)
    have one := contribution yes good j r
    simp only [disclosed,List.filter_cons,List.foldl_cons] at ih ⊢
    split
    · rename_i h
      rw [if_pos h] at one
      rw [List.foldlM_cons,one]
      exact ih
    · rename_i h
      rw [if_neg h] at one
      rw [Option.some.inj one]
      exact ih

theorem batch (sel : FrameSelectors.batch s ds = some steps)
    (enc : ds.mapM disclose = some es) (r : String) :
    disclosed r s.issuers (own r s.admissions) es =
      some (own r (steps.foldl (fun t entry => entry.effect t) s).admissions) :=
  slots (FrameSelectors.independentAtCut sel).1 enc s r

theorem sameSite (q : Keys) :
    (own r q).find? (atSite r b c) = q.find? (atSite r b c) := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    by_cases h : a.repo = r
    · simp [own,h,List.find?_cons] at ih ⊢
      rw [ih]
    · simp [own,h,atSite] at ih ⊢
      exact ih

#print axioms remove
#print axioms single
#print axioms insert
#print axioms confined
#print axioms projected
#print axioms contribution
#print axioms slots
#print axioms batch
#print axioms sameSite

end Wvn.QueueDisclosure
