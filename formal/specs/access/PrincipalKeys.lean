import LogReplay

/- PS-MUT-LOG-02, PS-WIRE-TOK-02. Administrator seats are counted
   by the enrolled principal, not the number of signing keys it holds.
   Key identity is an abstract, validated KeyId. -/
namespace Wvn.PrincipalKeys

abbrev Key := Nat
abbrev Id := Nat

inductive Kind where | human | fleet
  deriving DecidableEq, Repr

structure Principal where
  id : Id
  kind : Kind
  active : List Key
  deriving DecidableEq, Repr

def good (p : Principal) :=
  decide (1 ≤ p.active.length ∧ p.active.length ≤ 8 ∧ p.active.Nodup)

def fresh (history : List Key) (add : Option Key) :=
  add.toList.all (fun k => !history.contains k)

structure Rotation where
  who : Id
  signer : Id
  add : Option Key
  retire : Option Key
  verified : Bool
  deriving DecidableEq

def candidate (p : Principal) (r : Rotation) :=
  {p with active := r.add.toList ++ p.active.filter (fun k => some k != r.retire)}

def enabled (p : Principal) (r : Rotation) (admins : List Id) (history : List Key) :=
  r.verified && decide (p.id = r.who ∧ (r.signer = p.id ∨ r.signer ∈ admins)) &&
  fresh history r.add && r.retire.toList.all p.active.contains && good (candidate p r)

def rotate (p : Principal) (r : Rotation) (admins : List Id) (history : List Key) :=
  if enabled p r admins history then some (candidate p r, r.add.toList ++ history) else none

theorem unpack (ok : rotate p r a h = some (q,h')) :
    enabled p r a h = true ∧ q = candidate p r ∧ h' = r.add.toList ++ h := by
  unfold rotate at ok
  split at ok
  · rename_i yes
    cases ok
    exact ⟨yes,rfl,rfl⟩
  · contradiction

theorem stableIdentity (ok : rotate p r a h = some (q,h')) :
    q.id = p.id ∧ q.kind = p.kind ∧ 1 ≤ q.active.length ∧ q.active.length ≤ 8 ∧ q.active.Nodup := by
  obtain ⟨yes,rfl,_⟩ := unpack ok
  exact ⟨rfl,rfl,of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2⟩

theorem authorized (ok : rotate p r a h = some (q,h')) :
    r.verified = true ∧ p.id = r.who ∧ (r.signer = p.id ∨ r.signer ∈ a) := by
  have yes := (unpack ok).1
  simp only [enabled,Bool.and_eq_true,decide_eq_true_eq] at yes
  exact yes.1.1.1

theorem keyNeverReissued (ok : rotate p r a h = some (q,h')) (mem : k ∈ h) :
    k ∈ h' ∧ r.add ≠ some k := by
  obtain ⟨yes,_,rfl⟩ := unpack ok
  refine ⟨List.mem_append_right _ mem,?_⟩
  intro eq
  have freshKey := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp yes).1).1).2
  simp [fresh,eq,mem] at freshKey

theorem revocation (ok : rotate p r a h = some (q,h')) (recorded : k ∈ h)
    (e : r.retire = some k) : k ∉ q.active := by
  have ne := (keyNeverReissued ok recorded).2
  rw [(unpack ok).2.1]
  simp [candidate,e,ne]

theorem historyPreserved (ok : rotate p r a h = some (q,h'))
    (consistent : ∀ k ∈ p.active, k ∈ h) : ∀ k ∈ q.active, k ∈ h' := by
  obtain ⟨_,rfl,rfl⟩ := unpack ok
  intro k mem
  rcases List.mem_append.mp mem with new | old
  · exact List.mem_append_left _ new
  · exact List.mem_append_right _ (consistent _ (List.mem_filter.mp old).1)

def amend (s : List Id) (deny : List Id) (grant : List Id) :=
  (grant ++ s).filter (fun k => !deny.contains k) |>.eraseDups

def post (s : List Id) (args : List Id × List Id) :=
  let t := amend s args.1 args.2
  if t.isEmpty then none else some t

theorem nonempty (ok : post s a = some t) : t ≠ [] := by
  simp only [post] at ok
  split at ok <;> simp_all

theorem lastAdmin (one : post s ops = some t) : 1 ≤ t.length :=
  List.length_pos_iff.mpr (nonempty one)

theorem everyPrefix (ok : LogReplay.replay post [root] (beforeLog ++ suffix) = some t) :
    ∃ m, LogReplay.replay post [root] beforeLog = some m ∧ m ≠ [] := by
  obtain ⟨m,pre,_⟩ := LogReplay.committedPrefixes post [root] t ok
  refine ⟨m,pre,?_⟩
  have keep (xs : List (List Id × List Id)) (a b : List Id) (ne : a ≠ [])
      (accepted : LogReplay.replay post a xs = some b) : b ≠ [] := by
    induction xs generalizing a with
    | nil => simp [LogReplay.replay] at accepted; exact accepted ▸ ne
    | cons hd tail ih =>
      obtain ⟨v,h,f⟩ := LogReplay.committedPrefixes post a b (before := [hd]) (after := tail) accepted
      exact ih v (nonempty (s := a) (a := hd) h) f
  exact keep _ [root] m (by simp) pre

theorem individuallyAuthorized :
    post [1,2] ([1],[]) = some [2] ∧ post [1,2] ([2],[]) = some [1] ∧
    post [1,2] ([1,2],[]) = none := by decide

def quorum (live : List Id) (votes : List Id) :=
  decide (live.Nodup ∧ live ≠ [] ∧ (∀ p ∈ votes, p ∈ live) ∧
    max 1 (min 2 live.length) ≤ votes.eraseDups.length)

theorem oneSignerTwoKeys (p q : Id) :
    quorum [p,q] [p,p] = false := by
  simp [quorum,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]

theorem threshold (ok : quorum live voters = true) (many : 2 ≤ live.length) :
    2 ≤ voters.eraseDups.length := by
  simp only [quorum,decide_eq_true_eq] at ok
  omega

theorem examples :
    rotate ⟨1,.human,[9]⟩ ⟨1,1,some 10,some 9,true⟩ [] [9] =
      some (⟨1,.human,[10]⟩,[10,9]) ∧
    rotate ⟨1,.human,[9]⟩ ⟨1,1,none,some 9,true⟩ [] [9] = none ∧
    rotate ⟨1,.fleet,[1,2,3,4,5,6,7,8]⟩ ⟨1,1,some 9,none,true⟩ [] [1,2,3,4,5,6,7,8] =
      none := by decide

#print axioms unpack
#print axioms stableIdentity
#print axioms authorized
#print axioms keyNeverReissued
#print axioms revocation
#print axioms historyPreserved
#print axioms nonempty
#print axioms lastAdmin
#print axioms everyPrefix
#print axioms individuallyAuthorized
#print axioms oneSignerTwoKeys
#print axioms threshold
#print axioms examples

end Wvn.PrincipalKeys
