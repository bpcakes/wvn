import AuthorityPrefix

/- PS-MUT-LOG-02. Open each command under the same pre-frame
   authority. No newly issued key or grant can sign a sibling entry.
   Apply the resulting facts together. Check the post-frame signer set
   and allocation history before returning the new Book. -/
namespace Wvn.ControlPrefix
open SequenceWire (Digest)
open WireCbor (Data)
open EntityRing (Owner)
open AuthorityPrefix (Book Credential join authorize)
open EntryMerkle (Hash)
open SignatureBinding (Verify)
open RootAction (Command)

def credential (h : Hash) (who : Owner) (d vk : Data) : Option Credential := do
  let k ← Digest.read d
  guard (SignatureBinding.key h k vk)
  return ⟨who,k,vk⟩

def optionalKey (h : Hash) (o : Owner) : Data → Option (List Credential)
  | .null => some []
  | .array [d,vk] => return [← credential h o d vk]
  | _ => none

def genesis (h : Hash) : Data → Option Book
  | .array [.text root,.nat k,a,va,.text issuer,b,vb,.text writer,c,vc] => do
    let a ← credential h ⟨0,root⟩ a va
    let b ← credential h ⟨1,issuer⟩ b vb
    let c ← credential h ⟨3,writer⟩ c vc
    return {people := [⟨root,k,root⟩], owners := [a.who,b.who,c.who], keys := [a,b,c], grants := [((none,root,0),true)]}
  | _ => none

def revoke : Data → Option Book
  | .array [.nat 0,d] => return {retired := [← Digest.read d]}
  | .array [.nat 1,.text name] => some {denied := [⟨0,name⟩]}
  | .array [.nat 2,.array [.text name,_]] => some {denied := [⟨2,name⟩]}
  | .array [.nat 3,.bytes id] => some {tokens := [id]}
  | .array [.nat 4,.text name] => some {denied := [⟨1,name⟩]}
  | .array [.nat 5,.text name] => some {denied := [⟨3,name⟩]}
  | _ => none

def enroll (h : Hash) (k : Nat) (name : String) (d vk : Data) : Option Book := do
  let o : Owner := ⟨k,name⟩
  return {owners := [o], keys := [← credential h o d vk]}

def roots (s : Book) :=
  (s.people.filter (fun a => decide (EntityRing.Owner.mk 0 a.name ∉ s.denied))).map
    (fun a => (a.name,a.kind))

def rotate (h : Hash) (s : Book) (o : Owner) (add old : Data) : Option Book := do
  guard (o ∈ s.owners ∧ o ∉ s.denied)
  let fresh ← optionalKey h o add
  let retired := (← SequenceWire.readDigest old).toList
  guard (retired.all (fun d => decide (d ∈ (s.owned o).map Credential.kid)))
  let change : Book := {keys := fresh, retired := retired}
  let count := ((join change s).owned o).length
  guard (1 ≤ count ∧ count ≤ 8)
  return change

def mutate (h : Hash) (s : Book) : Nat → Data → Option Book
  | 2,.array [.text r,.nat alg,.bytes seed] => some {repos := [(r,alg,seed)]}
  | 3,.array [.text p,.nat k,.text sp,x] => do
    let o : Owner := ⟨0,p⟩
    let keys ← optionalKey h o x
    let a : AuthorityRoster.Actor := ⟨p,k,sp⟩
    guard (AuthorityRoster.legalEnrollment (roots s) a (keys.head?.map Credential.kid))
    return {owners := [o], people := [a], keys := keys}
  | 4,.array [.array [.nat k,.text p],fresh,old] => rotate h s ⟨k,p⟩ fresh old
  | 5,.array [.nat k,.array [.text p,d,vk]] => enroll h (if k = 0 then 1 else 3) p d vk
  | 6,.array [.text p,d,vk,_,_] => enroll h 2 p d vk
  | 7,.array [.nat 0,.array [.flag flag,r,.text p,.nat k]] => do
    let scope ← SequenceWire.readString r
    guard (EntityRing.Owner.mk 0 p ∈ s.owners)
    return {grants := [((scope,p,k),flag)]}
  | 7,.array [.nat 1,.array [.flag flag,.text r,.text p]] => do
    guard (EntityRing.Owner.mk 2 p ∈ s.owners ∧ r ∈ s.repos.map Prod.fst)
    return {runners := [((r,p),flag)]}
  | 7,.array [.nat 2,.array [.text r,.text _]] => do
    guard (r ∈ s.repos.map Prod.fst)
    -- Branch existence is checked by the primary-branch fold at this cut.
    return {}
  | 8,.array [sub,_] => revoke sub
  | _,_ => none

def vote (h : Hash) (v : Verify) (s : Book) (ep now k : Nat) (r : Option String)
    (xs : List Data) : Option Book := do
  let cs ← xs.mapM (authorize h v s ep now k)
  guard (ClockAuthority.enough (s.clock []) (cs.map Command.sponsor))
  return {controlIdem := cs.map (fun c => (r,c.sponsor,c.idem))}

def signed (h : Hash) (v : Verify) (s : Book) (ep now k : Nat) (r : Option String)
    (op : Data) : Option Book := do
  let c ← authorize h v s ep now k op
  let delta ← mutate h s k c.fields
  return {delta with controlIdem := [(r,c.sponsor,c.idem)]}

def patch (h : Hash) (v : Verify) (s : Book) (ep now : Nat) : Data → Option Book
  | .array [scope,.nat k,body] => do
    let repo ← SequenceWire.readString scope
    if k = 0 then genesis h body
    else if 2 ≤ k ∧ k ≤ 8 then
      let .array [op] := body | none
      signed h v s ep now k repo op
    else match k,body with
      | 9,.array [_,_,_,_,.nat made,.array votes] => do
        guard (made ≤ now)
        if votes.isEmpty then some {} else vote h v s ep now 9 none votes
      | 20,.array [_,_,_,_,.array votes] => vote h v s ep now 20 repo votes
      | _,_ => some {}
  | _ => none

def run (h : Hash) (v : Verify) (s : Book) (ep now : Nat) (entries : List Data) :
    Option Book := do
  let changes ← entries.mapM (patch h v s ep now)
  let post := join (changes.foldr join {}) s
  guard (post.good)
  return post

theorem computed (ok : run h v s ep now es = some t) :
    ∃ changes, es.mapM (patch h v s ep now) = some changes ∧
      t = join (changes.foldr join {}) s ∧ t.good = true := by
  simp [run,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,parsed,valid,rfl⟩ := ok
  exact ⟨_,parsed,rfl,valid⟩

theorem pre (ok : run h v s ep now es = some t) (m : slot ∈ es) :
    ∃ delta, patch h v s ep now slot = some delta := by
  have hit := (computed ok).choose_spec.1
  generalize (computed ok).choose = changes at hit
  clear ok
  induction es generalizing changes with
  | nil => contradiction
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at hit
    rcases List.mem_cons.mp m with rfl | inTail
    · exact ⟨_,hit.choose_spec.1⟩
    · obtain ⟨_,_,_,tl,_⟩ := hit
      exact ih inTail _ tl

theorem rotation (ok : rotate h s o a b = some d) :
    o ∈ s.owners ∧ o ∉ s.denied ∧ 1 ≤ ((join d s).owned o).length ∧
    ((join d s).owned o).length ≤ 8 := by
  simp [rotate,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨yes,no⟩,_,_,_,_,_,⟨lo,hi⟩,rfl⟩ := ok
  exact ⟨yes,no,lo,hi⟩

theorem authenticated (ok : run h v s ep now es = some t)
    (member : Data.array [r,.nat k,.array [op]] ∈ es) (range : 2 ≤ k ∧ k ≤ 8) :
    ∃ key ∈ s.keys, key.who ∉ s.denied ∧ key.kid ∉ s.retired ∧
      ∃ raw dig sig c, op = .array [.bytes raw,dig,sig] ∧ Digest.read dig = some key.kid ∧
        RootAction.inspect h v (s.signer key) ep now k raw key.kid sig = some c ∧
        c.sponsor = key.who.name ∧ c.epoch = ep ∧ c.start ≤ now ∧ now < c.expiry := by
  obtain ⟨delta,hit⟩ := pre ok member
  have pos : k ≠ 0 := by omega
  simp [patch,pos,range.1,range.2,signed,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,c,accepted,_⟩ := hit
  obtain ⟨key,m,a,b,raw,d,sig,p⟩ := AuthorityPrefix.authorized accepted
  exact ⟨key,m,a,b,raw,d,sig,c,p⟩

theorem oldKey (ok : run h v s ep now es = some t) (retired : k ∈ s.retired) :
    t.key o k = none := by
  obtain ⟨_,_,rfl,_⟩ := computed ok
  exact AuthorityPrefix.notRetired retired

theorem newAdmin (ok : run h v s ep now es = some t) :
    ∃ p k, k ∈ t.keys ∧ k.who = ⟨0,p⟩ ∧ k.who ∉ t.denied ∧ k.kid ∉ t.retired ∧
      t.grants.lookup (none,p,0) = some true :=
  AuthorityPrefix.activeAdmin (computed ok).choose_spec.2.2

#print axioms computed
#print axioms pre
#print axioms rotation
#print axioms authenticated
#print axioms oldKey
#print axioms newAdmin

end Wvn.ControlPrefix
