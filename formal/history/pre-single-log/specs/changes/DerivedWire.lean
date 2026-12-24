import RevisionWire
/- sharded WIRE-DER-01. All five records include version 1. -/
namespace Wvn.DerivedWire
open WireCbor WireFields

def parent (low : Nat) : Data → Bool
  | .nat v => decide (v < low)
  | _ => false

def dag : Data → Bool
  | .array [.nat 1,level,.nat low,.nat high,parents,rev] =>
    num 0 255 level && decide (low ≤ high ∧ high < JournalFrame.maxSQL) &&
    many 0 16 (parent low) parents && octets 32 rev
  | _ => false

theorem precedes
    (ok : dag (.array [.nat 1,level,.nat lo,.nat hi,.array ps,rev]) = true) :
    lo ≤ hi ∧ hi < JournalFrame.maxSQL ∧ ps.length ≤ 16 ∧
    ∀ x ∈ ps, ∃ v, x = .nat v ∧ v < lo := by
  simp [dag,many] at ok
  obtain ⟨⟨⟨_,order,cap⟩,sz,each⟩,_⟩ := ok
  refine ⟨order,cap,sz,?_⟩
  intro x hit
  have yes := each x hit
  cases x <;> simp [parent] at yes ⊢
  exact yes

def fastlog : Data → Bool
  | .array [.nat 1,rev,p,src] => octets 32 rev && (RevisionWire.path p).isSome && opt RevisionWire.copy src
  | _ => false

def attribution (allowed : Bool) (task origin : Data) :=
  if allowed then opt segmentId task && opt RevisionWire.provenance origin
  else match task,origin with
    | .null,.null => true
    | _,_ => false

def blame : Data → Bool
  | .array [.nat 1,start,n,revision,change,task,.flag allowed,src] =>
    u32 start && u32 n && octets 32 revision && segmentId change && attribution allowed task src
  | _ => false

theorem hidden (ok : blame (.array [.nat 1,s,n,r,c,t,.flag false,src]) = true) :
    t = .null ∧ src = .null := by
  simp only [blame,Bool.and_eq_true] at ok
  have h := ok.2
  simp only [attribution,Bool.false_eq_true,if_false] at h
  split at h
  · exact ⟨rfl,rfl⟩
  · contradiction

def docIndex : Data → Nat
  | .nat n => n
  | _ => 0

def posting (count : Nat) : Data → Bool
  | .array [key,.array ids] =>
    octets 3 key && many 1 65536 (fun v => u32 v && decide (docIndex v < count)) (.array ids) &&
      adjacent (fun a b => decide (docIndex a < docIndex b)) ids
  | _ => false

def trigramKey : Data → ByteArray
  | .array [.bytes k,_] => k
  | _ => ByteArray.empty

def trigram : Data → Bool
  | .array [.nat 1,rev,paths,postings] => octets 32 rev && (strings paths).any fun ps =>
    decide (ps.length ≤ 65536) && RepoPath.check ps && many 0 65536 (posting ps.length) postings &&
      match postings with
      | .array rows => increasing trigramKey rows
      | _ => false
  | _ => false

def symbol : Data → Bool
  | .array [p,name,k,.nat a,.nat b] =>
    (RevisionWire.path p).isSome && text 1 1024 name && num 0 7 k && decide (a ≤ b ∧ b < 2^32)
  | _ => false

def symbols : Data → Bool
  | .array [.nat 1,rev,xs] => octets 32 rev && many 0 65536 symbol xs
  | _ => false

theorem postingOrder (ok : posting count (.array [key,.array ids]) = true) :
    octets 3 key = true ∧ 1 ≤ ids.length ∧ ids.length ≤ 65536 ∧
    (∀ x ∈ ids, u32 x = true ∧ docIndex x < count) ∧
    ids.Pairwise (fun a b => docIndex a < docIndex b) := by
  simp only [posting,many,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have trans : ∀ a b c, decide (docIndex a < docIndex b) = true →
      decide (docIndex b < docIndex c) = true → decide (docIndex a < docIndex c) = true := by
    simp only [decide_eq_true_eq]
    exact fun _ _ _ => Nat.lt_trans
  exact ⟨ok.1.1,ok.1.2.1.1,ok.1.2.1.2,ok.1.2.2,by simpa using (allPairs trans ids).mp ok.2⟩

theorem indexed (ok : trigram (.array [.nat 1,rev,paths,.array rows]) = true) :
    rows.Pairwise (fun a b => (trigramKey a).toList < (trigramKey b).toList) ∧
    ∃ ps, strings paths = some ps ∧ RepoPath.check ps = true ∧
      ∀ p ∈ rows, posting ps.length p = true := by
  cases h : strings paths with
  | none => simp [trigram,h] at ok
  | some ps =>
    simp [trigram,h,many] at ok
    exact ⟨(increasingExact _ _).mp ok.2.2,ps,rfl,ok.2.1.1.2,ok.2.1.2.2⟩

theorem symbolSpan (ok : symbol (.array [p,name,kind,.nat a,.nat b]) = true) :
    a ≤ b ∧ b < 2^32 := by
  simp only [symbol,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.2

def payload : Nat → Option (Data → Bool)
  | 0 => some dag
  | 1 => some fastlog
  | 2 => some blame
  | 3 => some trigram
  | 4 => some symbols
  | _ => none

theorem assigned : (payload n).isSome = true ↔ n < 5 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => decide
  | _+5 => simp [payload]

#print axioms precedes
#print axioms hidden
#print axioms postingOrder
#print axioms indexed
#print axioms symbolSpan
#print axioms assigned
end Wvn.DerivedWire
