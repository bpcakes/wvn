import ArchiveLedger

/- PS-CORE-05. Cut-by-cut directory transition for signed tags 20
   and 21. Pack bytes and quorum signatures are authenticated by
   CatalogAudit, RetiredIndex and the authority rules at their own
   cuts. Frame-local visibility is checked by ArchiveLedger.restore. -/
namespace Wvn.ArchiveReplay
open WireCbor (Data)
open SequenceWire (Digest)
open ArchiveLedger
open ArchiveDirectory (Listing)

def names (repo : String) (s : Listing) : Data → Bool
  | .array [.text r,.text address,.nat typ,.nat alg,wid] =>
    decide (s.repo = repo ∧ r = repo ∧ address = s.address ∧
      Digest.read wid = some s.wid ∧ s.wid.alg = alg) &&
      s.entries.all (fun a => CorePack.member typ a.2 && decide (a.1.alg = alg))
  | _ => false

def described (repo : String) (s : Listing) : Data → Bool
  | .array [address,r,_,wid,typ,alg,_,.nat count,_,_] =>
    decide (s.entries.length = count) && names repo s (.array [r,address,typ,alg,wid])
  | _ => false

def lookup (repo : String) (known : List Listing) (ref : Data) :=
  known.find? (fun s => names repo s ref)

theorem bound (ok : lookup repo known (.array [.text r,.text name,.nat typ,.nat alg,wid]) = some s) :
    s ∈ known ∧ s.repo = repo ∧ r = repo ∧ name = s.address ∧ Digest.read wid = some s.wid ∧
      s.wid.alg = alg ∧ ∀ e ∈ s.entries, CorePack.member typ e.2 = true ∧ e.1.alg = alg := by
  have found := List.find?_some ok
  simp only [names,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at found
  exact ⟨List.mem_of_find?_eq_some ok,found.1.1,found.1.2.1,found.1.2.2.1,found.1.2.2.2.1,
    found.1.2.2.2.2,found.2⟩

abbrev Command := ByteArray × List Listing
def issued (start : HistoricalLookup.Image) (xs : List Command) :=
  start.live ++ xs.flatMap Prod.snd

def decode (repo : String) (known : List Listing) (raw : ByteArray) (added : List Listing) : Option Delta := do
  let value ← RecordCbor.decode raw
  let tag ← LogSchemas.inspect value
  let .array [.text r,_,.array fs] := value | none
  guard (r = repo)
  let (new,old,ids) ← match tag,fs with
    | 20,[.array targets,.array fresh,.array retired,_,_] => some (fresh,retired,targets)
    | 21,[_,_,_,_,.array fresh,.array retired,_,_] => some (fresh,retired,[])
    | _,_ => none
  guard (added.length = new.length ∧ (added.zip new).all (fun t => described repo t.1 t.2))
  return ⟨added,← old.mapM (lookup repo known),← ids.mapM Digest.read⟩

def sequence (repo : String) (start : HistoricalLookup.Image)
    (commands : List Command) : Option State := do
  let s : State := ⟨start,[]⟩
  guard (unique s ∧ HistoricalLookup.clean start)
  let deltas ← commands.mapM (fun x => decode repo (issued start commands) x.1 x.2)
  LogReplay.replay step s deltas

theorem output (ok : sequence r i xs = some t) :
    ∃ changes, xs.mapM (fun x => decode r (issued i xs) x.1 x.2) = some changes ∧
      sound ⟨i,[]⟩ ∧ LogReplay.replay step ⟨i,[]⟩ changes = some t ∧ sound t := by
  simp [sequence,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨inv,ds,read,trace⟩ := ok
  exact ⟨ds,read,inv,trace,(arbitrary inv trace).1⟩

theorem indexes (ok : sequence r i xs = some t) : stored t := by
  obtain ⟨_,_,_,steps,_⟩ := output ok
  exact allStored (by simp [stored]) steps

theorem preservesKeys (ok : sequence r i xs = some t) (m : k ∈ i.live) : k ∈ directory t := by
  obtain ⟨_,_,initial,steps,_⟩ := output ok
  exact (arbitrary initial steps).2.1 k (List.mem_append_left _ m)

#print axioms bound
#print axioms output
#print axioms indexes
#print axioms preservesKeys

end Wvn.ArchiveReplay
