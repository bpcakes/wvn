import HistoricalLookup
import RetiredIndex
import EvidenceOracle
import LookupOracle

/- PS-WIRE-LOG-06. Operation 291 checks its exact
   extraction from admitted Packs, 292 uses only the certified prior
   directory and surviving Packs, and 293 checks the sequence of
   per-Repository membership images. -/
namespace Wvn.ArchiveOracle
open OracleArgs OracleCbor
open ArchiveDirectory (Label Listing Slot)
open SequenceWire (Digest)
open HistoricalLookup (Image Status)
open EntryMerkle (Hash)
open PackLookup (Codec)

def digest (x : Value) : Option Digest := do
  let d ← LookupOracle.target x
  guard (RecordCbor.digest d.wire)
  return d

def label : Value → Option Label
  | .array [v,.nat k] => do
    guard (1 ≤ k ∧ k ≤ 16)
    return (← digest v,k)
  | _ => none

def legal (repo address : String) (xs : List Label) : Bool :=
  xs.head?.any fun first =>
    let category := if CorePack.member 1 first.2 then 1 else 2
    RecordCbor.segment (.text repo) &&
    (PackWire.parts address repo category).any (fun key => RecordCbor.fixed key.2) &&
    xs.all (fun a => CorePack.member category a.2 && decide (a.1.alg = first.1.alg)) &&
    CoreDirectory.increasing (xs.map fun a => a.1.bytes.toList)

theorem located (ok : legal repo address xs = true) :
    ∃ k d i, address = PackWire.key repo k d i ∧ RecordCbor.fixed i = true ∧
      ∀ a ∈ xs, CorePack.member k a.2 = true := by
  simp only [legal,Option.any_eq_true,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨_,_,⟨⟨⟨_,pair,split,kind⟩,all⟩,_⟩⟩ := ok
  exact ⟨_,_,_,(PackWire.binds split).1,kind,fun _ m => (all _ m).1⟩

def labels : Value → Option (List Label)
  | .array [.nat 1,.array parts] => return (← parts.mapM (vector label)).flatten
  | wire => vector label wire

def listing (repo : String) : Value → Option Listing
  | .array [name,hashId,roles] => do
    let wid ← digest hashId
    let address ← EvidenceOracle.text name
    let xs ← labels roles
    guard (xs.length ≤ 262144 ∧ legal repo address xs = true)
    guard (xs.all fun a => decide (a.1.alg = wid.alg))
    return ⟨repo,address,wid,xs⟩
  | _ => none

def directory (repo : String) (rows : Value) : Option (List Listing) := do
  let listings ← vector (listing repo) rows
  guard ((listings.map Listing.address).Nodup)
  return listings

def image (repo : String) : Value → Option Image
  | .array [listings,erased] =>
    return ⟨← directory repo listings,← vector digest erased⟩
  | _ => none

def audit (first : Image) (changes : List Image) : Bool :=
  HistoricalLookup.clean first &&
    (LogReplay.replay HistoricalLookup.transition first changes).isSome

def read (hash : Hash) (codec : Codec) (slot : Slot) (listings : List Listing)
    (live : List CatalogFrame.Source) (erased : List Digest) (a : Label) : Option Status := do
  let ps ← CatalogAudit.verify hash codec slot.repo live
  HistoricalLookup.fetch hash codec slot listings ps erased a

def response : Option Status → Value
  | some (.present n) => .array [.nat 0,.nat n]
  | some .erased => .array [.nat 1]
  | none => .null

def compute (op : Nat) (args : List Value) : Option Value :=
  match op,args with
  | 300,[name,packs,hashes,decodes,.bytes raw] => do
    let repo ← EvidenceOracle.text name
    let nodes ← vector LookupOracle.sourcePack packs
    let obs ← vector MixedOracle.observation hashes
    let ds ← vector LookupOracle.sample decodes
    return .flag (MixedOracle.coherent obs && LookupOracle.consistent ds &&
      (RetiredIndex.inspect (MixedOracle.primitive obs) (LookupOracle.codec ds) repo nodes raw).isSome)
  | 291,[name,packs,hashes,decodes,rows] => do
    let repo ← EvidenceOracle.text name
    let nodes ← vector LookupOracle.sourcePack packs
    let obs ← vector MixedOracle.observation hashes
    let ds ← vector LookupOracle.sample decodes
    let some listings := directory repo rows | return .flag false
    return .flag (MixedOracle.coherent obs && LookupOracle.consistent ds &&
      (CatalogAudit.verify (MixedOracle.primitive obs) (LookupOracle.codec ds) repo nodes).any
        fun ps => decide (ArchiveDirectory.capture ps = listings))
  | 292,[name,rows,prior,own,packs,erased,hashes,decodes,role] => do
    let repo ← EvidenceOracle.text name
    let nodes ← vector LookupOracle.sourcePack packs
    let obs ← vector MixedOracle.observation hashes
    let ds ← vector LookupOracle.sample decodes
    let some listings := directory repo rows | return .null
    let some a := label role | return .null
    let slot : Slot := ⟨repo,← vector EvidenceOracle.text prior,← vector EvidenceOracle.text own⟩
    if !(MixedOracle.coherent obs && LookupOracle.consistent ds) then return .null
    return response (read (MixedOracle.primitive obs) (LookupOracle.codec ds) slot listings
      nodes (← vector digest erased) a)
  | 293,[name,initial,changes] => do
    let repo ← EvidenceOracle.text name
    let some old := image repo initial | return .flag false
    let some xs := vector (image repo) changes | return .flag false
    return .flag (audit old xs)
  | _,_ => none

variable {hash : Hash} {codec : Codec}
theorem restored (original : CatalogAudit.verify hash codec slot.repo first = some prior)
    (binding : ArchiveDirectory.authentic slot listings prior)
    (initial : HistoricalLookup.clean ⟨ArchiveDirectory.capture prior,old⟩ = true)
    (moves : LogReplay.replay HistoricalLookup.transition ⟨ArchiveDirectory.capture prior,old⟩
      changes = some ⟨ArchiveDirectory.capture ps,deleted⟩)
    (current : CatalogAudit.verify hash codec slot.repo inputs = some ps)
    (fresh : HistoricalLookup.clean ⟨ArchiveDirectory.capture ps,deleted⟩ = true) :
    (read hash codec slot listings inputs deleted (d,k)).isSome = true ↔
      (PackLookup.member hash codec prior d k).isSome = true := by
  simpa [read,current] using
    (HistoricalLookup.exact (d := d) (k := k) original binding initial moves current fresh)

theorem audited (h : audit first changes = true) :
    HistoricalLookup.clean first = true ∧
      ∃ last, LogReplay.replay HistoricalLookup.transition first changes = some last := by
  simpa [audit,Option.isSome_iff_exists] using h

#print axioms located
#print axioms restored
#print axioms audited

end Wvn.ArchiveOracle
