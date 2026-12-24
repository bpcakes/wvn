import OracleArgs
import OfflineClosure
/- sharded WIRE-REP-08. Convert supplied member selections to the same
   lossless Repository and Pack identifiers as the frame parser. -/
namespace Wvn.OfflineArgs
open OracleCbor OracleArgs OfflineClosure

def lane (k : Nat) := if k = 1 ∨ k = 2 ∨ k = 6 then 1 else 2

def member (repo : String) : Value → Option (Nat × DependencyWalk.Row)
  | .array [.nat i,.bytes key,.nat kind,.nat size,.flag raw,.flag verified,chunks,dict] => do
    let s ← WireCbor.utf8 key
    let _ ← PackWire.parts s repo (lane kind)
    return (i,⟨WireAtoms.name repo,WireAtoms.name s,kind,size,raw,verified,← numbers chunks,← count dict⟩)
  | _ => none

def key (repo : String) : Value → Option Nat
  | .bytes s => return WireAtoms.name (← JobEntryWire.removals repo (.text (← WireCbor.utf8 s)))
  | _ => none

def cut (repo : String) : Value → Option Cut
  | .array [.bytes id,.nat expiry,.flag held,ks,roots] => do
    let b ← WireCbor.utf8 id
    guard (WireFields.identifier true b && WireFields.bounded expiry)
    return ⟨b,expiry,held,← vector (key repo) ks,← numbers roots⟩
  | _ => none

def pause : Value → Option Maintenance.Pause
  | .array [.flag traffic,.flag drained,.nat uploads,.nat landings,.flag quarantine,
        .nat storage,.nat now,.array rows] => do
    let pins ← rows.mapM fun row => do
      let .array [.nat epoch,.nat expiry] := row | none
      guard (epoch ≤ storage ∧ expiry < JournalFrame.maxSQL)
      return Physical.Pin.mk epoch expiry
    return ⟨traffic,drained,uploads,landings,quarantine,storage,now,pins⟩
  | _ => none

def run (raw : ByteArray) (state prior roots cuts members : Value) : Option Value := do
  let p ← read (← ProtocolCbor.read raw)
  let s ← pause state
  let active ← vector (key p.repo) prior
  let seals ← vector (cut p.repo) cuts
  let index ← vector (member p.repo) members
  let allowed := admit p s active seals (← numbers roots) index
  return .array [.flag allowed,.array (p.retired.map fun k => .flag (retained seals s.now k))]

theorem lanes : lane 1 = 1 ∧ lane 2 = 1 ∧ lane 3 = 2 ∧ lane 4 = 2 ∧ lane 5 = 2 ∧ lane 6 = 1 := by
  decide

#print axioms lanes
end Wvn.OfflineArgs
