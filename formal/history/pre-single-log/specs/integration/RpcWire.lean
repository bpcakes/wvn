import CheckWire
import JobEntryWire
import CommitWire
import TokenWire
import FrameWire
/- sharded WIRE-CHK-04 and sharded WIRE-HOLD-01. The nested record readers cover
   the defined tuples. FetchFrames references the ticket/fragment codecs.
   Authorization, clocks and the dispatch PUT are separate transitions. -/
namespace Wvn.RpcWire
open WireCbor WireFields WireSettlement

def lease : Data → Bool
  | .array [.nat 1,runner,signer,platform,tier,variants,cpu,ram] =>
    segmentId runner && octets 32 signer && segmentId platform && num 0 1 tier &&
      many 1 64 segmentId variants && u32 cpu && u32 ram
  | _ => false

def ordinal (skip : Bool) : Data → Bool
  | .null => skip
  | v => !skip && sql v

def bundle : Data → Bool
  | .array [.nat 1,job,ord,cand,base,policy,scope,spec,taint,expires,effect] =>
    (origin job).any fun o =>
      JobEntryWire.payload 8 (.array [job,effect]) && octets 32 cand && opt (octets 32) base &&
      octets 32 policy && octets 32 scope && CheckWire.spec spec && sql taint && sql expires &&
      ordinal (CheckWire.pureCheck o.kind spec) ord
  | _ => false

theorem dispatch (ok : bundle (.array [.nat 1,j,n,c,b,p,d,s,t,x,e]) = true) :
    ∃ o, origin j = some o ∧ o.valid = true ∧ CheckWire.spec s = true ∧
      (n = .null ↔ CheckWire.pureCheck o.kind s = true) := by
  cases h : origin j with
  | none => simp [bundle,h] at ok
  | some o =>
    simp only [bundle,JobEntryWire.payload,h,Option.any_some,Bool.and_eq_true] at ok
    refine ⟨o,rfl,ok.1.1.1.1.1.1.1.1.1,ok.1.1.1.2,?_⟩
    have guardOk := ok.2
    cases n <;> simp [ordinal] at guardOk ⊢ <;> simp_all

def heartbeat : Data → Bool
  | .array [.nat 1,job,rss,atMs] => JobEntryWire.job job && u32 rss && sql atMs
  | _ => false

def continueLease : Data → Bool
  | .array [.nat 1,.flag _,expires] => sql expires
  | _ => false

def recover : Data → Bool
  | .array [.nat 1,j] => JobEntryWire.job j
  | _ => false

def settled : Data → Bool
  | .array [.nat 1,ord,id] => opt sql ord && opt (octets 32) id
  | _ => false

def submit : Data → Bool
  | .array [.nat 1,g,repo,chg,s,heads,base,edits,kind,desc,k] =>
    pos g && repoId repo && segmentId chg && fixed s && many 0 16 (octets 32) heads &&
    opt (octets 32) base && RevisionWire.edits edits && num 0 6 kind &&
    text 0 65536 desc && text 1 256 k
  | _ => false

def submitted : Data → Bool
  | .array [.nat 1,r,t,heads,status] =>
    octets 32 r && octets 32 t && many 1 16 (octets 32) heads && num 0 7 status
  | _ => false

def reservation : Data → Bool
  | .array [.nat 1,id,.text repo,branch,.bytes grant,receipts,.array window,pins,waiver,undo,
      consumers,.nat atMs,.nat expires,.nat retry,.nat checked] =>
    (TokenWire.body grant).any fun c =>
      match window.head? with
      | some (.array [_,_,_,_,_,_,base,_,_,_]) =>
        let commit := Data.array [id,branch,.text c.actor,.text c.sponsor,.nat atMs,base,
          .array window,pins,waiver,undo,consumers]
        decide (c.repo = repo ∧ c.issued ≤ atMs ∧ atMs < c.expires ∧ atMs < expires ∧
          expires < JournalFrame.maxSQL ∧ retry ≤ 8 ∧ checked < JournalFrame.maxSQL - 8194) &&
          TokenWire.grantsVerb c.verbs .land && many 0 4096 (octets 32) receipts &&
          JobEntryWire.localPins repo pins && (CommitWire.read commit).isSome
      | _ => false
  | _ => false

theorem request (ok : submit (.array [.nat 1,g,r,c,s,heads,b,files,k,d,i]) = true) :
    pos g = true ∧ fixed s = true ∧ RevisionWire.edits files = true ∧ text 1 256 i = true := by
  simp only [submit,Bool.and_eq_true] at ok
  exact ⟨ok.1.1.1.1.1.1.1.1.1,ok.1.1.1.1.1.1.2,ok.1.1.1.2,ok.2⟩

def install : Data → Bool
  | .array [.nat 1,i,b,g,n] => fixed i && segmentId b && pos g && sql n
  | _ => false

def allocation : Data → Bool
  | .array [.nat 1,id,sponsor,atMs] => fixed id && segmentId sponsor && sql atMs
  | _ => false

def reply : Data → Bool
  | .array [.nat 0,g] => pos g
  | .array [.nat 1,.array [s,n,i]] => (FrameWire.readShard s).isSome && sql n && num 0 31 i
  | _ => false

theorem localOrigin : reply (.array [.nat 0,g]) = true ↔ pos g = true := by rfl

theorem position (h : reply (.array [.nat 1,.array [s,.nat n,.nat i]]) = true) :
    n < JournalFrame.maxSQL ∧ i < 32 := by
  simp [reply,sql,num] at h
  unfold JournalFrame.maxSQL at *
  omega

#print axioms dispatch
#print axioms request
#print axioms localOrigin
#print axioms position
end Wvn.RpcWire
