import LeaseSettlement
import QueueOracle

/- PS-MUT-QUE-01, PS-WIRE-CHK-03..04. Bind every elected failure to
   the authenticated bytes at both cuts and the dispatch evidence for
   that exact job. Lease replies are additional durable witnesses. -/
namespace Wvn.QueueBinding
open WireCbor (Data)
open QueueEvidence
open EvidenceClosure (Reader opened)
open SignatureBinding (Verify)

structure Attempt where
  report : QueueOracle.Report
  lease : ByteArray
  dispatches : List (Nat × Data)

def matched (r : Reader) (x : Attempt) : Option LeaseSettlement.Request := do
  let s ← slot x.report.entry.raw
  let bs ← opened r s.sid 8
  let env ← ReceiptBytes.envelope SignedRecords.signedSettlement bs
  LeaseSettlement.check r.hash x.dispatches x.report.ordinal s.expected.key.spec x.lease env.body

def accepts (r : Reader) (v : Verify) (p : QueueOracle.Period) (xs : List Attempt) :=
  QueueOracle.accepts r v p (xs.map Attempt.report) && xs.all fun x => (matched r x).isSome

variable {v : Verify}

theorem source (admit : admission r v x.report.signer x.report.entry = some w)
    (bound : matched r x = some job) :
    ∃ s d bs e o inputs f, slot x.report.entry.raw = some s ∧ prior r s x.report.entry = some d ∧
      w.target = s.expected ∧ w.settlement = s.sid ∧
      opened d s.sid 8 = some bs ∧ opened r s.sid 8 = some bs ∧
      ReceiptBytes.envelope SignedRecords.signedSettlement bs = some e ∧
      SignatureBinding.accept r.hash v SignatureBinding.settlementDomain e.body s.signer x.report.entry.vk e.signature = true ∧
      e.value = .array [.nat 1,o,inputs,.array [.nat 1,f]] ∧ deterministic s.expected f = true ∧
      LeaseSettlement.check r.hash x.dispatches x.report.ordinal s.expected.key.spec x.lease
        e.body = some job := by
  obtain ⟨s,d,bs,_,pos,repo,wt,ws,atSlot,_,verified,atUse,_⟩ := checked admit
  obtain ⟨env,o,inputs,f,read,sig,_,candidate,_,fails⟩ := origin verified
  exact ⟨s,d,bs,env,o,inputs,f,pos,repo,wt,ws,atSlot,atUse,read,sig,candidate,fails,
    by simpa [matched,pos,atUse,read] using bound⟩

theorem eviction (yes : accepts r v p xs = true) :
    p.veto = false ∧ ∃ ws : List Witness, ws.length = p.retries+1 ∧
      (ws.map Witness.settlement).Nodup ∧ (ws.map (fun x => x.target.attempt)).Nodup ∧
      QueueOracle.evict p.live.key (ws.map Witness.settlement) p.bytes = true ∧
      ∀ w ∈ ws, w.target.key = p.live.key ∧ ∃ x ∈ xs, QueueOracle.eligible p x.report = true ∧
        admission r v x.report.signer x.report.entry = some w ∧
        ∃ job, matched r x = some job := by
  obtain ⟨hs,leases⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨veto,_,ws,n,ids,attempts,decision,checkedRows⟩ := QueueOracle.onePeriod hs
  refine ⟨veto,ws,n,ids,attempts,decision,?_⟩
  intro w m
  obtain ⟨key,y,mem,eligible,admit⟩ := checkedRows w m
  obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
  exact ⟨key,x,hit,eligible,admit,Option.isSome_iff_exists.mp (List.all_eq_true.mp leases x hit)⟩

theorem missing (hit : x ∈ xs) (bad : matched r x = none) : accepts r v p xs = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have yes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 x hit
  simp [bad] at yes
theorem payload (ok : ReceiptBytes.envelope test raw = some env) :
    RecordCbor.decode env.body = some env.value := by
  simp [ReceiptBytes.envelope,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,shape⟩ := ok
  split at shape
  · simp [Option.bind_eq_some_iff] at shape
    obtain ⟨val,read,rfl⟩ := shape
    exact read
  · contradiction

theorem issuedBase (admit : admission r v x.report.signer x.report.entry = some w)
    (bound : matched r x = some job) :
    ∃ (env : ReceiptBytes.Envelope), ∃ c b k d q exit log diag, env.value = Data.array [.nat 1,job.origin,job.inputs,.array [.nat 1,
      .array [.nat 1,c,b,k,d,q,.nat exit,.flag true,.flag true,.nat 0,log,diag]]] ∧
      SequenceWire.readDigest b = some job.base ∧ parse q = some w.target ∧
      LeaseSettlement.check r.hash x.dispatches x.report.ordinal w.target.key.spec x.lease
        env.body = some job := by
  obtain ⟨_,_,_,env,_,_,_,_,_,wt,_,_,_,read,_,value,fails,auth⟩ := source admit bound
  obtain ⟨_,_,_,_,_,_,_,_,rfl,_,_,_,_,parsed⟩ := exactTarget fails
  have observed := payload read
  rw [value] at observed
  obtain ⟨rfl,rfl,same,_⟩ := LeaseSettlement.sameBase auth observed
  rw [wt]
  exact ⟨env,_,_,_,_,_,_,_,_,value,same,parsed,auth⟩

#print axioms source
#print axioms eviction
#print axioms missing
#print axioms payload
#print axioms issuedBase

end Wvn.QueueBinding
