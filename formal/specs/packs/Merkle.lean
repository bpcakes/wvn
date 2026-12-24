import Dictionary

/- PS-CORE-02 and PS-WIRE-PACK-01..03. A file read authenticates the
   complete selected inventory and enforces the Repository's chosen
   digest algorithm at every physical lookup. Hashing and decompression
   are externally supplied observations. -/
namespace Wvn.Merkle
open EntryMerkle (Hash)
open PackLookup (Codec Cut member)
open SequenceWire (Digest)
open AuthenticatedFile (indexed)
open CatalogAudit (verify)

def localCut (ps : Cut) (alg : Nat) :=
  ps.all (fun p => decide (p.footer.alg = alg))

def fetch (h : Hash) (c : Codec) (g : FastCDC.Gear) (r : String) (alg : Nat)
    (src : List CatalogFrame.Source) (blob rep : Digest) (n : Nat) : Option ByteArray := do
  guard (blob.alg = alg ∧ rep.alg = alg)
  let ps ← verify h c r src
  guard (localCut ps alg)
  FileRead.read h c g ps blob rep n

variable {h : Hash} {c : Codec} {g : FastCDC.Gear} {ps : Cut}

theorem boundCut (ok : fetch h c g r alg src blob rep n = some data) :
    blob.alg = alg ∧ rep.alg = alg ∧ AuthenticatedFile.fetch h c g r src blob rep n = some data ∧
    ∃ ps, verify h c r src = some ps ∧ localCut ps alg = true ∧
      FileRead.read h c g ps blob rep n = some data := by
  simp [fetch,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨a,b⟩,ps,v,localAlg,get⟩ := ok
  exact ⟨a,b,by simp [AuthenticatedFile.fetch,v,get],ps,v,localAlg,get⟩

theorem algorithm (ok : localCut ps alg = true) (m : indexed ps d k) : d.alg = alg := by
  obtain ⟨p,pm,_,_,a,_⟩ := m
  exact a.symm.trans (of_decide_eq_true (List.all_eq_true.mp ok p pm))

theorem byteCount (ok : fetch h c g r alg src blob rep n = some data) :
    data.size = n ∧ n ≤ 68719476736 ∧ h alg data = some blob.bytes := by
  obtain ⟨same,_,hit,_⟩ := boundCut ok
  obtain ⟨size,limit,bound,_⟩ := AuthenticatedFile.authority hit
  exact ⟨size,limit,same ▸ bound⟩

theorem small (ok : fetch h c g r alg src blob rep n = some data) (tiny : n ≤ 262144) :
    blob = rep ∧ ∃ ps, verify h c r src = some ps ∧ indexed ps blob 3 ∧
      member h c ps blob 3 = some data := by
  obtain ⟨_,_,_,ps,v,_,got⟩ := boundCut ok
  obtain ⟨same,_,read,_⟩ := FileRead.whole got tiny
  exact ⟨same,ps,v,(AuthenticatedFile.iffIndexed v).mp (by simp [read]),read⟩

theorem closure (ok : fetch h c g r alg src blob rep n = some data) (large : 262144 < n) :
    ∃ ps raw manifest, verify h c r src = some ps ∧ localCut ps alg = true ∧
      member h c ps rep 2 = some raw ∧
      h alg (MemberInput.message "wvn-chunk-manifest-v1" raw) = some rep.bytes ∧
      CoreManifest.parse raw = some manifest ∧ manifest.whole = blob ∧ manifest.total = n ∧
      1 ≤ manifest.pieces.length ∧ manifest.pieces.length ≤ 16384 ∧
      CoreCuts.cuts g data.data.toList = manifest.pieces.map CoreManifest.Piece.size ∧
      ∀ x ∈ manifest.pieces, x.key.alg = alg ∧ indexed ps x.key 4 ∧
        ∃ bytes, member h c ps x.key 4 = some bytes ∧ bytes.size = x.size ∧
          h alg bytes = some x.key.bytes := by
  obtain ⟨_,same,_,ps,v,localAlg,got⟩ := boundCut ok
  obtain ⟨raw,m,read,parsed,whole,size,cuts,each⟩ := (FileRead.joined got large).1
  obtain ⟨_,test,valid,preimage⟩ := MemberInput.manifestInput (PackLookup.readMember read).1
  cases Option.some.inj (test.symm.trans parsed)
  simp only [CoreManifest.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  refine ⟨ps,raw,m,v,localAlg,read,same ▸ preimage,parsed,whole,size,valid.1.1.2.2.2.1,
    valid.1.1.2.2.2.2.1,cuts,?_⟩
  intro x mem
  obtain ⟨bytes,found,length,auth⟩ := each x mem
  have indexed := (AuthenticatedFile.iffIndexed (d := x.key) (k := 4) v).mp (by simp [found])
  have eq := algorithm localAlg indexed
  exact ⟨eq,indexed,bytes,found,length,eq ▸ auth⟩

theorem mixed (loaded : verify h c r src = some ps)
    (m : p ∈ ps) (wrong : p.footer.alg ≠ alg) :
    fetch h c g r alg src blob rep n = none := by
  cases test : fetch h c g r alg src blob rep n with
  | none => rfl
  | some _ =>
    obtain ⟨_,_,_,_,hit,all,_⟩ := boundCut test
    cases Option.some.inj (hit.symm.trans loaded)
    exact False.elim (wrong (of_decide_eq_true (List.all_eq_true.mp all _ m)))

#print axioms boundCut
#print axioms algorithm
#print axioms byteCount
#print axioms small
#print axioms closure
#print axioms mixed

end Wvn.Merkle
