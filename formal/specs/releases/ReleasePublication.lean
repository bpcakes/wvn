import ConfiguredCheck

/- PS-MUT-REL-01. Publication binds a surviving, independently readable
   pin set and an authorized BuildRelease result to the same landed
   revision and track. The decision prefix supplies the policy digest.
   No implicit association from a nearby PolicyConfig is made. -/
namespace Wvn.ReleasePublication
open SequenceWire (Digest)
open WireCbor (Data)
open ReceiptBytes (Slot Claim)
open EvidenceClosure (Reader opened)
open SignatureBinding (Verify)
open ReceiptCut (Entry)
open PolicyConfiguration (lookup str)

structure Bundle where
  repo : String
  release : String
  track : String
  rev : Digest
  root : Digest
  policy : Digest
  build : Digest
  env : Digest
  artifacts : Data
  checks : List String
  pins : List Data
  actor : String
  sponsorKind : Nat
  sponsor : String
  thread : String

def parse : Data → Option Bundle
  | .array [.text repo,.nat 18,.array [.nat 0,.array [b,.array pins,_,_,_,_,_]]] => do
    let .array [_,.text owner,.text rel,.text track,rev,root,policy,build,env,_,
      .array [.text actor,.nat kind,.text sponsor,_,_,.text thread,_,_],artifacts,.array checks] := b
      | none
    guard (owner = repo)
    return ⟨repo,rel,track,← Digest.read rev,← Digest.read root,← Digest.read policy,← Digest.read build,
      ← Digest.read env,artifacts,← checks.mapM str,pins,actor,kind,sponsor,thread⟩
  | _ => none

def publication (bs : ByteArray) : Option Bundle := do
  let value ← RecordCbor.decode bs
  guard (LogSchemas.inspect value = some 18)
  parse value

abbrev matchesMeta := PackLookup.matchesMeta

def pins (r : Reader) (b : Bundle) : Option Reader := do
  let ps ← b.pins.mapM fun m => r.packs.find? fun p => matchesMeta p m
  guard ((ps.map CatalogFrame.Pack.key).Nodup)
  return {r with packs := ps}

def fromTrack (r : Reader) (b : Bundle) (policy : Digest) (branch name : String) : Bool :=
  ((opened r policy 13).bind PolicyConfiguration.read).any fun cfg =>
    (lookup cfg.tracks b.track).any fun
      | .array [.array branches,.text build,.array checks,_] =>
        decide (build = name ∧ some b.checks = checks.mapM str) &&
        branches.any fun n => decide (str n = some branch)
      | _ => false

def item (b : Bundle) : Data → Bool
  | .array [_,_,rev,_,root,_,_,_,_] =>
    decide (Digest.read rev = some b.rev ∧ Digest.read root = some b.root)
  | _ => false

def landing (b : Bundle) (branch : String) (bs : ByteArray) :=
  (RecordCbor.decode bs).any fun value => decide (LogSchemas.inspect value = some 17) &&
    match value with
    | .array [.text repo,_,.array [_,.array [_,.text name,_,_,policy,.array items,_,_,_,_,_,_],_,_,_,_,_]] =>
      decide (repo = b.repo ∧ name = branch ∧ Digest.read policy = some b.policy) && items.any (item b)
    | _ => false

def revision (r : Reader) (b : Bundle) : Bool :=
  ((opened r b.rev 6).bind RecordCbor.decode).any fun
    | .array [_,.text repo,_,_,_,_,tree,intent,_,_,_,_,_] =>
      decide (repo = b.repo ∧ Digest.read tree = some b.root) && (opened r b.root 1).isSome &&
      (Digest.read intent).any fun i => (opened r i 7).isSome
    | _ => false

def produced : Data → Data → Bool
  | .map chosen,.map built => chosen.all fun e =>
    built.any fun f => RecordEquality.same 32 e.1 f.1 && RecordEquality.same 32 e.2 f.2
  | _,_ => false

theorem artifact (ok : produced (.map chosen) (.map built) = true) (m : k ∈ chosen) :
    k ∈ built := by
  simp only [produced,List.all_eq_true,List.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨f,mem,name,desc⟩ := ok k m
  have eq : k = f := Prod.ext (RecordEquality.equal name) (RecordEquality.equal desc)
  exact eq.symm ▸ mem

def attachments (r : Reader) (b : Bundle) :=
  (opened r b.build 9).any fun raw =>
    (ReceiptBytes.envelope SignedRecords.signedReceipt raw).any fun env =>
      match env.value with
      | .array [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,artifacts,_,_,_,_] =>
          produced b.artifacts artifacts
      | _ => false

def buildJob (s : Slot) :=
  match s.origin with
  | .array [_,.nat 2,_,_,_,_,_,_] => true
  | _ => false

def check (r : Reader) (v : Verify) (b : Bundle) (branch : String) (landed : ByteArray)
    (d : ConfiguredCheck.Decision) (e : Entry) :=
  decide (d.repo = b.repo ∧ d.snapshot.candidate = b.root ∧ d.policy = b.policy) &&
  fromTrack r b d.policy branch d.checkId && landing b branch landed &&
  (pins r b).any fun cut =>
    revision cut b && attachments cut b && (opened cut b.policy 13).isSome &&
    (ConfiguredCheck.claims r v d e).any fun (s,c) =>
      buildJob s && decide (s.receipt = b.build ∧ c.env = b.env ∧ c.root = b.root) &&
      (ReceiptCut.checked cut v e).isSome

variable {v : Verify}
theorem contained (ok : pins r b = some cut) :
    (cut.packs.map CatalogFrame.Pack.key).Nodup ∧ ∀ p ∈ cut.packs, p ∈ r.packs ∧
      ∃ m ∈ b.pins, matchesMeta p m = true := by
  simp [pins,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨ps,source,nd,rfl⟩ := ok
  refine ⟨nd,?_⟩
  intro p h
  obtain ⟨m,hit,found⟩ := EvidenceClosure.allOutputs source h
  have yes := List.find?_some found
  exact ⟨List.mem_of_find?_eq_some found,m,hit,yes⟩

theorem anchored (ok : check r v b branch land d e = true) :
    fromTrack r b d.policy branch d.checkId = true ∧ landing b branch land = true ∧
    ∃ cut s c, pins r b = some cut ∧ revision cut b = true ∧ attachments cut b = true ∧
      ConfiguredCheck.claims r v d e = some (s,c) ∧ buildJob s = true ∧
      s.receipt = b.build ∧ c.env = b.env ∧ c.root = b.root ∧
      ∃ row, ReceiptCut.checked cut v e = some row := by
  simp only [check,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq,
    Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨_,track⟩,land⟩,cut,ps,⟨⟨rev,art⟩,_⟩,⟨s,c⟩,ok,⟨kind,h,env,root⟩,yes⟩ := ok
  exact ⟨track,land,cut,s,c,ps,rev,art,ok,kind,h,env,root,yes⟩

#print axioms artifact
#print axioms contained
#print axioms anchored

end Wvn.ReleasePublication
