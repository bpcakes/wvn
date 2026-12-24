import SubmitCatalog

/- PS-WIRE-LOG-03 and PS-WIRE-TREE-02. Resolution of references in a Submit. Base and CopyInfo
   sources require published revisions under the same Repository before
   the frame. The CopyInfo source must be a leaf of the named revision.
   BlobIds in new files, Conflict sides, pointers and optional trace
   references resolve in the isolated slot cut. -/
namespace Wvn.SubmitClosure
open WireCbor (Data)
open SequenceWire (Digest)
open EvidenceClosure (Reader opened closure)
open TreeSplice (Trees Leaves)
open BonsaiProjection (Change)
open RecordCbor (decode)

structure History where
  repo : String
  earlier : List Digest
  before : Reader
  trees : Trees
  everLanded : List Digest

def rootOf (repo : String) : Data → Option Digest
  | .array [_,.text r,_,_,_,_,root,_,_,_,_,_,_] =>
    if repo = r then Digest.read root else none
  | _ => none

def locate (h : History) (rev : Digest) : Option Leaves := do
  guard (rev ∈ h.earlier)
  let header ← opened h.before rev 6
  let root ← rootOf h.repo (← decode header)
  h.trees.lookup root

def base (h : History) : Option Digest → Option Leaves
  | none => some []
  | some d => locate h d

def copy (h : History) (edit : Change) : Bool :=
  match edit.copied with
  | none => true
  | some (d,p) => (locate h d).any fun leaves => decide (p ∈ leaves.map Prod.fst)

theorem originally (hit : locate h rev = some rows) :
    rev ∈ h.earlier ∧ ∃ header d root,
      opened h.before rev 6 = some header ∧ decode header = some d ∧
      rootOf h.repo d = some root ∧ h.trees.lookup root = some rows := by
  simp [locate,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨past,raw,r,d,read,root,chosen,yes⟩ := hit
  exact ⟨past,raw,d,root,r,read,chosen,yes⟩

theorem copied (yes : copy h edit = true) (fromRev : edit.copied = some (d,p)) :
    d ∈ h.earlier ∧ ∃ rows v, locate h d = some rows ∧ (p,v) ∈ rows := by
  simp [copy,fromRev,Option.any_eq_true] at yes
  obtain ⟨rows,hit,item,mem⟩ := yes
  exact ⟨(originally hit).1,rows,item,hit,mem⟩

def file (r : Reader) : Data → Bool
  | .array [blob,rep,.flag chunk,.flag _,.nat n] =>
    ((Digest.read blob).any fun b =>
      (Digest.read rep).any fun t => (closure r ⟨b,t,chunk,n⟩).isSome)
  | _ => false

def term (r : Reader) : Data → Bool
  | .array [.nat 0,b] => file r b
  | t => CoreTree.term t

def side (r : Reader) : Data → Bool
  | .array [t,_] => term r t
  | _ => false

def complete (r : Reader) : Option Data → Bool
  | some (.array [.nat 0,b]) => file r b
  | some (.array [.nat 4,.array [old,.array sides]]) =>
    (match old with | .null => true | t => term r t) && sides.all (side r)
  | some (.array [.nat 1,_]) | some (.array [.nat 3,_]) | none => true
  | _ => false

def whole (r : Reader) (maximum : Nat) (d : Digest) :=
  (opened r d 3).any fun bs => decide (bs.size ≤ maximum)

def optionalWhole (r : Reader) (maximum : Nat) (d : Option Digest) :=
  d.all (whole r maximum)

def linked (r : Reader) (h : History) (edit : Change) :=
  copy h edit && optionalWhole r 1024 edit.pointer && complete r edit.value

def prose (r : Reader) (d : Digest) :=
  (opened r d 3).any fun bs =>
    decide (bs.size ≤ 262144) && (decode bs).any SignedRecords.prose

def salted (r : Reader) (test : Data → Bool) (ref : Option Digest) :=
  ref.all fun d => (opened r d 3).any fun bs =>
    decide (bs.size ≤ 262144) && (decode bs).any test

theorem saltedValue (yes : salted r test ref = true) (linked : ref = some d) :
    ∃ bs value, opened r d 3 = some bs ∧ bs.size ≤ 262144 ∧
      decode bs = some value ∧ test value = true := by
  simp only [salted,Option.all_eq_true] at yes
  have found := yes d linked
  simp only [Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at found
  obtain ⟨bs,found,cap,x,read,valid⟩ := found
  exact ⟨_,_,found,cap,read,valid⟩

def bindsTask (raw : ByteArray) :=
  match decode raw with
  | some (.array [_,_,.array tasks,_]) => !tasks.isEmpty
  | _ => false

def traceValue (r : Reader) (key : Digest) :=
  (EvidenceClosure.readBytes r key).any fun bs => (decode bs).any SignedRecords.saltedBytes

theorem decodedTrace (ok : traceValue r key = true) :
    ∃ bytes msg, EvidenceClosure.readBytes r key = some bytes ∧
      decode bytes = some msg ∧ SignedRecords.saltedBytes msg = true := by
  simp only [traceValue,Option.any_eq_true] at ok
  obtain ⟨bytes,read,msg,decoded,salted⟩ := ok
  exact ⟨_,_,read,decoded,salted⟩

theorem chunkedTrace (ok : traceValue r key = true)
    (raw : EvidenceClosure.readBytes r key = some bytes) (large : 262144 < bytes.size) :
    (∃ whole, FileRead.assembled r.hash r.codec r.gear r.packs whole key bytes.size bytes) ∧
      ∃ msg, decode bytes = some msg ∧ SignedRecords.saltedBytes msg = true := by
  obtain ⟨whole,checked,_⟩ := EvidenceClosure.assembled raw large
  obtain ⟨_,msg,input,fields,salted⟩ := decodedTrace ok
  cases Option.some.inj (raw.symm.trans input)
  exact ⟨⟨whole,checked⟩,msg,fields,salted⟩

def intent (r : Reader) (raw : ByteArray) :=
  (decode raw).any fun v => match v with
    | .array [_,p,_,trace] =>
      (Digest.read p).any (prose r) &&
        (SequenceWire.readDigest trace).any (fun id => id.all (traceValue r))
    | _ => false

def allLeaves (r : Reader) (after : Leaves) :=
  after.all fun leaf => complete r (some leaf.2)

theorem eachLeaf (h : allLeaves r after = true) (m : (path,item) ∈ after) :
    complete r (some item) = true := List.all_eq_true.mp h _ m

theorem closedFile (checked : file r (.array [blob,rep,.flag c,.flag x,.nat n]) = true) :
    ∃ b t ks, Digest.read blob = some b ∧ Digest.read rep = some t ∧
      closure r ⟨b,t,c,n⟩ = some ks ∧ ∀ k ∈ ks, k.1 ∉ r.removed := by
  simp only [file,Option.any_eq_true,Option.isSome_iff_exists] at checked
  obtain ⟨b,a,t,h,ks,exactBytes⟩ := checked
  exact ⟨b,t,ks,a,h,exactBytes,(EvidenceClosure.footprintComplete exactBytes).1⟩

theorem positive (yes : complete r (some (.array [.nat 4,.array [old,.array sides]])) = true)
    (occurrence : .array [.array [.nat 0,item],origin] ∈ sides) :
    file r item = true := by
  simpa [side,term] using List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 _ occurrence

theorem pointer (yes : linked r h edit = true) :
    copy h edit = true ∧ (∀ key, edit.pointer = some key →
      ∃ raw, opened r key 3 = some raw ∧ raw.size ≤ 1024) ∧
    complete r edit.value = true := by
  simpa [linked,and_assoc,optionalWhole,Option.all_eq_true,whole,Option.any_eq_true] using yes

theorem traceBytes (yes : intent r raw = true) :
    ∃ a b c e d t bytes value, decode raw = some (.array [a,b,c,e]) ∧
      Digest.read b = some d ∧ opened r d 3 = some bytes ∧ bytes.size ≤ 262144 ∧
      decode bytes = some value ∧ SignedRecords.prose value = true ∧
      SequenceWire.readDigest e = some t ∧
      ∀ key, t = some key → ∃ bs msg, EvidenceClosure.readBytes r key = some bs ∧
        decode bs = some msg ∧ SignedRecords.saltedBytes msg = true := by
  simp only [intent,Option.any_eq_true] at yes
  obtain ⟨v,input,read⟩ := yes
  split at read
  · simp only [prose,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at read
    obtain ⟨⟨d,k,bs,seen,cap,value,msg,valid⟩,t,target,trace⟩ := read
    simp only [Option.all_eq_true] at trace
    exact ⟨_,_,_,_,d,t,bs,value,input,k,seen,cap,msg,valid,target,fun _ e => decodedTrace (trace _ e)⟩
  · contradiction

#print axioms originally
#print axioms copied
#print axioms saltedValue
#print axioms decodedTrace
#print axioms chunkedTrace
#print axioms eachLeaf
#print axioms closedFile
#print axioms positive
#print axioms pointer
#print axioms traceBytes

end Wvn.SubmitClosure
