import CommitWire
import JobEntryWire
/- Structural recognizer for sharded WIRE-JF-01 and the assigned payloads.
   History-dependent guards and conflict footprints are separate. A
   reserved tag has no assigned payload in this version. -/
namespace Wvn.FrameWire
open WireCbor WireFields JournalFrame

inductive Shard where
  | ctl
  | repo (name : String)

def readShard : Data → Option Shard
  | .array [.nat 0,.array []] => some .ctl
  | .array [.nat 1,.text repo] => if identifier true repo then some (.repo repo) else none
  | _ => none

def subject : Data → Bool
  | .array [.nat 0,key] | .array [.nat 4,key] => octets 32 key
  | .array [.nat 1,name] | .array [.nat 2,name] => segmentId name
  | .array [.nat 3,token] => octets 16 token
  | _ => false

def cut : Data → Bool
  | .map xs => xs.all (fun e => (readShard e.1).isSome && sql e.2) &&
    xs.any fun e => match e.1 with | .array [.nat 0,.array []] => true | _ => false
  | _ => false

def barriers : Data → Bool
  | .map xs => decide (xs.length ≤ 65535) && xs.all (fun e => repoId e.1 && sql e.2)
  | _ => false

def actorKey (actor idem digest : Data) :=
  segmentId actor && text 1 256 idem && octets 32 digest

def genesis : Data → Bool
  | .array [.text root,k,.bytes pk,.text issuer,.bytes ik] =>
    identifier true root && num 0 1 k && identifier true issuer &&
    decide (root ≠ issuer ∧ pk.size = 32 ∧ ik.size = 32 ∧ pk ≠ ik)
  | _ => false

def roleScope : Data → Nat → Bool
  | .null,0 => true
  | .text r,k => identifier true r && decide (1 ≤ k ∧ k ≤ 5)
  | _,_ => false

def principal (a : String) (k : Nat) (r : String) (pk : Data) :=
  identifier true a && identifier true r &&
    (if k = 2 then match pk with | .null => true | _ => false
     else decide (k ≤ 1 ∧ a = r) && octets 32 pk)

def control (n now : Nat) : Nat → Data → Bool
  | 0,g => decide (n = 0) && genesis g
  | 1,.array [repo,sponsor] => decide (1 ≤ n) && repoId repo && segmentId sponsor
  | 2,.array [.text name,.nat kind,.text root,key,a,i,d] =>
    principal name kind root key && actorKey a i d
  | 3,.array [issuer,pk,a,i,d] => segmentId issuer && octets 32 pk && actorKey a i d
  | 4,.array [key,runner,repo,platform,tier,env,maximum,a,i,d] =>
    octets 32 key && segmentId runner && repoId repo && segmentId platform && num 0 1 tier &&
    sorted 64 segmentId env && num 0 2 maximum && actorKey a i d
  | 5,.array [repo,name,.nat role,a,i,d] | 6,.array [repo,name,.nat role,a,i,d] =>
    roleScope repo role && segmentId name && actorKey a i d
  | 7,.array [kek,digest,a,i,d] => segmentId kek && octets 32 digest && actorKey a i d
  | 8,.array [.nat t] => bounded t && decide (now ≤ t)
  | 9,.array [backup,db,manifest,ordinals,.array pages,.nat total,created,.nat expiry,.nat sealed] =>
    segmentId backup && octets 32 db && octets 32 manifest && cut ordinals &&
    many 1 1024 (octets 32) (.array pages) && sql created && bounded expiry &&
    decide (sealed < expiry ∧ total ≤ pages.length * 65536 ∧
            (if total = 0 then pages.length = 1 else pages.length ≤ total))
  | 10,.array [op,s,.nat start,a,i,d] =>
    pos op && subject s && bounded start && decide (start = n) && actorKey a i d
  | 11,.array [op,s,.nat start] => pos op && subject s && bounded start && decide (start < n)
  | 12,.array [install,backup,gen] => fixed install && segmentId backup && pos gen
  | 13,.array [install,backup,gen,.nat begin,r,.nat floor,.nat ceiling] =>
    fixed install && segmentId backup && pos gen && bounded begin && barriers r &&
    decide (begin < n ∧ floor < maxSQL - 60000 ∧ ceiling = floor+60000)
  | _,_ => false

def repository : Nat → Data → Bool
  | 0,.array [op,start,s] => pos op && sql start && subject s
  | 1,.array [install,gen,begin] => fixed install && pos gen && sql begin
  | 2,item => (CommitWire.read item).isSome
  | 3,.array [landing,branch] => pos landing && slashId branch
  | 4,.array [name,a,i,d,value] => slashId name && actorKey a i d && pos value
  | 5,.array [event,a,sponsor,thread,i,d,task,key,gen,fence,source] =>
    segmentId event && actorKey a i d && segmentId task && segmentId key && segmentId sponsor &&
    segmentId thread && pos gen && pos fence && opt (text 1 256) source
  | 6,.array [event,a,i,d,task,gen] => segmentId event && actorKey a i d && segmentId task && pos gen
  | 7,.array [event,a,operator,i,d,task,.nat prev,.nat next,token,reason] =>
    segmentId event && actorKey a i d && segmentId task && positive prev && positive next &&
    decide (next = prev+1) && opt (octets 16) token && segmentId operator && text 1 4096 reason
  | 8,p => JobEntryWire.payload 8 p
  | 9,p => JobEntryWire.payload 9 p
  | 10,p => JobEntryWire.payload 10 p
  | 12,p => JobEntryWire.payload 12 p
  | 17,.array [plan,operator,epoch,packs,retired,verified] =>
    fixed plan && segmentId operator && pos epoch && many 1 4096 PackWire.metadata packs &&
    many 1 65536 (text 1 65536) retired && many 0 65535 segmentId verified
  | _,_ => false

def hold : Data → Bool
  | .array [.nat 1,install,backup,created] => fixed install && segmentId backup && sql created
  | _ => false

def singleton : Shard → Nat → Bool
  | .ctl,t => decide (t = 0 ∨ t = 1 ∨ t = 12 ∨ t = 13)
  | .repo _,t => decide (t = 1 ∨ t = 17)

def payload (s : Shard) (n now tag : Nat) (p : Data) :=
  match s with
  | .ctl => decide (tag < 14 ∧ (n = 0 ↔ tag = 0)) && control n now tag p
  | .repo _ => decide (tag < 11 ∨ tag = 12 ∨ tag = 17) && repository tag p

def validEntry (s : Shard) (n now len : Nat) : Data → Bool
  | .array [.nat t,p] => (!singleton s t || len = 1) && payload s n now t p
  | _ => false

def writer : Data → Bool
  | .array [.nat t,_] => decide (t = 10 ∨ t = 11)
  | _ => false

def phase : Shard → List Data → Bool
  | .ctl,es => decide ((es.filter writer).length ≤ 1)
  | .repo _,_ => true

def context : Shard → Nat → Nat → Nat → List Data → Bool
  | .ctl,0,g,t,_ => decide (g = 1 ∧ t < maxSQL - 60000)
  | .ctl,_,_,_,_ => true
  | .repo r,_,g,_,es => es.all (JobEntryWire.agrees r g)

def valid (s : Shard) (n gen now : Nat) (entries : List Data) :=
  decide (n < maxSQL - 1 ∧ 1 ≤ gen ∧ gen < maxSQL ∧ now < maxSQL ∧
          1 ≤ entries.length ∧ entries.length ≤ 32) &&
    entries.all (validEntry s n now entries.length) && (phase s entries && context s n gen now entries)

def previous : Nat → Data → Bool
  | 0,.null => true
  | _+1,d => octets 32 d
  | _,_ => false

def frame : Data → Bool
  | .array [.nat 1,s,.nat n,prev,.nat gen,.nat now,.array entries] =>
    previous n prev && (readShard s).any (fun shard => valid shard n gen now entries)
  | _ => false

def accept (raw : ByteArray) := (ProtocolCbor.read raw).any frame

theorem canonical : accept bytes = true ↔
    ∃ x, ProtocolCbor.Canonical bytes x ∧ frame x = true := by
  simp only [accept,← ProtocolCbor.exact]
  cases ProtocolCbor.read bytes <;> simp

theorem shape (h : valid s n g now es = true) :
    n < maxSQL - 1 ∧ 1 ≤ g ∧ g < maxSQL ∧ now < maxSQL ∧
    1 ≤ es.length ∧ es.length ≤ 32 ∧ ∀ e ∈ es, validEntry s n now es.length e = true := by
  unfold valid at h
  rw [Bool.and_eq_true] at h
  simpa [and_assoc] using h.1

theorem single (h : valid s n g now es = true) (hit : Data.array [.nat t,p] ∈ es)
    (exclusive : singleton s t = true) : es.length = 1 := by
  have ok := (shape h).2.2.2.2.2.2 _ hit
  simp [validEntry,exclusive] at ok
  exact ok.1

theorem repoSpace (h : valid (.repo r) n g now es = true) (hit : Data.array [.nat t,p] ∈ es) :
    (t < 11 ∨ t = 12 ∨ t = 17) ∧ repository t p = true := by
  have ok := (shape h).2.2.2.2.2.2 _ hit
  simp [validEntry,payload] at ok
  exact ok.2

theorem controlSpace (h : valid .ctl n g now es = true) (hit : Data.array [.nat t,p] ∈ es) :
    (t < 14 ∧ (n = 0 ↔ t = 0)) ∧ control n now t p = true := by
  have ok := (shape h).2.2.2.2.2.2 _ hit
  simp [validEntry,payload] at ok
  exact ok.2

theorem noReserved (reserved : 11 ≤ tag) (release : tag ≠ 12) (other : tag ≠ 17) :
    validEntry (.repo r) n now len (.array [.nat tag,p]) = false := by
  simp [validEntry,payload,Nat.not_lt.mpr reserved,release,other]

theorem beginOrdinal (h : control n now 10 (.array [op,s,.nat start,a,i,d]) = true) : start = n := by
  simp [control] at h
  exact h.1.2

theorem paidClock (h : control n now 13
    (.array [i,b,g,.nat begin,r,.nat floor,.nat ceiling]) = true) :
    begin < n ∧ floor < maxSQL - 60000 ∧ ceiling = floor + 60000 ∧ ceiling < maxSQL := by
  simp [control] at h
  obtain ⟨_,before,bound,eq⟩ := h
  exact ⟨before,bound,eq,by omega⟩

theorem noCut (hit : (Data.text (shardName repo),v) ∈ xs) :
    cut (.map xs) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [cut,Bool.and_eq_true,List.all_eq_true] at h
  have impossible := (h.1 _ hit).1
  simp [readShard] at impossible

theorem genesisOnly (ok : valid .ctl 0 g t es = true)
    (hit : Data.array [.nat tag,p] ∈ es) :
    tag = 0 ∧ es.length = 1 ∧ genesis p = true := by
  obtain ⟨⟨_,zero⟩,ctl⟩ := controlSpace ok hit
  have eq := zero.mp rfl
  subst tag
  exact ⟨rfl,single ok hit (by decide),by simpa [control] using ctl⟩

theorem atMostOne (ok : valid .ctl n g t es = true) :
    (es.filter writer).length ≤ 1 := by
  unfold valid at ok
  simp only [Bool.and_eq_true] at ok
  simpa [phase] using ok.2.1

theorem contextual (ok : valid s n g t es = true) : context s n g t es = true := by
  simp only [valid,Bool.and_eq_true] at ok
  exact ok.2.2

theorem initialTime (ok : valid .ctl 0 g t es = true) :
    g = 1 ∧ t + 60000 < maxSQL := by
  have good := contextual ok
  simp [context] at good
  omega

theorem jobOrigin (ok : valid (.repo r) n g t es = true)
    (hit : Data.array [.nat 8,.array [j,e]] ∈ es) :
    ∃ o : WireSettlement.Origin, j = o.wire ∧ o.valid = true ∧ o.repo = r ∧ o.generation = g ∧
      (e = .null ↔ o.kind ≠ 3) := by
  have p := (repoSpace ok hit).2
  have agree := contextual ok
  simp only [context,List.all_eq_true] at agree
  exact JobEntryWire.started p (agree _ hit)

theorem chainZero : previous 0 p = true ↔ p = .null := by cases p <;> simp [previous]

theorem chainStep : previous (n+1) p = true ↔ octets 32 p = true := by rfl

theorem scopeNull : roleScope .null tag = true ↔ tag = 0 := by
  cases tag <;> simp [roleScope]

theorem scopeRepo (ok : roleScope (.text repo) tag = true) :
    identifier true repo = true ∧ 1 ≤ tag ∧ tag ≤ 5 := by
  simpa [roleScope] using ok

#print axioms canonical
#print axioms shape
#print axioms single
#print axioms repoSpace
#print axioms controlSpace
#print axioms noReserved
#print axioms beginOrdinal
#print axioms paidClock
#print axioms noCut
#print axioms genesisOnly
#print axioms atMostOne
#print axioms contextual
#print axioms initialTime
#print axioms jobOrigin
#print axioms chainZero
#print axioms chainStep
#print axioms scopeNull
#print axioms scopeRepo
end Wvn.FrameWire
