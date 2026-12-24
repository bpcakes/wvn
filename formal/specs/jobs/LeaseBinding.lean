import RunnerLease
import UpstreamCommit

/- PS-WIRE-CHK-04. Only the off-log response contains the opened tuple.
   The dispatch cut and the lease return cut may be different. Both
   authorization checks use the enrolled runner's key and Repository. -/
namespace Wvn.LeaseBinding
open WireCbor (Data)
open SequenceWire (Digest)
open RunnerPrefix (Fact)
open CheckHistory (History Block facts)
open EntryMerkle (Hash)

def slots (h : History) := h.flatMap fun b => b.slots.map fun d => (b.head.ordinal,d)

def registration (repo name : String) (key : Digest) : Nat × Fact → Option ReceiptRule.Enrollment
  | (_, .registered who platform assurance) =>
    if who = name then some ⟨repo,name,key,platform,assurance⟩ else none
  | _ => none

def active (h : History) (n : Nat) (repo name : String) (key : Digest) :=
  ((facts h).filterMap (registration repo name key)).any (RunnerPrefix.live (facts h) n)

def opens (hash : Hash) (h : History) (repo : String) (stored candidate : Data) : Bool :=
  match stored,candidate with
  | .null,.null => true
  | _,_ => (Digest.read stored).any fun d => (UpstreamCommit.parse candidate).any fun x =>
      decide (UpstreamCommit.calculate hash h repo x = some d)

def authorize (hash : Hash) (h : History) (pos : Option Nat) : Data → Bool
  | .array [_,.array [.text repo,_,_,_,.text name,signer,_,_],_,
      .array [_,_,_,_,_,_,_,_,_,id],_,_,candidate,_] =>
    (Digest.read signer).any fun key =>
      active h h.length repo name key && pos.all (fun n => active h n repo name key) &&
      opens hash h repo id candidate
  | _ => false

def check (hash : Hash) (h : History) (spec : Digest) (raw : ByteArray) : Bool :=
  (RunnerLease.check hash (slots h) h.length spec raw).any fun k =>
    (RecordCbor.decode raw).any (authorize hash h k.position)

variable {hash : Hash}

theorem openInput {id : Data} (ok : opens hash h repo id candidate = true) :
    (id = .null ∧ candidate = .null) ∨ ∃ d x,
      Digest.read id = some d ∧ UpstreamCommit.parse candidate = some x ∧
      UpstreamCommit.calculate hash h repo x = some d := by
  unfold opens at ok
  split at ok
  · exact .inl ⟨rfl,rfl⟩
  · right
    simp only [Option.any_eq_true,decide_eq_true_eq] at ok
    obtain ⟨d,a,x,b,c⟩ := ok
    exact ⟨d,x,a,b,c⟩

theorem dispatchCut (ok : check hash h spec raw = true) :
    ∃ k d, RunnerLease.check hash (slots h) h.length spec raw = some k ∧
      RecordCbor.decode raw = some d ∧ authorize hash h k.position d = true := by
  simp only [check,Option.any_eq_true] at ok
  obtain ⟨k,s,d,r,a⟩ := ok
  exact ⟨k,d,s,r,a⟩

theorem beforeLease (ok : check hash h spec raw = true) :
    ∃ k, RunnerLease.check hash (slots h) h.length spec raw = some k ∧
      (∀ i, k.position = some i → i < h.length ∧ ∃ b ∈ h, b.head.ordinal = i ∧
        ∃ x ∈ b.slots, EntryLinks.eqBytes x k.expected = true) := by
  obtain ⟨k,_,s,_,_⟩ := dispatchCut ok
  refine ⟨k,s,?_⟩
  intro i eq
  have issued := (RunnerLease.admissible s).2.2.2
  rw [eq] at issued
  obtain ⟨earlier,x,m,same⟩ := RunnerLease.earlier issued
  obtain ⟨b,hb,hit⟩ := List.mem_flatMap.mp m
  obtain ⟨a,ma,e⟩ := List.mem_map.mp hit
  cases e
  exact ⟨earlier,b,hb,rfl,_,ma,same⟩

theorem granted (ok : active h n repo name key = true) :
    ∃ platform assurance,
      RunnerPrefix.live (facts h) n ⟨repo,name,key,platform,assurance⟩ = true := by
  obtain ⟨e,m,l⟩ := List.any_eq_true.mp ok
  obtain ⟨⟨i,f⟩,_,gr⟩ := List.mem_filterMap.mp m
  cases f <;> simp [registration] at gr
  obtain ⟨_,rfl⟩ := gr
  exact ⟨_,_,l⟩

theorem both (ok : authorize hash h pos (.array [v,.array [.text repo,k,j,a,.text name,s,w,e],index,
    .array [p,q,t,u,z,o,b,c,y,binding],spec,expires,opened,regen]) = true) :
    ∃ d, Digest.read s = some d ∧ active h h.length repo name d = true ∧
      (∀ n, pos = some n → active h n repo name d = true) ∧
      opens hash h repo binding opened = true := by
  simp only [authorize,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨key,seen,⟨current,atCut⟩,opened⟩ := ok
  refine ⟨key,seen,current,?_,opened⟩
  rintro n rfl
  exact atCut

#print axioms openInput
#print axioms dispatchCut
#print axioms beforeLease
#print axioms granted
#print axioms both

end Wvn.LeaseBinding
