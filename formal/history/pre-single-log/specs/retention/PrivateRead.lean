import ReaderPins
import CopyBackup
import FetchDecision
import JournalFrame
/- §§3.1, 4.2. Relate each private interval in a stream or active-only
   export to the actual Reader pin table. Other readers, expiry and
   close may interleave. A successful post-read check itself witnesses
   continuity, independent of how long the private read took. -/
namespace Wvn.PrivateRead
open ReaderPins Copy Store Index Graph JournalFrame

theorem advances (h : Trace s t) : s.now ≤ t.now := by
  induction h with
  | start => exact Nat.le_refl _
  | next _ step ih =>
    cases step with
    | tick _ ok => exact Nat.le_trans ih ok
    | openPin | close => exact ih
    | extend _ _ ok =>
      obtain ⟨_,_,_,_,rfl⟩ := success ok
      exact ih

structure Interval (i epoch : Nat) (s t u : Table) (next ceiling : Nat) : Prop where
  start : live s i epoch
  read : Trace s t
  clock : t.now ≤ ceiling ∧ ceiling < maxSQL
  bounded : next < maxSQL
  post : renew t i next = some u

variable {i epoch e limit : Nat} {s t u : Table} {M P B : Type}

theorem pin (h : Interval i epoch s t u e limit) :
    u.rows i = .issued ⟨epoch,e⟩ ∧ t.now = u.now ∧ u.now < e ∧ t.now < maxSQL := by
  obtain ⟨p,found,_,ok,rfl⟩ := success h.post
  obtain ⟨_,same,_⟩ := postRead h.read .start h.start h.post
  obtain ⟨pEpoch,pExpiry⟩ := p
  have eq := (Physical.Pin.mk.inj (Row.issued.inj (found.symm.trans same))).1
  subst pEpoch
  exact ⟨by simp [put],rfl,ok,Nat.lt_of_le_of_lt h.clock.1 h.clock.2⟩

theorem continuous (h : Interval i epoch s t u e limit) (left : Trace s mid) (right : Trace mid t) :
    live mid i epoch ∧ s.now ≤ mid.now ∧ mid.now ≤ u.now := by
  exact ⟨postRead left right h.start h.post,advances left,by rw [← (pin h).2.1]; exact advances right⟩

theorem protectedCopy (h : Interval i epoch s t u e limit) (left : Trace s mid) (right : Trace mid t)
    (rows : Reaper.Record) (time : rows.now = mid.now)
    (listed : ∀ p, mid.rows i = .issued p → rows.readers p)
    (row : rows.row = .retired retired) (later : epoch ≤ retired) : ¬ Reaper.Eligible rows :=
  preventsReap rows time listed row later (continuous h left right).1

-- The next interval starts on the very table returned by the prior
-- successful post-read renewal. A failure has no continuation here.
inductive Run (i epoch : Nat) (image : Image M P) (valid : P → B → Prop) :
    Table → Progress P B → Prop where
  | beginRead {s : Table} {e : Nat} (pin : s.rows i = .issued ⟨epoch,e⟩) (live : s.now < e)
      (bound : e < maxSQL) : Run i epoch image valid s (initial s.now e)
  | copy {s t u : Table} {p : Progress P B} {e ceiling : Nat} (before : Run i epoch image valid s p)
      (read : Interval i epoch s t u e ceiling) (key : P)
      (included : image.packs key) (bytes : B) (ok : valid key bytes) :
      Run i epoch image valid u (add p key bytes t.now e)

variable {valid : P → B → Prop} {image : Image M P} {p : Progress P B}

theorem linked (run : Run i epoch image valid s p) :
    Copies image valid p ∧ p.now = s.now ∧ s.rows i = .issued ⟨epoch,p.deadline⟩ ∧
    s.now < p.deadline ∧ p.deadline < maxSQL := by
  induction run with
  | beginRead h ok bound => exact ⟨.start _ _ ok,rfl,h,ok,bound⟩
  | @copy a b c old expiry lim _ interval key includeKey bytes ok ih =>
    obtain ⟨rows,now,next,_⟩ := pin interval
    obtain ⟨copies,prev,_,live,_⟩ := ih
    obtain ⟨prior,_,alive,_,_⟩ := success interval.post
    have order := advances interval.read
    have checked : Window old a.now a.now b.now prior.expires expiry :=
      ⟨⟨by rw [prev]; exact Nat.le_refl _,Nat.le_refl _,order⟩,live,alive,now.symm ▸ next⟩
    exact ⟨.copy copies key includeKey bytes ok checked,now,rows,next,interval.bounded⟩

theorem exactExport (run : Run i epoch image valid s p) (finish : Final image p)
    (source : P → B) (auth : ∀ k b, valid k b → b = source k)
    (cut : Complete child inside image) :
    (∀ k, image.packs k ↔ p.copied k = some (source k)) ∧
    ∀ member, From child image.roots member →
      ∃ k, inside k member ∧ p.copied k = some (source k) :=
  standalone cut (linked run).1 finish source auth

-- Restricted BlobReadTicket use is a separate check at release. The
-- caller supplies the current authority projection with the fresh time.
def send (data : B) (t : Table) (i expiry ceiling : Nat) (current : FetchDecision.Use)
    (ticket : Fetch.BlobReadTicket) (minted cancelled : Bool) : Option B :=
  if cancelled || !(FetchDecision.allow current ticket minted) || decide (current.now ≠ t.now)
  then none else if t.now ≤ ceiling ∧ ceiling < maxSQL ∧ expiry < maxSQL
  then emit data t i expiry else none

theorem output (start : live s i epoch) (left : Trace s mid) (right : Trace mid t)
    (ok : send data t i e limit current ticket minted cancelled = some delivered) :
    data = delivered ∧ cancelled = false ∧ current.now = t.now ∧
    FetchDecision.allow current ticket minted = true ∧ live mid i epoch ∧
    t.now ≤ limit ∧ limit < maxSQL ∧ e < maxSQL := by
  unfold send at ok
  split at ok
  · contradiction
  · rename_i permission
    split at ok
    · rename_i bounds
      obtain ⟨v,endRead,rfl⟩ := Option.map_eq_some_iff.mp ok
      simp at permission
      exact ⟨rfl,permission.1.1,permission.2,permission.1.2,postRead left right start endRead,bounds⟩
    · contradiction

theorem terminated (data : B)
    (stop : cancelled = true ∨ renew t i e = none ∨ current.activeSponsor = false) :
    send data t i e limit current ticket minted cancelled = none := by
  rcases stop with cancel|lost|revoked
  · simp [send,cancel]
  · simp [send,emit,lost]
  · simp [send,FetchDecision.sponsor revoked]

#print axioms advances
#print axioms pin
#print axioms continuous
#print axioms protectedCopy
#print axioms linked
#print axioms exactExport
#print axioms output
#print axioms terminated
end Wvn.PrivateRead
