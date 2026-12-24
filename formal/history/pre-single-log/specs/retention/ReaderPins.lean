import Reaper
/- Fresh pin identities and two renewals around an unobservable buffer.
   Rows are independently addressable. A removed identity stays spent.
   Time steps may be arbitrarily large, including pauses and restarts. -/
namespace Wvn.ReaderPins
open Physical
inductive Row where
  | unused | spent | issued (pin : Pin)

structure Table where
  now : Nat
  rows : Nat → Row

def put (t : Table) (i : Nat) (r : Row) : Table :=
  { t with rows := fun j => if j = i then r else t.rows j }

def renew (s : Table) (i expiry : Nat) : Option Table :=
  match s.rows i with
  | .issued p => if s.now < p.expires ∧ s.now < expiry then
      some (put s i (.issued ⟨p.epoch,expiry⟩)) else none
  | _ => none

def live (t : Table) (i epoch : Nat) :=
  ∃ e, t.rows i = .issued ⟨epoch,e⟩ ∧ t.now < e

def used (t : Table) (i : Nat) := t.rows i ≠ .unused

inductive Step : Table → Table → Prop where
  | tick (s : Table) (n : Nat) (fwd : s.now ≤ n) : Step s {s with now := n}
  | openPin (s : Table) (i : Nat) (p : Pin) (fresh : s.rows i = .unused) (ok : s.now < p.expires) :
      Step s (put s i (.issued p))
  | close (s : Table) (i : Nat) : Step s (put s i .spent)
  | extend (s : Table) (i e : Nat) {t : Table} (ok : renew s i e = some t) : Step s t

inductive Trace (s : Table) : Table → Prop where
  | start : Trace s s
  | next {t u : Table} (past : Trace s t) (step : Step t u) : Trace s u

variable {s t u : Table} {i j e epoch : Nat}

theorem success (h : renew s i e = some t) :
    ∃ p, s.rows i = .issued p ∧ s.now < p.expires ∧ s.now < e ∧
      t = put s i (.issued ⟨p.epoch,e⟩) := by
  unfold renew at h
  split at h
  · rename_i p found
    split at h
    · rename_i ok
      exact ⟨p,found,ok.1,ok.2,(Option.some.inj h).symm⟩
    · contradiction
  · contradiction

theorem independent (h : renew s i e = some t) (other : j ≠ i) :
    t.rows j = s.rows j := by
  obtain ⟨_,_,_,_,rfl⟩ := success h
  simp [put,other]

theorem fresh (h : live s i epoch) : used s i := by
  obtain ⟨e,row,_⟩ := h
  simp [used,row]

theorem spent (h : Trace s t) (started : used s i) : used t i := by
  induction h with
  | start => exact started
  | next _ step ih =>
    cases step with
    | tick => exact ih
    | openPin | close => unfold used put; simp only; split <;> first | exact ih | exact fun h => by contradiction
    | extend _ _ ok =>
      obtain ⟨_,_,_,_,rfl⟩ := success ok
      unfold used put
      simp only
      split <;> first | exact ih | exact fun h => by contradiction

theorem backward (h : Trace s t) (begun : used s i) (ending : live t i epoch) :
    live s i epoch := by
  induction h with
  | start => exact ending
  | @next t u history change ih =>
    apply ih
    have old := spent history begun
    obtain ⟨expiry,row,ok⟩ := ending
    cases change with
    | tick _ fwd => exact ⟨_,row,Nat.lt_of_le_of_lt fwd ok⟩
    | openPin j _ unused _ =>
      have diff : i ≠ j := by intro same; subst j; exact old unused
      exact ⟨expiry,by simpa [put,diff] using row,ok⟩
    | close j =>
      by_cases same : i = j
      · simp [put,same] at row
      · exact ⟨expiry,by simpa [put,same] using row,ok⟩
    | extend j _ good =>
      obtain ⟨⟨a,b⟩,found,was,_,rfl⟩ := success good
      by_cases same : i = j
      · subst j
        simp [put] at row
        obtain ⟨rfl,_⟩ := row
        exact ⟨_,found,was⟩
      · exact ⟨expiry,by simpa [put,same] using row,ok⟩

-- A post-read success for the same identity cannot change the pinned epoch.
theorem postRead (left : Trace s t) (right : Trace t u)
    (start : live s i epoch) {v : Table} (done : renew u i e = some v) :
    live t i epoch := by
  obtain ⟨⟨a,b⟩,found,ok,_,_⟩ := success done
  have atEnd : live u i a := ⟨_,found,ok⟩
  have mid := backward right (spent left (fresh start)) atEnd
  obtain ⟨_,old,_⟩ := backward left (fresh start) mid
  obtain ⟨_,first,_⟩ := start
  have same := (Pin.mk.inj (Row.issued.inj (old.symm.trans first))).1
  exact same ▸ mid

theorem preventsReap (rows : Reaper.Record) (time : rows.now = t.now)
    (listed : ∀ p, t.rows i = .issued p → rows.readers p)
    {retired : Nat} (row : rows.row = .retired retired)
    (later : epoch ≤ retired) (active : live t i epoch) : ¬ Reaper.Eligible rows := by
  obtain ⟨e,item,valid⟩ := active
  exact fun eligible => Reaper.noReader eligible
    ⟨_,_,row,listed _ item,by rw [time]; exact valid,later⟩

def emit {B : Type} (data : B) (t : Table) (i e : Nat) :=
  (renew t i e).map (fun _ => data)

-- If bytes leave the private buffer, no intervening table state allowed
-- claiming a Pack that was active in the pinned snapshot.
theorem certified {B : Type} {s₀ : Table} {expiry before after : Nat} {raw sent : B}
    (initial : s₀.rows i = .issued ⟨epoch,expiry⟩) (beginRead : renew s₀ i before = some s)
    (left : Trace s t) (right : Trace t u) (finish : emit raw u i after = some sent)
    (rows : Reaper.Record) (time : rows.now = t.now)
    (listed : ∀ p, t.rows i = .issued p → rows.readers p)
    {retired : Nat} (row : rows.row = .retired retired) (later : epoch ≤ retired) :
    sent = raw ∧ ¬ Reaper.Eligible rows := by
  obtain ⟨p,found,_,ok,rfl⟩ := success beginRead
  have eq := Row.issued.inj (found.symm.trans initial)
  subst p
  obtain ⟨v,endRead,rfl⟩ := Option.map_eq_some_iff.mp finish
  have start : live (put s₀ i (.issued ⟨epoch,before⟩)) i epoch :=
    ⟨_,by simp [put],ok⟩
  exact ⟨rfl,preventsReap rows time listed row later (postRead left right start endRead)⟩

theorem discard {B : Type} (data : B) (expired : ¬∃ epoch, live t i epoch) :
    emit data t i e = none := by
  unfold emit
  cases h : renew t i e with
  | none => rfl
  | some _ =>
    obtain ⟨⟨a,b⟩,found,valid,_,_⟩ := success h
    exact False.elim (expired ⟨a,b,found,valid⟩)

#print axioms success
#print axioms independent
#print axioms fresh
#print axioms spent
#print axioms backward
#print axioms postRead
#print axioms preventsReap
#print axioms certified
#print axioms discard
end Wvn.ReaderPins
