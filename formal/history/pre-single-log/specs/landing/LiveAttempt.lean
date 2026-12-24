import PassLifetime
/- sharded MUT-QUE-03. Keep the
   whole audit ledger in reverse Writer commit order. A valid Passed
   result starts a fresh failure count only for that target. The L1
   CheckSatisfied result is the sole current pass veto. Expiry does
   not erase attempt IDs or resurrect pre-Pass failures. -/
namespace Wvn.LiveAttempt
open AttemptLedger

def period (t : FailureSet.Target) : Ledger → Ledger
  | [] => []
  | r :: rs => if valid t r && r.passed then [] else r :: period t rs

def failures (t : FailureSet.Target) (rows : Ledger) :=
  (matching t false (period t rows)).length

theorem included : ∀ xs : Ledger, (period t xs).Sublist xs := by
  intro xs
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    simp only [period]
    split
    · exact List.nil_sublist _
    · exact .cons₂ _ ih

theorem keys (u : Unique xs) : Unique (period t xs) :=
  List.Nodup.sublist ((included xs).map _) u

theorem noPass (t : FailureSet.Target) (xs : Ledger) : pass t (period t xs) = false := by
  have empty : matching t true (period t xs) = [] := by
    induction xs with
    | nil => rfl
    | cons h xs ih =>
      rw [period]
      split
      · rfl
      · rename_i no
        unfold matching at *
        rw [List.filter_cons]
        simpa [no] using ih
  simp [pass,empty]

theorem restart (ok : valid t r = true) (p : r.passed = true) :
    failures t (r :: xs) = 0 := by simp [failures,period,ok,p,matching]

theorem different (skip : valid t r = false) :
    failures t (r :: xs) = failures t xs := by
  simp [failures,period,skip,matching]

theorem advance (ok : valid t r = true) (f : r.passed = false) :
    failures t (r :: xs) = failures t xs + 1 := by
  simp [failures,period,ok,f,matching]

def update (k : Option QueueAdmission.Key) (t : FailureSet.Target) (tip : Nat)
    (healthy reusable : Bool) (xs : Ledger) (r : Record) :=
  if primary r ∈ xs.map primary then (xs,false) else
  if fresh k t tip healthy reusable (period t xs) r then
    (r :: xs,guarded k t tip healthy reusable (r :: period t xs))
  else (xs,false)

theorem duplicate (hit : primary r ∈ xs.map primary) :
    update k t tip h c xs r = (xs,false) := by simp [update,hit]

theorem retained (u : Unique xs) :
    Unique (update k t tip h c xs r).1 ∧ xs.Sublist (update k t tip h c xs r).1 := by
  unfold update
  split
  · exact ⟨u,.refl _⟩
  · rename_i distinct
    split
    · exact ⟨List.nodup_cons.mpr ⟨distinct,u⟩,.cons _ (.refl _)⟩
    · exact ⟨u,.refl _⟩

theorem veto (f : r.passed = false) (eligible : ∃ e ∈ rows, CheckDecision.Eligible p s e) :
    update k t tip h (CheckDecision.satisfied p s rows) xs r = (xs,false) := by
  simp [update,CheckDecision.anyRow.mpr eligible,fresh,f]

theorem stale (old : k ≠ some t.entry ∨ tip ≠ t.baseRev ∨ valid t r = false) :
    update k t tip h c xs r = (xs,false) := by
  rcases old with e|e|e <;> simp [update,fresh,live,e]

theorem counted (liveNow : live k t tip = true)
    (ok : valid t r = true) (failed : r.passed = false) (newId : primary r ∉ xs.map primary) :
    update k t tip true false xs r =
      (r :: xs,decide (t.retries ≤ failures t xs)) := by
  have newKey : primary r ∉ (period t xs).map primary :=
    fun matchKey => newId (((included xs).map primary).subset matchKey)
  have no : pass t (r :: period t xs) = false := by
    simpa [period,failed] using noPass t (r :: xs)
  simp [update,fresh,newId,liveNow,ok,newKey,noPass,guarded,withoutReuse,no,
    failures,matching,failed,Nat.lt_succ_iff]

theorem fires (fire : (update k t tip b c xs r).2 = true) :
    primary r ∉ xs.map primary ∧ (deliver k t tip b c (period t xs) r).2 = true := by
  unfold update at fire
  split at fire
  · contradiction
  · rename_i differentKey
    unfold deliver
    split at fire
    · rename_i allowed
      exact ⟨differentKey,by simpa [allowed] using fire⟩
    · contradiction

theorem exactWave (unique : Unique xs)
    (fire : (update k t tip b c xs r).2 = true)
    (ordered : QueueDependencies.ready logs [] queue = true)
    (present : t.entry.change ∈ queue.map QueueDependencies.Entry.change) :
    ∃ changes, AttemptProof.emit k t tip b c (period t xs) r logs queue = some changes ∧
      (changes.map FailureProjection.Event.id).Nodup ∧
      ∀ x, x ∈ changes ↔ x.id ∈ queue.map QueueDependencies.Entry.change ∧
        Graph.Reach (QueueDependencies.dependency logs queue) x.id t.entry.change ∧
        x.repair = decide (x.id = t.entry.change) :=
  AttemptProof.atomic (keys unique) (fires fire).2 ordered present

/-- Stable admission, actual base and Check. Each subsequent delivery
    still needs to be a new valid failure and to find no usable Receipt
    at its own decision time. This is a progress premise. -/
structure Observation where
  report : Record
  sampled : CheckDecision.Snapshot
  receipts : List CheckDecision.Row

def Ready (t : FailureSet.Target) (p : CheckDecision.Policy) (xs : Ledger) :
    List Observation → Prop
  | [] => True
  | obs :: tail =>
    PassLifetime.aligned t p obs.sampled = true ∧
    (¬∃ e ∈ obs.receipts, CheckDecision.Eligible p obs.sampled e) ∧
    valid t obs.report = true ∧ obs.report.passed = false ∧
    primary obs.report ∉ xs.map primary ∧ Ready t p (obs.report :: xs) tail

def run (k : Option QueueAdmission.Key) (t : FailureSet.Target) (tip : Nat)
    (p : CheckDecision.Policy) (xs : Ledger) : List Observation → Bool
  | [] => false
  | obs :: tail =>
    let vetoNow := CheckDecision.satisfied p obs.sampled obs.receipts
    let (next,fire) := update k t tip true vetoNow xs obs.report
    if PassLifetime.aligned t p obs.sampled then fire || run k t tip p next tail
    else false

theorem progress (fixed : live k t tip = true)
    (reports : List Observation) (supply : Ready t p xs reports)
    (enough : t.retries < failures t xs + reports.length)
    (nonempty : 0 < reports.length) :
    run k t tip p xs reports = true := by
  induction reports generalizing xs with
  | nil => simp at nonempty
  | cons obs tail ih =>
    obtain ⟨eq,blocked,ok,failed,unique,next⟩ := supply
    have no : CheckDecision.satisfied p obs.sampled obs.receipts = false :=
      Bool.eq_false_iff.mpr (fun sat => blocked (CheckDecision.anyRow.mp sat))
    simp only [run,no,counted fixed ok failed unique,eq,if_true,Bool.or_eq_true,decide_eq_true_eq]
    by_cases now : t.retries ≤ failures t xs
    · exact .inl now
    · right
      simp only [List.length_cons] at enough
      apply ih next
      · rw [advance ok failed]
        omega
      · omega

open AttemptProof

theorem exampleAfterExpiry :
    let a := PassLifetime.passed
    let old := prior 8
    let x := prior 2
    let y := prior 3
    CheckDecision.satisfied policy PassLifetime.staleNow [receipt] = false ∧
    update current target 80 true false [a,old] old = ([a,old],false) ∧
    update current target 80 true true [a,old] x = ([a,old],false) ∧
    update current target 80 true false [a,old] x = ([x,a,old],false) ∧
    update current target 80 true false [x,a,old] y = ([y,x,a,old],true) := by decide

open PassLifetime

def route (key : Option QueueAdmission.Key) (t : FailureSet.Target) (tip : Nat) (healthy : Bool)
    (p : CheckDecision.Policy) (s : CheckDecision.Snapshot) (receipts : List CheckDecision.Row)
    (xs : Ledger) : Incoming → Ledger × Decision
  | .report r =>
    if aligned t p s then
      let (next,fire) := update key t tip healthy (CheckDecision.satisfied p s receipts) xs r
      (next,if fire then .evicted else if next = xs then .unchanged else .stored)
    else (xs,.unchanged)
  | _ => (xs,.recovery)

theorem neverCount :
    route k t tip b p s rows xs .infraError = (xs,.recovery) ∧
    route k t tip b p s rows xs .uncertain = (xs,.recovery) := ⟨rfl,rfl⟩

theorem exactEviction (fire : (route k t tip b p s rows xs (.report r)).2 = .evicted) :
    aligned t p s = true ∧ k = some t.entry ∧ tip = t.baseRev ∧ b = true ∧
    (∀ e ∈ rows, ¬CheckDecision.Eligible p s e) ∧ primary r ∉ xs.map primary ∧
    r.passed = false ∧ t.retries + 1 ≤ failures t (r :: xs) := by
  simp only [route] at fire
  split at fire
  · rename_i sameTarget
    have d : (update k t tip b (CheckDecision.satisfied p s rows) xs r).2 = true := by
      cases h : update k t tip b (CheckDecision.satisfied p s rows) xs r with
      | mk next flag =>
        cases flag
        · simp [h] at fire
          split at fire <;> contradiction
        · rfl
    obtain ⟨newId,ok⟩ := fires d
    obtain ⟨freshRow,entry,_,base,health,no,n,receiptVeto⟩ := evicts.mp ok
    have bad : r.passed = false := by
      have validRow : valid t r = true := by
        simp only [AttemptLedger.fresh,Bool.and_eq_true] at freshRow
        exact freshRow.1.1.2
      cases h : r.passed with
      | false => rfl
      | true => simp [pass,matching,validRow,h] at no
    refine ⟨sameTarget,entry,base,health,?_,newId,bad,?_⟩
    · exact fun e hit yes =>
        Bool.false_ne_true (receiptVeto.symm.trans (CheckDecision.anyRow.mpr ⟨e,hit,yes⟩))
    · simpa [failures,period,bad] using n
  · contradiction

def signed (verify : WireSettlement.Verify) (issued : WireSettlement.Origin)
    (d : Symbols) (q : WireSettlement.Binding) (wire : ByteArray)
    (key : Option QueueAdmission.Key) (t : FailureSet.Target) (tip : Nat)
    (baseOK reusable : Bool) (xs : Ledger) :=
  if WireSettlement.eligible verify q wire &&
      (WireSettlement.signed wire).any (fun row => decide (row.1.origin = issued)) then
    update key t tip baseOK reusable xs ⟨project d q,false⟩
  else (xs,false)

theorem signedEffect (changed : signed v o d q w k t tip b c xs ≠ (xs,false)) :
    WireSettlement.eligible v q w = true ∧
    (∃ r raw sig, WireSettlement.signed w = some (r,raw,sig) ∧ r.origin = o ∧
      r.binding = some q ∧ WireSettlement.Bound o q ∧ q.valid = true ∧ 0 < r.exitCode) ∧
    project d q = FailureSet.bind t q.attempt ∧ k = some t.entry ∧ tip = t.baseRev ∧
    b = true ∧ c = false ∧ primary ⟨project d q,false⟩ ∉ xs.map primary := by
  have locked : ingestSigned v o d q w k t tip b c (period t xs) ≠ (period t xs,false) := by
    unfold signed update at changed
    unfold ingestSigned deliver
    split
    · simp_all only [if_true]
      split
      · simp
      · simp_all
    · simp_all
  obtain ⟨a,r,h,e,base,ok,_,no⟩ := AttemptProof.signedEffect locked
  refine ⟨a,r,h,e,base,ok,no,?_⟩
  intro hit
  apply changed
  simp [signed,duplicate hit]

def events (k : Option QueueAdmission.Key) (t : FailureSet.Target) (tip : Nat)
    (b c : Bool) (xs : Ledger) (r : Record) (owners : List QueueDependencies.Owner)
    (queue : List QueueDependencies.Entry) :=
  if (update k t tip b c xs r).2 then AttemptProof.emit k t tip b c (period t xs) r owners queue
  else some []

theorem quiet (no : (update k t tip b c xs r).2 = false) :
    events k t tip b c xs r logs queue = some [] := by simp [events,no]

theorem projected (unique : Unique xs) (fire : (update k t tip b c xs r).2 = true)
    (ordered : QueueDependencies.ready logs [] queue = true)
    (present : t.entry.change ∈ queue.map QueueDependencies.Entry.change) :
    ∃ changes, events k t tip b c xs r logs queue = some changes ∧
      (changes.map FailureProjection.Event.id).Nodup ∧
      ∀ x, x ∈ changes ↔ x.id ∈ queue.map QueueDependencies.Entry.change ∧
        Graph.Reach (QueueDependencies.dependency logs queue) x.id t.entry.change ∧
        x.repair = decide (x.id = t.entry.change) := by
  simpa only [events,fire,if_true] using exactWave unique fire ordered present

#print axioms included
#print axioms keys
#print axioms noPass
#print axioms restart
#print axioms different
#print axioms advance
#print axioms duplicate
#print axioms retained
#print axioms veto
#print axioms stale
#print axioms counted
#print axioms fires
#print axioms exactWave
#print axioms progress
#print axioms exampleAfterExpiry
#print axioms neverCount
#print axioms exactEviction
#print axioms signedEffect
#print axioms quiet
#print axioms projected
end Wvn.LiveAttempt
