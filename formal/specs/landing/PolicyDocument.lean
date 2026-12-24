import PolicySource

/- PS-WIRE-POL-02. The syntax front end supplies a complete typed TOML
   document. Integer, Boolean, table and array nodes remain distinct.
   Digest literals arrive as [algorithm, bytes]. Resolve selectors and
   aliases here, before comparing to the two authenticated wire records. -/
namespace Wvn.PolicyDocument
open WireCbor (Data)
open PolicyConfiguration (lookup str)
open SequenceWire (Digest)
open RecordEquality (same)
open EntryMerkle (Hash)
open PolicySource (checks branches)

abbrev Map := List (Data × Data)
abbrev OpenSpec := Digest → Option ByteArray

def role : Data → Option Data
  | .text "GlobalAdmin" => some (.nat 0)
  | .text "RepoAdmin" => some (.nat 1)
  | .text "Lead" => some (.nat 2)
  | .text "HumanReviewer" => some (.nat 3)
  | .text "PolicyOwner" => some (.nat 4)
  | .text "ReleaseOwner" => some (.nat 5)
  | .nat x => if x ≤ 5 then some (.nat x) else none
  | _ => none

def binary (lo hi : String) : Data → Option Data
  | .text n => if n = lo then some (.nat 0) else if n = hi then some (.nat 1) else none
  | .nat x => if x ≤ 1 then some (.nat x) else none
  | _ => none

def normalize (name : String) (value : Data) : Option Data := do
  match name with
  | "policy_owners" | "approver_roles" =>
    let .array xs := value | none
    return .array (← xs.mapM role)
  | "assurance" => binary "guided" "protected" value
  | "lock_format" => binary "cargo" "bun" value
  | "on_release_check_failure" => binary "alert_only" "auto_revert" value
  | _ => return value

def equal (field : String) (v : Data) (want : Option Data) :=
  (normalize field v).any fun x => want.any (same 32 x)

def named (fields : List String) (row : List Data) (k : String) (v : Data) :=
  decide (k ∈ fields) && equal k v row[fields.idxOf k]?

def each (rows : Map) (test : String → Data → Bool) :=
  rows.all fun (k,v) => (str k).any fun name => test name v

def either (m : Map) (x y : String) :=
  (lookup m x).isNone || (lookup m y).isNone

def canonical : String → String
  | "approval_carry_forward" => "carry_forward"
  | "command" => "command_argv"
  | "drivers" => "driver_paths"
  | k => k

def selected (m : Map) (name : String) : Option (List Data) := do
  let .array xs ← lookup m name | none
  return xs

def opened (h : Hash) (fetch : OpenSpec) (name : String) (policy : List Data) :
    Option (List Data) := do
  let d ← Digest.read (← policy[0]?)
  let raw ← fetch d
  guard (MemberInput.identify h d.alg 11 raw = some d)
  let .array xs ← RecordCbor.decode raw | none
  guard (xs[1]?.bind str = some name ∧ SignedRecords.spec (.array xs) = true)
  return xs

-- The front end retains the distinction between a bare digest and
-- a typed table that additionally binds the executable bit.
def driverMatch (actual : Map) (path : String) (want : Data) :=
  match lookup actual path, want with
  | some (.array [d,.flag on]), .array [k,.flag expected] =>
    same 32 d k && on == expected
  | some (.array [d,.flag on]), .array [k,.null] => same 32 d k && on
  | _,_ => false

theorem bareDriver (known : lookup m p = some (.array [d,.flag on])) :
    driverMatch m p (.array [k,.null]) = true ↔ same 32 d k = true ∧ on = true := by
  simp [driverMatch,known]

theorem tableDriver (known : lookup m p = some (.array [d,.flag on])) :
    driverMatch m p (.array [k,.flag bit]) = true ↔ same 32 d k = true ∧ on = bit := by
  simp [driverMatch,known]

#print axioms bareDriver
#print axioms tableDriver

def paths (ds : List Data) (v : Data) : Bool :=
  match ds[7]?,v with
  | some (Data.map ms), .array xs =>
    ((ms.map Prod.fst).mapM str).any fun names =>
    (xs.mapM str).any fun fs =>
      decide (fs.Nodup ∧ names.length = fs.length) && names.all (fun n => decide (n ∈ fs))
  | some (Data.map ms), .map entries =>
    ms.length == entries.length && each entries (driverMatch ms)
  | _,_ => false

def fields : List (String × Nat) :=
  [("command_argv",2),("strict_inputs",3),("is_diff_relative",4),
   ("git_bundle_base",5),("idempotent_hermetic_dup_safe",6),
   ("scope_rules",8),("min_discovered_tests",9),("flake_retries",10)]

def checkField (h : Hash) (fetch : OpenSpec) (id : String)
    (policy : List Data) (k : String) (v : Data) :=
  let key := canonical k
  if key ∈ checks then named checks policy key v
  else (opened h fetch id policy).any fun spec =>
    if key = "driver_paths" then paths spec v
    else (fields.lookup key).any fun n =>
      equal key v spec[n]?

def regen := ["tier","check_id","allowed_paths","lock_format"]
def track := ["source_branches","build_check_id","release_checks","on_release_check_failure"]
def globals := ["policy_owners","min_break_glass_owners","slot_preserve_caches","slot_local_projections"]

def kindField (h : Hash) (fetch : OpenSpec) (id : String) (xs : List Data) (k : String) (v : Data) :
    Nat → Bool
  | 5 => checkField h fetch id xs k v
  | 6 => named regen xs k v
  | 7 => named branches xs (canonical k) v
  | 8 => named track xs k v
  | _ => false

def entry (h : Hash) (fetch : OpenSpec) (col : Nat) (m : Map) (id : String) : Data → Bool
  | .map declared =>
    (selected m id).any fun xs =>
      either declared "carry_forward" "approval_carry_forward" &&
      either declared "command" "command_argv" && either declared "drivers" "driver_paths" &&
      each declared (fun k v => kindField h fetch id xs k v col)
  | _ => false

def table (h : Hash) (fetch : OpenSpec) (compiled : List Data) (n : Nat) (v : Data) :=
  match compiled[n]?,v with
  | some (Data.map m),.map rows => each rows (entry h fetch n m)
  | _,_ => false

def record (names : List String) (a b : String) : Data → Option Data
  | .map m => do
    guard (each m fun k _ => decide (k = "mode" ∨ k ∈ names))
    let ids ← names.mapM (lookup m)
    let mode ← binary a b ((lookup m "mode").getD (.nat 0))
    return .array (ids ++ [mode])
  | _ => none

def collection (names : List String) (lo hi : String) (v : Data) (expected : Option Data) :=
  match v with
  | .array rows => (rows.mapM (record names lo hi)).any fun xs => expected.any (same 32 (.array xs))
  | _ => false

def mainField (compiled : List Data) (k : String) (v : Data) : Bool :=
  match compiled[7]? with
  | some (Data.map m) => (selected m "main").any fun xs => named branches xs (canonical k) v
  | _ => false

def top (h : Hash) (fetch : OpenSpec) (compiled : List Data) (k : String) (v : Data) :=
  match k with
  | "checks" => table h fetch compiled 5 v
  | "regenerators" => table h fetch compiled 6 v
  | "branches" => table h fetch compiled 7 v
  | "releases" | "release_tracks" => table h fetch compiled 8 v
  | "consumers" =>
    collection ["downstream_repo","downstream_branch","check_ids"] "required" "advisory" v compiled[9]?
  | "export_rules" => collection ["glob"] "lfs" "skip" v compiled[10]?
  | key =>
    if key ∈ globals then equal key v compiled[globals.idxOf key + 1]?
    else mainField compiled key v

-- Check omissions as well as declarations. Supplied keys are already
-- checked by top, including their spelling, aliases, types and bounds.
def has (m : Map) (k : String) :=
  m.any fun (name,_) => (str name).any (fun key => canonical key == k)

def fallback (m : Map) (k : String) (v : Data) (want : Option Data) :=
  has m k || want.any (same 32 v)

def defaults (m : Map) (xs : List Data) (pairs : List (String × Nat × Data)) :=
  pairs.all fun (k,i,v) => fallback m k v xs[i]?

def checkDefaults (m : Map) (p ds : List Data) :=
  let strict := (lookup m "strict_inputs").getD (.flag false)
  defaults m ds [("strict_inputs",3,.flag false),("is_diff_relative",4,.flag false),
    ("git_bundle_base",5,.flag false),("idempotent_hermetic_dup_safe",6,strict),
    ("driver_paths",7,.map []),("scope_rules",8,.array []),("flake_retries",10,.nat 0)] &&
  (has m "check_spec_digest" ||
    (((lookup m "drivers").or (lookup m "driver_paths")).all (fun v =>
      match v with | .array xs => xs.isEmpty | _ => true) &&
     ds[9]?.any (fun tests => same 32 tests .null || p[6]?.any (same 32 tests))))

def specRequired (m : Map) :=
  !has m "check_spec_digest" || ["command_argv","driver_paths","strict_inputs",
    "is_diff_relative","git_bundle_base","idempotent_hermetic_dup_safe","scope_rules",
    "flake_retries"].any (has m)

def completeCheck (h : Hash) (fetch : OpenSpec) (k : String) (p : List Data) (m : Map) :=
  has m "approved_env_fingerprints" && (has m "check_spec_digest" || has m "command_argv") &&
  defaults m p [("platform",1,.text "linux"),("assurance",2,.nat 1),
    ("variants",3,.array [.text "default"]),("max_age_ms",5,.null),
    ("min_discovered_tests",6,.null)] &&
  (!specRequired m || (opened h fetch k p).any (checkDefaults m p))

def branchDefaults (m : Map) (xs : List Data) :=
  either m "carry_forward" "approval_carry_forward" &&
  defaults m xs [("auto_enqueue",0,.flag false),("auto_land",1,.flag false),
    ("max_batch_size",2,.nat 8),("max_parallel_lanes",3,.nat 4),
    ("assurance",4,.nat 1),("approver_roles",5,.array [.nat 0,.nat 1,.nat 2]),
    ("require_human_sponsor",6,.flag false),("independent_sponsor_approval",7,.flag false),
    ("ready_checks",8,.array []),("landing_checks",9,.array []),("carry_forward",10,.array [])]

def shorthand (doc : Map) := doc.filter fun (k,_) =>
  (str k).any fun name => decide (canonical name ∈ branches)

def completeBranch (doc : Map) (name : String) (row : List Data) (opt : Option Data) :=
  let extra := if name = "main" then shorthand doc else []
  let check := fun m => each extra (fun k _ => !has m (canonical k)) &&
    branchDefaults (extra ++ m) row
  match opt with
  | some (.map m) => check m
  | none => name == "main" && (!extra.isEmpty || match lookup doc "branches" with
     | none | some (.map []) => true
     | _ => false) && check []
  | _ => false

def tableComplete (h : Hash) (fetch : OpenSpec) (doc : Map) (n : Nat)
    (setting : Option Data) (actual : Option Data) :=
  let rows := match setting with | some (.map m) => m | _ => []
  match actual with
  | some (.map compiled) => each compiled fun k v =>
    match v, lookup rows k with
    | .array xs,opt =>
      if n = 7 then completeBranch doc k xs opt
      else match opt with
      | some (.map m) =>
        match n with
        | 5 => completeCheck h fetch k xs m
        | 6 => has m "tier" && has m "check_id" && has m "allowed_paths" &&
            fallback m "lock_format" .null xs[3]?
        | 8 => has m "source_branches" && has m "build_check_id" &&
            defaults m xs [("release_checks",2,.array []),("on_release_check_failure",3,.nat 0)]
        | _ => false
      | _ => false
    | _,_ => false
  | _ => false

def complete (h : Hash) (fetch : OpenSpec) (xs : List Data) (m : Map) :=
  either m "releases" "release_tracks" &&
  defaults m xs [("policy_owners",1,.array [.nat 0]),("min_break_glass_owners",2,.nat 1),
    ("slot_preserve_caches",3,.array []),("slot_local_projections",4,.array []),
    ("consumers",9,.array []),("export_rules",10,.array [])] &&
  tableComplete h fetch m 5 (lookup m "checks") xs[5]? &&
  tableComplete h fetch m 6 (lookup m "regenerators") xs[6]? &&
  tableComplete h fetch m 7 (lookup m "branches") xs[7]? &&
  tableComplete h fetch m 8 ((lookup m "releases").or (lookup m "release_tracks")) xs[8]?

def agrees (h : Hash) (fetch : OpenSpec) (raw : ByteArray) (doc : Data) :=
  (PolicyConfiguration.read raw).any fun cfg =>
    PolicyConfiguration.linked cfg && match RecordCbor.decode raw,doc with
    | some (.array xs),.map declared =>
      either declared "carry_forward" "approval_carry_forward" &&
      complete h fetch xs declared && each declared (top h fetch xs)
    | _,_ => false
theorem every (ok : each m test = true) (mem : (Data.text k,v) ∈ m) : test k v = true := by
  simpa [str] using List.all_eq_true.mp ok _ mem

theorem exact (ok : equal k v desired = true) :
    ∃ a, normalize k v = some a ∧ desired = some a := by
  simp only [equal, Option.any_eq_true] at ok
  obtain ⟨a,used,b,recorded,yes⟩ := ok
  exact ⟨_,used,recorded.trans (congrArg some (RecordEquality.equal yes).symm)⟩

theorem checked (ok : agrees h fetch raw (.map m) = true)
    (bytes : RecordCbor.decode raw = some (.array xs)) (declared : (Data.text k,v) ∈ m) :
    top h fetch xs k v = true := by
  simp only [agrees,bytes,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨_,_,_,_,all⟩ := ok
  exact every all declared

variable {id : String}

theorem tableFields (ok : table h fetch xs n (.map rows) = true)
    (position : xs[n]? = some (.map m)) (present : (Data.text id,Data.map settings) ∈ rows) :
    ∃ vs, selected m id = some vs ∧ ∀ k v, (Data.text k,v) ∈ settings →
      kindField h fetch id vs k v n = true := by
  simp only [table,position] at ok
  have item := every ok present
  simp only [entry,Option.any_eq_true,Bool.and_eq_true] at item
  obtain ⟨vs,source,_,all⟩ := item
  exact ⟨_,source,fun _ _ m => every all m⟩

theorem names {fields : List String} (yes : named fields xs k v = true) :
    k ∈ fields ∧ ∃ a, normalize k v = some a ∧ xs[fields.idxOf k]? = some a := by
  obtain ⟨name,match'⟩ := Bool.and_eq_true_iff.mp yes
  exact ⟨of_decide_eq_true name,exact match'⟩

theorem resolution (hit : opened h fetch id policy = some spec) :
    ∃ key d bs, policy[0]? = some key ∧ Digest.read key = some d ∧ fetch d = some bs ∧
      MemberInput.identify h d.alg 11 bs = some d ∧ RecordCbor.decode bs = some (.array spec) ∧
      spec[1]?.bind str = some id := by
  simp [opened,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,key,_,parsed,_,bytes,good,_,read,row⟩ := hit
  split at row
  · simp [Option.bind_eq_some_iff] at row
    obtain ⟨name,rfl⟩ := row
    obtain ⟨field,pos,val,_⟩ := name
    exact ⟨_,_,_,key,parsed,bytes,good,read,by simp [pos,val]⟩
  · contradiction

theorem specification (yes : checkField h fetch id xs k v = true)
    (special : canonical k ∉ checks) (notDriver : canonical k ≠ "driver_paths") :
    ∃ spec idx, opened h fetch id xs = some spec ∧ fields.lookup (canonical k) = some idx ∧
      equal (canonical k) v spec[idx]? = true := by
  simp only [checkField,special,if_false,notDriver,Option.any_eq_true] at yes
  obtain ⟨spec,used,i,idx,ok⟩ := yes
  exact ⟨_,_,used,idx,ok⟩

theorem missingCheck (ok : tableComplete h fetch doc 5 (some (.map given))
    (some (.map compiled)) = true) (m : (Data.text id,Data.array p) ∈ compiled) :
    ∃ row, lookup given id = some (.map row) ∧ completeCheck h fetch id p row = true := by
  simp only [tableComplete] at ok
  have item := every ok m
  cases h' : lookup given id with
  | none => simp [h'] at item
  | some value =>
    cases value <;> simp [h'] at item
    exact ⟨_,rfl,item⟩

theorem declares (ok : completeCheck h fetch id p m = true) :
    has m "approved_env_fingerprints" = true ∧
    (has m "check_spec_digest" = true ∨ has m "command_argv" = true) := by
  simpa only [Bool.and_eq_true,Bool.or_eq_true] using
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

theorem priorOpening (ok : completeCheck h fetch id p m = true) (needed : specRequired m = true) :
    ∃ ds, opened h fetch id p = some ds ∧ checkDefaults m p ds = true := by
  simpa [needed,Option.any_eq_true] using (Bool.and_eq_true_iff.mp ok).2

theorem omitted (ok : defaults m xs pairs = true) (included : (k,i,v) ∈ pairs)
    (absent : has m k = false) : xs[i]? = some v := by
  have item := List.all_eq_true.mp ok _ included
  simp [fallback,absent,Option.any_eq_true] at item
  obtain ⟨a,pos,hit⟩ := item
  exact pos.trans (congrArg some (RecordEquality.equal hit).symm)

#print axioms every
#print axioms exact
#print axioms checked
#print axioms tableFields
#print axioms names
#print axioms resolution
#print axioms specification
#print axioms missingCheck
#print axioms declares
#print axioms priorOpening
#print axioms omitted

end Wvn.PolicyDocument
