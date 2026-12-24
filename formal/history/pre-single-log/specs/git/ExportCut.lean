import ClaimReplay
/- §§3.3 and 9. Pointwise Git export and rollback over arbitrary Branch
   tips. The LFS object key, exact size and file mode are projections of
   verified data. The pointer codec and actual content check are external. -/
namespace Wvn.ExportCut

inductive Profile where
  | inlineFile | lfs | skip
  deriving DecidableEq

structure Blob where
  id : Nat
  size : Nat
  executable : Bool
  deriving DecidableEq

inductive Object where
  | inlineFile (file : Blob)
  | pointer (id size : Nat) (executable : Bool)

abbrev Tree := Nat → Option Blob
abbrev LFS := Nat → Option Blob

def admissible (action : Profile) (b : Blob) :=
  b.size ≤ 50 * 1024 * 1024 ∨ action = .lfs ∨ action = .skip

def project (action : Profile) (b : Blob) : Option Object :=
  match action with
  | .inlineFile => some (.inlineFile b)
  | .lfs => some (.pointer b.id b.size b.executable)
  | .skip => none

def recover (store : LFS) (dir : Option Blob) : Option Object → Option Blob
  | none => dir
  | some (.inlineFile b) => some b
  | some (.pointer id size mode) =>
    (store id).bind (fun b => if b.id = id ∧ b.size = size then some {b with executable := mode}
                             else none)

theorem boundary (id : Nat) (mode : Bool) :
    admissible .inlineFile ⟨id,52428800,mode⟩ ∧ ¬admissible .inlineFile ⟨id,52428801,mode⟩ ∧
    admissible .lfs ⟨id,52428801,mode⟩ ∧ admissible .skip ⟨id,52428801,mode⟩ := by
  simp [admissible]

theorem oversized {action : Profile} {b : Blob} (ok : admissible action b)
    (over : b.size > 52428800) : action = .lfs ∨ action = .skip :=
  ok.resolve_left (Nat.not_le_of_lt over)

theorem lfsRoundTrip (store : LFS) (b : Blob) (dir : Option Blob) :
    recover store dir (project .lfs b) = some b ↔
      ∃ stored, store b.id = some stored ∧ stored.id = b.id ∧ stored.size = b.size := by
  cases b with
  | mk id size mode =>
    cases h : store id with
    | none => simp [recover,project,h]
    | some x =>
      cases x
      simp [recover,project,h]

theorem skipped (b : Blob) (store : LFS) (dir : Option Blob) :
    recover store dir (project .skip b) = some b ↔ dir = some b := Iff.rfl

def complete (s : Tree) (profile : Nat → Profile) (store : LFS) (dir : Tree) :=
  ∀ p, recover store (dir p) ((s p).bind (project (profile p))) = s p

theorem required (s : Tree) (profile : Nat → Profile) (store : LFS) (dir : Tree) :
    complete s profile store dir ↔
    (∀ p, s p = none → dir p = none) ∧
    (∀ p b, s p = some b → profile p = .skip → dir p = some b) ∧
    (∀ p b, s p = some b → profile p = .lfs →
      ∃ x, store b.id = some x ∧ x.id = b.id ∧ x.size = b.size) := by
  constructor
  · intro ok
    constructor
    · intro p absent
      simpa [absent,recover] using ok p
    · constructor
      · intro p b file mode
        simpa [file,mode,skipped] using ok p
      · intro p b file mode
        simpa [file,mode,lfsRoundTrip] using ok p
  · rintro ⟨absent,side,stored⟩ p
    cases file : s p with
    | none => exact absent _ file
    | some b =>
      rw [Option.bind_some]
      cases mode : profile p with
      | inlineFile => rfl
      | skip => exact side _ _ file mode
      | lfs => exact (lfsRoundTrip _ _ _).mpr (stored _ _ file mode)

structure RollbackCut where
  branches : Nat → Prop
  exported : Nat → Prop
  content : Nat → Prop
  expected : Nat → Prop
  journal : Prop
  claims : Prop
  crossRepo : Prop
  acknowledged : Prop
  nativeFrozen : Prop
  gitFrozen : Prop

def releasable (cut : RollbackCut) :=
  cut.nativeFrozen ∧ cut.gitFrozen ∧ cut.journal ∧ cut.claims ∧
  (cut.crossRepo → cut.acknowledged) ∧
  ∀ b, cut.branches b → cut.exported b ∧ cut.content b ∧ cut.expected b

theorem failClosed (c : RollbackCut) (reason :
    (c.crossRepo ∧ ¬c.acknowledged) ∨ (∃ b, c.branches b ∧ ¬c.content b) ∨
    ¬c.nativeFrozen ∨ ¬c.gitFrozen ∨ ¬c.journal ∨ ¬c.claims) : ¬releasable c := by
  rintro ⟨a,b,d,e,f,g⟩
  rcases reason with ⟨x,y⟩ | ⟨branch,x,y⟩ | h | h | h | h
  · exact y (f x)
  · exact y (g branch x).2.1
  · exact h a
  · exact h b
  · exact h d
  · exact h e

theorem mainOnly :
    ∃ c : RollbackCut, c.nativeFrozen ∧ c.gitFrozen ∧ c.journal ∧ c.claims ∧
      c.expected 0 ∧ c.exported 0 ∧ c.content 0 ∧ ¬releasable c := by
  let c : RollbackCut := ⟨fun _ => True,fun _ => True,(· = 0),fun _ => True,
    True,True,False,False,True,True⟩
  exact ⟨c,trivial,trivial,trivial,trivial,trivial,trivial,rfl,
    failClosed c (.inr (.inl ⟨1,trivial,by decide⟩))⟩

#print axioms boundary
#print axioms oversized
#print axioms lfsRoundTrip
#print axioms skipped
#print axioms required
#print axioms failClosed
#print axioms mainOnly
end Wvn.ExportCut
