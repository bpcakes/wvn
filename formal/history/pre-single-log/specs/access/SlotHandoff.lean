import Watch
/- sharded MUT-SLOT-01/02. A fresh directory removes aliases through old
   descriptors. An unconfirmed survivor requires PerUid, a distinct
   fresh UID and positive isolation. SlotAudit tracks that UID and
   the durable retirement of the old one across restarts. -/
namespace Wvn.SlotHandoff
open Watch

structure Cut where
  perUid : Bool
  restricted : Bool
  empty : Bool
  freshDir : Bool
  sameUid : Bool
  isolated : Bool
  current : Bool
  retained : Bool
  rotated : Bool
  fullScan : Bool
  matchesTree : Bool
  deriving DecidableEq

def valid (s : Cut) := (!s.restricted || s.perUid) && s.current && s.retained &&
    s.rotated && s.fullScan && s.matchesTree

def directories (s : Cut) := valid s && (s.empty || s.freshDir)

def separated (s : Cut) := s.empty || (s.perUid && s.freshDir && !s.sameUid && s.isolated)

def issue (s : Cut) := valid s && separated s

def potential (s : Cut) := !s.empty && (!s.perUid || !s.freshDir || s.sameUid || !s.isolated)

theorem risk (s : Cut) : separated s = true ↔ potential s = false := by
  simp [separated,potential]
  cases s.perUid <;> cases s.empty <;> cases s.freshDir <;> cases s.sameUid <;> simp

theorem isolatedLease (ok : issue s = true) :
    directories s = true ∧ potential s = false ∧ (s.restricted = true → s.perUid = true) ∧
    s.current = true ∧ s.retained = true ∧ s.rotated = true ∧
    s.fullScan = true ∧ s.matchesTree = true := by
  have ⟨good,sep⟩ := Bool.and_eq_true _ _ |>.mp ok
  have may := (risk s).mp sep
  simp [directories,good,may]
  simp [valid] at good
  simp [separated] at sep
  exact ⟨sep.imp_right (fun h => h.1.1.2),fun r =>
    good.1.1.1.1.1.resolve_left (by simp [r]),good.1.1.1.1.2,good.1.1.1.2,
    good.1.1.2,good.1.2,good.2⟩

def unknown : Cut := ⟨true,true,false,true,true,false,true,true,true,true,true⟩

theorem needsFence : directories unknown = true ∧ potential unknown = true ∧
    issue unknown = false ∧ issue {unknown with isolated := true} = false ∧
    issue {unknown with sameUid := false} = false ∧
    issue {unknown with sameUid := false,isolated := true} = true := by decide

theorem oldIdentity (unknownExit : s.empty = false) (same : s.sameUid = true) :
    issue s = false := by simp [issue,separated,unknownExit,same]

theorem freshPrincipal (unknownExit : s.empty = false) (ok : issue s = true) :
    s.perUid = true ∧ s.freshDir = true ∧ s.sameUid = false ∧ s.isolated = true := by
  simpa [separated,unknownExit,and_assoc] using (Bool.and_eq_true_iff.mp ok).2

def visit (op : Op) (x : Seen) (permitted profile excluded : Bool) :=
  let keep := permitted && profile && !excluded
  [decide (walk op x),keep,keep && decide (hashes op x),decide (op = .submit ∨ op = .checkpoint)]

theorem untracked (excluded : Bool) :
    visit op x false profile excluded =
      [decide (walk op x),false,false,decide (op = .submit ∨ op = .checkpoint)] := by
  simp [visit]

#print axioms risk
#print axioms isolatedLease
#print axioms needsFence
#print axioms oldIdentity
#print axioms freshPrincipal
#print axioms untracked
end Wvn.SlotHandoff
