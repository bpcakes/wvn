import TextLines
/- PS-MUT-LAND-01. Use bytes for both sides of the comparison. A fence
   includes its opening and closing lines. An unterminated fence runs
   to EOF. Outside fences, include macros protect the entire line. -/
namespace Wvn.MarkdownGuard
open TextLines (Raw lines unicode)

structure Fence where
  ch : UInt8
  length : Nat

def trim (line : Raw) : Raw := line.dropWhile (fun c => c == 32 || c == 9)

def marker (line : Raw) : Option Fence := do
  let body := trim line
  let ch ← body.head?
  guard (ch = 96 ∨ ch = 126)
  let n := (body.takeWhile (· == ch)).length
  guard (3 ≤ n)
  return ⟨ch,n⟩

def closes (f : Fence) (line : Raw) :=
  let body := trim line
  let run := body.takeWhile (· == f.ch)
  decide (f.length ≤ run.length) &&
    (body.drop run.length).all (fun c => [9,10,13,32].contains c)

theorem opened (hit : marker line = some f) :
    (f.ch = 96 ∨ f.ch = 126) ∧ 3 ≤ f.length ∧
    f.length = ((trim line).takeWhile (· == f.ch)).length := by
  simp [marker,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨c,_,ch,run,rfl⟩ := hit
  by_cases eq : c = 96
  · exact ⟨.inl eq,run,rfl⟩
  · exact ⟨.inr (ch eq),run,rfl⟩

theorem longEnough (hit : closes f line = true) :
    f.length ≤ ((trim line).takeWhile (· == f.ch)).length ∧
    ∀ c ∈ (trim line).drop ((trim line).takeWhile (· == f.ch)).length, c ∈ [9,10,13,32] := by
  simpa [closes,List.all_eq_true] using hit

def includes : Raw → Bool
  | [] => false
  | b::bs =>
    if b == 105 && ("nclude_str!".toUTF8.toList.isPrefixOf bs ||
        "nclude_bytes!".toUTF8.toList.isPrefixOf bs) then true
    else includes bs

def scan : List Raw → Option Fence → List Raw → List Raw → List Raw
  | [], none, _, out => out.reverse
  | [], some _, cur, out => (cur.reverse.flatten :: out).reverse
  | line::ls, none, _, out =>
    match marker line with
    | some start => scan ls (some start) [line] out
    | none => scan ls none [] (if includes line then line::out else out)
  | line::ls, some start, cur, out =>
    if closes start line then
      scan ls none [] ((line::cur).reverse.flatten::out)
    else scan ls (some start) (line::cur) out

def blocks (raw : Raw) := scan (lines unicode raw) none [] []

def allowed (driver : Bool) (p : List String) (a b : Raw) :=
  !driver && ProseGuard.permitted p && decide (blocks a = blocks b)

theorem unchanged (h : allowed d p a b = true) :
    d = false ∧ ProseGuard.permitted p = true ∧ blocks a = blocks b := by
  simpa [allowed,and_assoc] using h

theorem testSuffix (h : allowed d p a b = true) (last : p.getLast? = some n) :
    (UnicodePath.fold n).endsWith ".test.md" = false := by
  exact (ProseGuard.basename (unchanged h).2.1 last).2.1

theorem forbidden (h : allowed d p a b = true) (mem : n ∈ p) :
    ProseGuard.restricted n = false := by
  have yes := (Bool.and_eq_true_iff.mp (unchanged h).2.1).2
  simp only [Bool.not_eq_true',List.any_eq_false] at yes
  exact Bool.eq_false_iff.mpr (yes _ mem)

theorem macroLine (line : Raw) (plain : marker line = none) (inc : includes line = true) :
    scan (line::ls) none [] out = scan ls none [] (line::out) := by
  simp [scan,plain,inc]

theorem closing (line : Raw) (stop : closes start line = true) :
    scan (line::ls) (some start) cur out =
    scan ls none [] ((cur.reverse.flatten ++ line)::out) := by
  simp [scan,stop]

theorem stillOpen (line : Raw) (no : closes start line = false) :
    scan (line::ls) (some start) cur out =
    scan ls (some start) (line::cur) out := by
  simp [scan,no]

theorem throughEnd (line : Raw) (op : marker line = some start) :
    scan [line] none [] [] = [line] := by simp [scan,op]

theorem fenced (line last : Raw) (op : marker line = some start)
    (stop : closes start last = true) :
    scan [line,last] none [] [] = [line ++ last] := by simp [scan,op,stop]

#print axioms opened
#print axioms longEnough
#print axioms unchanged
#print axioms testSuffix
#print axioms forbidden
#print axioms macroLine
#print axioms closing
#print axioms stillOpen
#print axioms throughEnd
#print axioms fenced

end Wvn.MarkdownGuard
