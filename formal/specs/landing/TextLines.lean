import ProseGuard
/- PS-MUT-LAND-01. Line edits retain exactly LF. The prose scanner also
   retains CRLF as one delimiter, the remaining splitlines delimiters,
   NEL, LS and PS. Match multibyte delimiters only in their literal UTF-8
   encodings. Unrecognized bytes survive without any transcoding. -/
namespace Wvn.TextLines

abbrev Raw := List UInt8
abbrev Eol := Raw → UInt8 → Raw → Bool

def lf : Eol := fun _ c _ => c == 10

def unicode : Eol := fun before c rest =>
  [10,11,12,28,29,30].contains c || (c == 13 && rest.head? != some 10) ||
  (c == 133 && before.head? == some 194) ||
  ((c == 168 || c == 169) && [128,226].isPrefixOf before)

def split (e : Eol) : Raw → Raw → List Raw → List Raw
  | [], [], acc => acc.reverse
  | [], line, acc => (line.reverse :: acc).reverse
  | b::bs, line, acc =>
    if e line b bs then split e bs [] ((b::line).reverse :: acc)
    else split e bs (b::line) acc

def lines (e : Eol) (xs : Raw) := split e xs [] []

theorem invariant (e : Eol) (xs scratch : Raw) (acc : List Raw) :
    (split e xs scratch acc).flatten = acc.reverse.flatten ++ scratch.reverse ++ xs := by
  induction xs generalizing scratch acc with
  | nil => cases scratch <;> simp [split]
  | cons c cs ih => simp only [split]; split <;> simp [ih,List.append_assoc]

theorem lineCount (e : Eol) (xs scratch : Raw) (acc : List Raw) :
    (split e xs scratch acc).length ≤ acc.length + scratch.length + xs.length := by
  induction xs generalizing scratch acc with
  | nil => cases scratch <;> simp [split] <;> omega
  | cons c cs ih =>
    simp only [split,List.length_cons]
    split
    · have h := ih [] (List.reverse (c :: scratch) :: acc)
      simp only [List.length_cons,List.length_nil] at h
      omega
    · have h := ih (c::scratch) acc
      simp only [List.length_cons] at h
      omega

theorem bounded (raw : Raw) (e : Eol) (cap : raw.length ≤ n) : (lines e raw).length ≤ n :=
  Nat.le_trans (by simpa [lines] using lineCount e raw [] []) cap

theorem lossless (e : Eol) (xs : Raw) : (lines e xs).flatten = xs := by
  simp [lines,invariant]

theorem injective (e : Eol) {a b : Raw} (eq : lines e a = lines e b) : a = b :=
  (lossless e a).symm.trans ((congrArg List.flatten eq).trans (lossless e b))

theorem crlf : lines unicode [65,13,10,13,66] = [[65,13,10],[13],[66]] := by decide

theorem unterminated : lines lf [13,10,13,10,32] = [[13,10],[13,10],[32]] := by decide

#print axioms invariant
#print axioms lineCount
#print axioms bounded
#print axioms lossless
#print axioms injective
#print axioms crlf
#print axioms unterminated

end Wvn.TextLines
