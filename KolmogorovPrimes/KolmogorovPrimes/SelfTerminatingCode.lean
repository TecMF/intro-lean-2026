import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import KolmogorovPrimes.Basic

/-!
# Elementary self-terminating code

Defines `bar`, its exact length, a decoder and the proof that decoding
recovers the original binary word and its unprocessed suffix.
-/
namespace KolmogorovPrimes

/-! ## 1. Elementary Self-Terminating Code (`bar`) -/

/--
Elementary self-terminating encoding ($\overline{w}$).
For each bit `b` of the original word, we prefix the control bit `false` (0),
indicating continuation. At the end of the word, we insert the bit `true` (1)
as a stop delimiter.
-/
def bar (s : BinWord) : BinWord :=
  match s with
  | [] => [true]
  | b :: bs => false :: b :: bar bs

/--
Length lemma for `bar`:
The self-terminating code of a word `w` has exactly `2 * |w| + 1` bits.
-/
theorem length_bar (w: BinWord) : (bar w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    simp [bar]
    simp [ih]
    simp [Nat.mul_add]

/--
Decodes a self-terminating binary word, returning
the original word and the unprocessed suffix.
-/
def decodeBar : BinWord → Option (BinWord × BinWord)
  | [] => none
  | true :: rest => some ([], rest)
  | [false] => none
  | false :: b :: rest =>
    match decodeBar rest with
    | none => none
    | some (w, suffix) => some (b :: w, suffix)

/--
Decoding an encoded word followed by an arbitrary
suffix recovers both the original word and the suffix.
-/
theorem decodeBar_append (w rest : BinWord) :
    decodeBar (bar w ++ rest) = some (w, rest) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    change decodeBar (false :: b :: (bar bs ++ rest)) =
      some (b :: bs, rest)
    simp only [decodeBar, ih]

end KolmogorovPrimes
