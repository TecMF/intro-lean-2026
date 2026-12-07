import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import KolmogorovPrimes.Basic

/-!
# Elementary Self-Terminating Encoding

The flag-prefixed code `bar` makes concatenated binary words unambiguously
parseable, including the empty word. This module establishes its exact
length and implements `decodeBar`, which recovers one encoded word while
preserving the unconsumed suffix. The round-trip theorem provides the
correctness guarantee used by the exponent-list decoder.
-/
namespace KolmogorovPrimes

/-! ## 1. Elementary Self-Terminating Code (`bar`) -/

/--
Encodes each data bit `b` as the pair `false :: b` in the output stream,
where `false` is a continuation flag. A final `true` in a control position
terminates the word. Thus the empty word is encoded as `[true]`, and the
word `[true, false]` is encoded as `[false, true, false, false, true]`.
-/
def bar (s : BinWord) : BinWord :=
  match s with
  | [] => [true]
  | b :: bs => false :: b :: bar bs

/--
The encoded length is exactly twice the original length plus one bit.
Structural induction accounts for two bits per input bit and one final
stop flag, including for the empty word.
-/
theorem length_bar (w: BinWord) : (bar w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    simp [bar]
    simp [ih]
    simp [Nat.mul_add]

/--
Parses one self-terminating word. A `true` in a control position marks the
end; a `false` requires a following data bit and a recursively decodable
remainder. On success, returns `some (word, suffix)` without consuming the
suffix. Returns `none` if the first code is incomplete or lacks a stop flag.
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
Decoding `bar w ++ rest` returns `some (w, rest)` for every word and arbitrary
suffix. Structural induction removes one continuation flag and one data bit
at a time. This round-trip identity guarantees that successive codewords can
be recovered without ambiguity.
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
