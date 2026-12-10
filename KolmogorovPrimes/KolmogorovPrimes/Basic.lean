import CslibFrontier.Computability.Kolmogorov.Basic
import CslibFrontier.Computability.Kolmogorov.Incompressibility
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size

/-!
# Foundations: Binary Representation and Incompressibility

This module connects natural-number arithmetic in Mathlib with binary words
and description-method-relative complexity in Complexitylib (CSLib Frontier).
It establishes canonical little-endian encoding and decoding, bit-length
bounds, and a sentinel-based embedding of arbitrary words into positive
natural numbers. The sentinel preserves trailing zeros and makes the base-2
integer logarithm of the associated number equal to the original word length.
The final theorem specializes the library's incompressibility result to
`BinWord`. These results support the proof of the infinitude of primes.
-/
namespace KolmogorovPrimes

open Cslib
open Cslib.Kolmogorov

/-- Alias for binary words of arbitrary length `{0,1}*`. -/
abbrev BinWord := List Bool

/-! ## 1. Canonical Binary Representation (via `Mathlib`) -/

/--
Canonical little-endian binary representation of a natural number, using
Mathlib's `Nat.bits`. The least significant bit comes first, `0` is represented
by `[]`, and the representation of every positive number ends in `true`.
In particular, `bin 6 = [false, true, true]`.
-/
def bin (n : ℕ) : BinWord :=
  Nat.bits n

/--
Evaluates a little-endian binary word as a natural number by structural
recursion. The empty word represents zero; a head bit `b` and a tail with
value `k` represent `2 * k + b`, interpreting `false` as 0 and `true` as 1.
Arbitrary input words need not be canonical: redundant high-order zero bits
(at the end of the list) do not change the decoded value.
-/
def decodeBin : BinWord → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (decodeBin bs)

/--
The decoder is a left inverse of the canonical encoder:
`decodeBin (bin n) = n` for every natural number `n`.
The proof uses binary induction. The converse identity need not hold on
arbitrary words, which motivates the sentinel construction below.
-/
theorem decodeBin_bin (n : ℕ) : decodeBin (bin n) = n := by
  unfold bin
  -- `Nat.binaryRec'` already excludes the degenerate case `Nat.bit false 0 = 0`,
  -- providing the hypothesis `k = 0 → b = true` required by `Nat.bits_append_bit`.
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b k h ih => rw [Nat.bits_append_bit k b h, decodeBin, ih]

/-! ## 2. Logarithmic Length of `bin` -/

/--
Length of `bin 0`: the empty list `[]` has length `0`.
-/
@[simp]
theorem length_bin_zero : (bin 0).length = 0 :=
  rfl

/--
For every positive natural number `n`, its canonical binary representation
has exactly `Nat.log2 n + 1` bits, where `Nat.log2` is the integer base-2
logarithm.
-/
theorem length_bin_pos (n : ℕ) (hn : n ≠ 0) :
    (bin n).length = Nat.log2 n + 1 := by
  -- `|bin n| = Nat.size n`, and `Nat.size n` is the unique `s` such that `2^(s-1) ≤ n < 2^s`.
  rw [bin, Nat.size_eq_bits_len]
  exact le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
    (Nat.lt_size.mpr (Nat.log2_self_le hn))

/--
Uniform upper bound on canonical binary length, including zero.
For positive numbers it follows from `length_bin_pos`; for zero the encoded
word is empty. Mathlib takes `Nat.log2 0 = 0`.
-/
theorem length_bin_le (n : ℕ) : (bin n).length ≤ Nat.log2 n + 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (length_bin_pos n hn).le

/-! ## 3. Sentinel-Based Embedding of Binary Words -/

/--
Associates an arbitrary binary word with a positive natural number by
appending a high-order `true` sentinel before evaluating it. The sentinel
preserves the length and all original bits when the number is encoded again,
including trailing zeros in little-endian order and the empty word.
-/

def wordToNat (w : BinWord) : ℕ :=
  decodeBin (w ++ [true])

/--
Canonical encoding of the number associated with `w` recovers exactly
`w ++ [true]`. The proof proceeds by structural induction on `w`; the
nonzero value of the sentinel-terminated tail ensures that the next bit can
be prepended using the canonical binary representation lemma.
-/

theorem bin_wordToNat (w : BinWord) :
    bin (wordToNat w) = w ++ [true] := by
  unfold wordToNat
  induction w with
  | nil =>
    decide
  | cons b bs ih =>
    change bin (Nat.bit b (decodeBin (bs ++ [true]))) =
      b :: (bs ++ [true])

    -- A zero-valued tail would contradict the induction hypothesis: its
    -- canonical encoding would be empty, but `bs ++ [true]` is nonempty.
    have hk : decodeBin (bs ++ [true]) ≠ 0 := by
      intro h
      rw [h] at ih
      have hlen := congrArg List.length ih
      simp only [length_bin_zero, List.length_append,
        List.length_cons, List.length_nil] at hlen
      omega

    unfold bin at ih ⊢
    rw [Nat.bits_append_bit _ _ (fun h => (hk h).elim), ih]

/--
The sentinel embedding never produces zero, even when the original word
is empty. Otherwise `bin_wordToNat` would equate an empty canonical encoding
with a nonempty sentinel-terminated word.
-/
theorem wordToNat_ne_zero (w : BinWord) :
    wordToNat w ≠ 0 := by
  intro h
  have hw := bin_wordToNat w
  rw [h] at hw
  have hlen := congrArg List.length hw
  simp only [length_bin_zero, List.length_append,
    List.length_cons, List.length_nil] at hlen
  omega

/--
The integer base-2 logarithm of the associated positive natural number is
exactly the original word length. The canonical representation has one
additional bit (the sentinel), so `length_bin_pos` and `bin_wordToNat` give
the result by comparing lengths.
-/
theorem log2_wordToNat (w : BinWord) :
    Nat.log2 (wordToNat w) = w.length := by
  have h := congrArg List.length (bin_wordToNat w)

  rw [length_bin_pos _ (wordToNat_ne_zero w)] at h

  simp only [List.length_append, List.length_cons,
    List.length_nil] at h

  omega

/-! ## 4. Integration with `Complexitylib` (Incompressibility) -/

/--
For every fixed description method `M` and length `m`, there exists a word
of length `m` whose extended descriptive complexity is at least `m`.
Complexitylib supplies the counting argument: fewer than `2^m` descriptions
have length strictly below `m`, but there are `2^m` words of length `m`.
The complexity is relative to `M`, may be infinite, and does not require
`M` to be universal.
-/
theorem exists_incompressible_word (M : DescriptionMethod BinWord) (m : ℕ) :
    ∃ w : BinWord, w.length = m ∧ (m : ℕ∞) ≤ M.ecomplexity w :=
  M.exists_length_eq_le_ecomplexity m


end KolmogorovPrimes
