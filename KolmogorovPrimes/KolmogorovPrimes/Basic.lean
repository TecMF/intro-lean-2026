import CslibFrontier.Computability.Kolmogorov.Basic
import CslibFrontier.Computability.Kolmogorov.Incompressibility
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size

/-!
# Foundations: Binary Representation and Connection to Complexitylib

This module establishes the connection (Sections 1 and 2 of the report) between:
1. The arithmetic structure of the natural numbers (`ℕ`) in `Mathlib`;
2. Binary strings (`List Bool`) and Kolmogorov complexity (`ecomplexity`)
  from the `Complexitylib` library (`Cslib.Kolmogorov`).
-/
namespace KolmogorovPrimes

open Cslib
open Cslib.Kolmogorov

/-- Alias for binary words of arbitrary length `{0,1}*`. -/
abbrev BinWord := List Bool

/-! ## 1. Canonical Binary Representation (via `Mathlib`) -/

/--
Binary representation of a natural number `n : ℕ`.
We reuse `Nat.bits` from `Mathlib`, which produces the canonical list of bits
(from least to most significant (little-endian), with no redundant bits).
-/
def bin (n : ℕ) : BinWord :=
  Nat.bits n

/--
Decoder for binary lists (`BinWord → ℕ`):
Reconstructs the natural number from a `List Bool` (from least to most significant
bit) using the rule `Nat.bit b k = 2 * k + b`.
We define `decodeBin` explicitly because `Nat.ofBits` in `Cslib` operates on
`Fin k → Bool` rather than `List Bool`.
-/
def decodeBin : BinWord → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (decodeBin bs)

/--
Left inverse lemma:
Applying `decodeBin` to the binary representation `bin n` recovers exactly `n`.
-/
theorem decodeBin_bin (n : ℕ) : decodeBin (bin n) = n := by
  unfold bin
  -- `Nat.binaryRec'` already excludes the degenerate case `Nat.bit false 0 = 0`,
  -- providing the hypothesis `k = 0 → b = true` required by `Nat.bits_append_bit`.
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b k h ih => rw [Nat.bits_append_bit k b h, decodeBin, ih]

/--
Injectivity of `bin`:
Two natural numbers have the same binary representation if and only if they
are equal. This ensures that `bin` is a lossless encoding.
-/
theorem bin_injective : Function.Injective bin :=
  Function.LeftInverse.injective decodeBin_bin

/-! ## 2. Logarithmic Length of `bin` -/

/--
Length of `bin 0`: the empty list `[]` has length `0`.
-/
@[simp]
theorem length_bin_zero : (bin 0).length = 0 :=
  rfl

/--
Binary Length Theorem (footnote 1 of Schöning & Pruim):
For every positive integer `n > 0`, the number of bits in `bin n` is
`⌊log₂ n⌋ + 1`.
-/
theorem length_bin_pos (n : ℕ) (hn : n ≠ 0) :
    (bin n).length = Nat.log2 n + 1 := by
  -- `|bin n| = Nat.size n`, and `Nat.size n` is the unique `s` such that `2^(s-1) ≤ n < 2^s`.
  rw [bin, Nat.size_eq_bits_len]
  exact le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
    (Nat.lt_size.mpr (Nat.log2_self_le hn))

/--
General upper bound on the length of `bin n` (valid for every `n : ℕ`):
`|bin(n)| ≤ ⌊log₂ n⌋ + 1`.
-/
theorem length_bin_le (n : ℕ) : (bin n).length ≤ Nat.log2 n + 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (length_bin_pos n hn).le

/-! ## 3. Associative function among binary words (solving little-endian effect) -/

-- Converts a binary word to a natural number by appending a `true` sentinel bit at the end of the string to avoid the degenerate zero case in little-endian representation.

def wordToNat (w : BinWord) : ℕ :=
  decodeBin (w ++ [true])

-- Word preservation theorem: It formally guarantees that, after converting the modified word to a natural number and then converting that number back to binary, we recover exactly the modified word.

theorem bin_wordToNat (w : BinWord) :
    bin (wordToNat w) = w ++ [true] := by
  unfold wordToNat
  induction w with
  | nil =>
    decide
  | cons b bs ih =>
    change bin (Nat.bit b (decodeBin (bs ++ [true]))) =
      b :: (bs ++ [true])

    have hk : decodeBin (bs ++ [true]) ≠ 0 := by
      intro h
      rw [h] at ih
      have hlen := congrArg List.length ih
      simp only [length_bin_zero, List.length_append,
        List.length_cons, List.length_nil] at hlen
      omega

    unfold bin at ih ⊢
    rw [Nat.bits_append_bit _ _ (fun h => (hk h).elim), ih]

-- Positivity theorem: We also need to prove that no number produced by wordToNat is zero.
theorem wordToNat_ne_zero (w : BinWord) :
    wordToNat w ≠ 0 := by
  intro h
  have hw := bin_wordToNat w
  rw [h] at hw
  have hlen := congrArg List.length hw
  simp only [length_bin_zero, List.length_append,
    List.length_cons, List.length_nil] at hlen
  omega

-- Logarithmic Length Theorem: The binary logarithm of the natural number obtained from a binary word is equal to the length of the word.
theorem log2_wordToNat (w : BinWord) :
    Nat.log2 (wordToNat w) = w.length := by
  have h := congrArg List.length (bin_wordToNat w)

  rw [length_bin_pos _ (wordToNat_ne_zero w)] at h

  simp only [List.length_append, List.length_cons,
    List.length_nil] at h

  omega

/-! ## 4. Integration with `Complexitylib` (Incompressibility) -/

/--
Existence of Incompressible Binary Words (via `Complexitylib`):
For any description method `M` and any length `m : ℕ`, there exists a word `w`
of length `m` such that `M.ecomplexity w ≥ m`.
-/
theorem exists_incompressible_word (M : DescriptionMethod BinWord) (m : ℕ) :
    ∃ w : BinWord, w.length = m ∧ (m : ℕ∞) ≤ M.ecomplexity w :=
  M.exists_length_eq_le_ecomplexity m


end KolmogorovPrimes
