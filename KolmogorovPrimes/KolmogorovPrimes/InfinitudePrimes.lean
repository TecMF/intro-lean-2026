import KolmogorovPrimes.Basic
import KolmogorovPrimes.SelfTerminatingCode
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Infinitude of Primes via the Incompressibility Method

Formalizes the exponent-compression argument of Exercise 9.1 in Schöning
and Pruim's *Gems of Theoretical Computer Science*. Assuming finitely many
primes, a fixed enumeration of them allows every positive natural number
to be reconstructed from its prime factorization exponents.

The module proves arithmetic reconstruction, bounds the exponents, encodes
and decodes exponent lists, and builds a description method for binary words.
For a fixed list of `k` primes and a word of length `L`, the encoded length
is at most `k * (2 * Nat.log2 L + 3)`. An explicit sufficiently large length
`L = 2 ^ (4 * k + 4)` makes this bound strictly smaller than `L`.
The existence of a word incompressible relative to the same description
method yields a contradiction. The final theorem
`infinite_primes_by_incompressibility` states the infinitude of primes
without additional hypotheses. `DependencyAudit.lean` separately checks its
transitive dependencies and axioms.
-/
namespace KolmogorovPrimes

open Cslib
open Cslib.Kolmogorov

/-! ## 1. Exponent Extraction and Reconstruction -/

/--
Extracts the exponents `n.factorization p` for the entries `p` of `ps`,
preserving their order and including zero exponents. When `ps` enumerates
all primes without repetitions, these exponents determine every positive
natural number. The definition itself accepts any list of naturals.
-/
def extractExponents (ps : List ℕ) (n : ℕ) : List ℕ :=
  ps.map (fun p => n.factorization p)

/--
Extracting exponents with `List.map` preserves the length of the input
list, providing one exponent for each entry.
-/
theorem length_extractExponents (ps : List ℕ) (n : ℕ) :
    (extractExponents ps n).length = ps.length := by
  simp [extractExponents]

/--
Computes the product of corresponding powers of entries and exponents.
The empty product is 1. If the lists have different lengths, the function
returns 0. The definition does not check primality or distinctness; the
arithmetic correctness theorem supplies the relevant hypotheses.
-/
def reconstructFromExponents : List ℕ → List ℕ → ℕ
  | [], [] => 1
  | p :: ps, e :: es =>
    p ^ e * reconstructFromExponents ps es
  | _, _ => 0

/--
Reconstruction from extracted exponents equals the product of the powers
obtained by mapping over the original list. The proof is by structural
induction and holds for arbitrary lists of natural numbers.
-/
theorem reconstruct_extract_eq_prod
    (ps : List ℕ) (n : ℕ) :
    reconstructFromExponents ps (extractExponents ps n) =
      (ps.map (fun p => p ^ n.factorization p)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change
      p ^ n.factorization p *
        reconstructFromExponents ps (extractExponents ps n) =
      p ^ n.factorization p *
        (ps.map (fun q => q ^ n.factorization q)).prod
    rw [ih]

/--
If the finite set `P` contains every prime, then extracting and reconstructing
the exponents of a nonzero natural number `n` recovers `n`. The list
`P.toList` enumerates the set without repetitions; no sorted order is needed.
The support of `n.factorization` lies in `P`, and additional entries have
exponent zero, so extending the product to `P` preserves its value. The
conclusion follows from Mathlib's prime-factorization product identity.
-/
theorem reconstruct_extract_eq_self
    (P : Finset ℕ) (n : ℕ)
    (hn : n ≠ 0)
    (h_all : ∀ p : ℕ, Nat.Prime p → p ∈ P) :
    reconstructFromExponents P.toList
      (extractExponents P.toList n) = n := by

  rw [reconstruct_extract_eq_prod]
  rw [Finset.prod_map_toList]

  have h_subset : n.factorization.support ⊆ P := by
    intro p hp
    rw [Nat.support_factorization] at hp
    exact h_all p (Nat.prime_of_mem_primeFactors hp)

  have h_prod :
      n.factorization.support.prod
        (fun p => p ^ n.factorization p) =
      P.prod (fun p => p ^ n.factorization p) := by
    apply Finset.prod_subset h_subset
    intro p hp hnot
    have hz : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp hnot
    simp [hz]

  rw [← h_prod]
  exact Nat.prod_factorization_pow_eq_self hn

/-! ## 2. Exponent Bound in Prime Factorizations ($e \le \lfloor\log_2 n\rfloor$) -/

/--
If `p ^ e` divides a positive natural number `n` and `2 ≤ p`, then
`e ≤ Nat.log2 n`. Primality is not needed for this lemma. The inequalities
`2^e ≤ p^e ≤ n` and monotonicity of the integer logarithm give the bound.
-/
theorem exponent_le_log2_of_pow_dvd {n p e : ℕ} (hn : n ≠ 0) (hp : 2 ≤ p) (h_dvd : p ^ e ∣ n) :
    e ≤ Nat.log2 n := by
  -- 1) Since `p^e ∣ n` and `n > 0`, we have `p^e ≤ n`.
  have h_pe_le_n : p ^ e ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h_dvd
  -- 2) Since `2 ≤ p`, monotonicity of exponentiation gives `2^e ≤ p^e`.
  have h_2e_le_pe : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp e
  -- 3) By transitivity, `2^e ≤ n`.
  have h_2e_le_n : 2 ^ e ≤ n := le_trans h_2e_le_pe h_pe_le_n
  -- 4) Apply monotonicity of `log₂` and simplify `log₂(2^e) = e`.
  have h_mono : Nat.log2 (2 ^ e) ≤ Nat.log2 n := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right h_2e_le_n
  have h_pow_log : Nat.log2 (2 ^ e) = e := by
    rw [Nat.log2_eq_log_two, Nat.log_pow (by decide)]
  rw [h_pow_log] at h_mono
  exact h_mono

/--
For nonzero `n` and a list consisting of primes, every extracted exponent
is at most `Nat.log2 n`. Mathlib's divisibility characterization of prime
factorization exponents supplies the hypotheses of
`exponent_le_log2_of_pow_dvd`.
-/
theorem extractExponents_bound
    (ps : List ℕ) (n : ℕ)
    (hn : n ≠ 0)
    (h_primes : ∀ p ∈ ps, Nat.Prime p) :
    ∀ e ∈ extractExponents ps n, e ≤ Nat.log2 n := by

  intro e he
  unfold extractExponents at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  have hprime : Nat.Prime p := h_primes p hp
  have h_dvd : p ^ n.factorization p ∣ n :=
    (hprime.pow_dvd_iff_le_factorization hn).mpr (le_refl _)
  exact exponent_le_log2_of_pow_dvd
    hn hprime.two_le h_dvd

/--
Bit-length bound for a single encoded exponent `bar (bin e)`:
If `e ≤ ⌊log₂ n⌋`, then the self-terminating encoding `bar (bin e)` uses at most
`2 * ⌊log₂(⌊log₂ n⌋)⌋ + 3` bits.
-/
theorem length_bar_bin_exponent_le {n e : ℕ} (he : e ≤ Nat.log2 n) :
    (bar (bin e)).length ≤ 2 * Nat.log2 (Nat.log2 n) + 3 := by
  -- 1) By `length_bar`, `|bar (bin e)| = 2 * |bin e| + 1`.
  rw [length_bar]
  -- 2) By `length_bin_le`, `|bin e| ≤ log₂ e + 1`.
  have h_bin : (bin e).length ≤ Nat.log2 e + 1 := length_bin_le e
  -- 3) By monotonicity of `log₂`, `e ≤ log₂ n` implies `log₂ e ≤ log₂ (log₂ n)`.
  have h_log_mono : Nat.log2 e ≤ Nat.log2 (Nat.log2 n) := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right he
  -- 4) Combine linear inequalities: `2 * (log₂(log₂ n) + 1) + 1 = 2 * log₂(log₂ n) + 3`.
  omega

/-! ## 3. Encoding and Decoding Exponent Tuples -/

/--
Encodes a list of $k$ exponents `[e₁, e₂, ..., eₖ]` into a single binary tape by
concatenating the self-terminating codes `bar (bin eᵢ)` for each exponent.
-/
def encodeExponents : List ℕ → BinWord
  | [] => []
  | e :: es => bar (bin e) ++ encodeExponents es

/--
Decodes exactly `k` self-terminating binary representations as natural
numbers and preserves the unconsumed suffix. Returns `none` if any of the
requested codes cannot be parsed. For `k = 0`, the entire input is preserved.
The decoder need not reject noncanonical representations of naturals.
-/
def decodeExponents : ℕ → BinWord → Option (List ℕ × BinWord)
  | 0, tape => some ([], tape)
  | k + 1, tape =>
    match decodeBar tape with
    | none => none
    | some (bits, rest) =>
      match decodeExponents k rest with
      | none => none
      | some (es, suffix) =>
        some (decodeBin bits :: es, suffix)

/--
Decoding the concatenation of an encoded exponent list with any suffix
recovers the original list and that suffix. Induction on the exponent list
uses `decodeBar_append` to recover the first binary representation and
`decodeBin_bin` to recover its natural-number value.
-/
theorem decodeExponents_encode (es : List ℕ) (rest : BinWord) :
      decodeExponents es.length (encodeExponents es ++ rest) =
      some (es, rest) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change
      decodeExponents (es.length + 1)
        ((bar (bin e) ++ encodeExponents es) ++ rest) =
        some (e :: es, rest)
    rw [List.append_assoc]
    simp only [
      decodeExponents,
      decodeBar_append,
      decodeBin_bin,
      ih
    ]

/--
Total bit length of `encodeExponents es`:
If a list `es` has $k$ exponents (`es.length = k`) and every exponent $e \in es$ satisfies
$e \le \lfloor\log_2 n\rfloor$, then the total encoded length is at most
`es.length * (2 * ⌊log₂(⌊log₂ n⌋)⌋ + 3)`.
-/
theorem length_encodeExponents_le (n : ℕ) (es : List ℕ)
    (h_bounds : ∀ e ∈ es, e ≤ Nat.log2 n) :
    (encodeExponents es).length ≤ es.length * (2 * Nat.log2 (Nat.log2 n) + 3) := by
  induction es with
  | nil =>
    -- Base case: empty list `[]` has encoded length 0.
    simp [encodeExponents]
  | cons e tail ih =>
    -- Inductive step: `encodeExponents (e :: tail) = bar (bin e) ++ encodeExponents tail`.
    simp only [encodeExponents, List.length_append, List.length_cons]
    -- 1) Bound the head exponent `e` using `length_bar_bin_exponent_le`:
    have he_le : e ≤ Nat.log2 n := h_bounds e List.mem_cons_self
    have h_head := length_bar_bin_exponent_le he_le
    -- 2) Bound the tail exponents using the Induction Hypothesis `ih`:
    have h_tail_bounds : ∀ x ∈ tail, x ≤ Nat.log2 n :=
      fun x hx => h_bounds x (List.mem_cons_of_mem e hx)
    have h_tail := ih h_tail_bounds
    -- 3) Distributive arithmetic: `|head| + |tail| ≤ B + tail.length * B = (tail.length + 1) * B`.
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-! ## 4. Prime Encoding and Decoding -/

/--
Encodes a word by applying the sentinel embedding, extracting factorization
exponents in the fixed order of `ps`, and concatenating their self-terminating
codes. The list of primes is a parameter of the encoding and decoding method,
not part of the transmitted description.
-/
def primeEncode (ps : List ℕ) (w : BinWord) : BinWord :=
  encodeExponents (extractExponents ps (wordToNat w))

/--
Decodes the number of exponents specified by `ps.length`, requiring that no
bits remain. Reconstructs the corresponding natural number, takes its canonical
binary representation, and removes its last bit (the sentinel for words
produced by `primeEncode` under the reconstruction hypothesis).
If exponent parsing fails or leaves a nonempty suffix, returns `[]`.
This is a total decoder, not a validator of all possible noncanonical inputs.
-/
def decodePrimeWord
    (ps : List ℕ) (tape : BinWord) : BinWord :=
  match decodeExponents ps.length tape with
  | some (es, []) =>
    let n := reconstructFromExponents ps es
    (bin n).reverse.tail.reverse
  | _ => []

/--
Under the hypothesis that `P` contains every prime, decoding a word's
prime-factorization description using the same enumeration `P.toList`
recovers the word exactly. The proof composes exponent-list decoding,
arithmetic reconstruction, and removal of the sentinel.
-/
theorem decodePrimeWord_encode
    (P : Finset ℕ) (w : BinWord)
    (h_all : ∀ p : ℕ, Nat.Prime p → p ∈ P) :
    decodePrimeWord P.toList
      (primeEncode P.toList w) = w := by

  -- 1. Recover the original exponent list.
  have hd :
      decodeExponents P.toList.length
        (encodeExponents
          (extractExponents P.toList (wordToNat w))) =
      some (extractExponents P.toList (wordToNat w), []) := by
    simpa only [List.append_nil, length_extractExponents]
      using decodeExponents_encode
        (extractExponents P.toList (wordToNat w)) []

  -- 2. Recover the original natural number.
  have hr :=
    reconstruct_extract_eq_self P (wordToNat w)
      (wordToNat_ne_zero w) h_all

  -- 3. Expand the encoder and decoder.
  unfold primeEncode decodePrimeWord

  -- 4. Recover the encoded exponents.
  rw [hd]

  -- 5. Reduce the pattern matching expression.
  change
    (bin (reconstructFromExponents P.toList
      (extractExponents P.toList (wordToNat w)))).reverse.tail.reverse
      = w

  -- 6. Recover the original natural number.
  rw [hr]

  -- 7. Recover the original binary word and its sentinel.
  rw [bin_wordToNat]

  -- 8. Remove the sentinel bit.
  simp [List.reverse_append]

/--
A description method that interprets binary descriptions using a fixed list
of primes. `Computation.pure` embeds the total decoder's result into the
library's computation type. The method is fixed independently of the word
chosen to be incompressible; no universal machine or simulation overhead
is required. This construction makes no claim about time complexity.
-/
def primeDescriptionMethod
    (ps : List ℕ) : DescriptionMethod BinWord where
  run tape := Computation.pure (decodePrimeWord ps tape)

/--
Under the hypothesis that `P` contains every prime, `primeEncode P.toList w`
is a valid description of `w` for `primeDescriptionMethod P.toList`.
The round-trip identity supplies the output required by `Produces`.
-/
theorem primeDescriptionMethod_produces
    (P : Finset ℕ) (w : BinWord)
    (h_all : ∀ p : ℕ, Nat.Prime p → p ∈ P) :
    (primeDescriptionMethod P.toList).Produces
      (primeEncode P.toList w) w := by

  change w ∈ Computation.pure
    (decodePrimeWord P.toList
      (primeEncode P.toList w))

  rw [decodePrimeWord_encode P w h_all]

  exact (Computation.mem_pure_iff w w).mpr rfl

/--
For a list of primes, a word of length `L` has an exponent description of
length at most `ps.length * (2 * Nat.log2 L + 3)`. This combines the
exponent bound, the total encoding-length bound, and the sentinel identity
`log2_wordToNat`. The bound includes zero exponents and the empty word.
-/
theorem primeEncode_length
    (ps : List ℕ) (w : BinWord)
    (h_primes : ∀ p ∈ ps, Nat.Prime p) :
    (primeEncode ps w).length ≤
      ps.length * (2 * Nat.log2 w.length + 3) := by

  have hb :=
    extractExponents_bound ps (wordToNat w)
      (wordToNat_ne_zero w) h_primes

  have h :=
    length_encodeExponents_le
      (wordToNat w)
      (extractExponents ps (wordToNat w))
      hb

  rw [length_extractExponents, log2_wordToNat] at h
  exact h

/-! ## 5. Existence of a Sufficiently Large Word Length -/

/--
Advancing `k` by one multiplies `2 ^ (4 * k + 4)` by 16.
The equality follows from exponent addition and the identity `2 ^ 4 = 16`;
it supplies the exponential step of the growth induction.
-/
private theorem compression_pow_step (k : ℕ) :
    (2 : ℕ) ^ (4 * k + 4) * 16 =
      2 ^ (4 * (k + 1) + 4) := by

  have h_exp :
      4 * (k + 1) + 4 = (4 * k + 4) + 4 := by
    omega

  have h_pow :
      (2 : ℕ) ^ (4 * (k + 1) + 4) =
        2 ^ (4 * k + 4) * 2 ^ 4 :=
    (congrArg (fun e : ℕ => (2 : ℕ) ^ e) h_exp).trans
      (pow_add (2 : ℕ) (4 * k + 4) 4)

  have h16 : (2 : ℕ) ^ 4 = 16 := by
    decide

  simpa only [h16] using h_pow.symm


/--
Auxiliary bound `(k + 1) * (8 * k + 11) ≤ 2 ^ (4 * k + 4)`, written in the
form needed by the subsequent logarithmic estimate. In the induction step,
each polynomial factor grows by at most a factor of two, while the exponential
side grows by a factor of sixteen.
-/
private theorem compression_growth_aux (k : ℕ) :
    (k + 1) * (2 * (4 * k + 4) + 3) ≤
      2 ^ (4 * k + 4) := by

  induction k with
  | zero =>
    decide

  | succ k ih =>
    have h₁ :
        k + 1 + 1 ≤ 2 * (k + 1) := by
      omega

    have h₂ :
        2 * (4 * (k + 1) + 4) + 3 ≤
          2 * (2 * (4 * k + 4) + 3) := by
      omega

    calc
      (k + 1 + 1) * (2 * (4 * (k + 1) + 4) + 3)
          ≤ (2 * (k + 1)) *
              (2 * (2 * (4 * k + 4) + 3)) :=
            Nat.mul_le_mul h₁ h₂

      _ = ((k + 1) * (2 * (4 * k + 4) + 3)) * 4 := by
        ring

      _ ≤ ((k + 1) * (2 * (4 * k + 4) + 3)) * 16 :=
        Nat.mul_le_mul_left _ (by decide : 4 ≤ 16)

      _ ≤ 2 ^ (4 * k + 4) * 16 :=
        Nat.mul_le_mul_right 16 ih

      _ = 2 ^ (4 * (k + 1) + 4) :=
        compression_pow_step k


/--
For every natural number `k`, there exists a length `L` strictly greater
than the description-length bound `k * (2 * Nat.log2 L + 3)`.
The proof chooses `L = 2 ^ (4 * k + 4)` explicitly and uses
`compression_growth_aux`. It does not require an actual list of primes.
-/
theorem exists_compression_length (k : ℕ) :
    ∃ L : ℕ, k * (2 * Nat.log2 L + 3) < L := by

  refine ⟨2 ^ (4 * k + 4), ?_⟩

  have h_log :
      Nat.log2 (2 ^ (4 * k + 4)) = 4 * k + 4 := by
    rw [Nat.log2_eq_log_two, Nat.log_pow (by decide)]

  rw [h_log]

  calc
    k * (2 * (4 * k + 4) + 3)
        < (k + 1) * (2 * (4 * k + 4) + 3) := by
          rw [Nat.add_mul, Nat.one_mul]
          omega

    _ ≤ 2 ^ (4 * k + 4) :=
      compression_growth_aux k

/-! ## 6. Main Theorem -/

/--
The set of prime numbers is infinite, by the incompressibility method.
Assume it is finite and fix an enumeration `P.toList` and its associated
description method. Choose a length `L` for which the exponent-description
bound is strictly below `L`, then choose an incompressible word of that length
relative to the fixed method. Arithmetic reconstruction gives a valid
description of the word, so its complexity is at most the description length.
Incompressibility gives the opposite lower bound `L`, yielding a contradiction.
No hypotheses concerning incompressibility, valid descriptions or growth are
left as external assumptions.
-/
theorem infinite_primes_by_incompressibility :
    Set.Infinite {p : ℕ | Nat.Prime p} := by

  classical

  -- 1. Assume that the set of primes is finite.
  intro hfinite

  let P : Finset ℕ := hfinite.toFinset

  -- 2. Every prime belongs to P.
  have h_all : ∀ p : ℕ, Nat.Prime p → p ∈ P := by
    intro p hp
    exact hfinite.mem_toFinset.mpr hp

  -- 3. Every element of P is prime.
  have h_primes : ∀ p ∈ P.toList, Nat.Prime p := by
    intro p hp
    exact hfinite.mem_toFinset.mp
      (Finset.mem_toList.mp hp)

  -- 4. Choose a sufficiently large word length.
  obtain ⟨L, hL⟩ :=
    exists_compression_length P.toList.length

  -- 5. Choose an incompressible word of length L relative to the fixed method.
  obtain ⟨w, hw, h_incomp⟩ :=
    exists_incompressible_word
      (primeDescriptionMethod P.toList) L

  -- 6. Construct a valid description of w.
  have h_produces :=
    primeDescriptionMethod_produces P w h_all

  -- 7. Bound the complexity by the description length.
  have h_complexity :
      (primeDescriptionMethod P.toList).ecomplexity w ≤
        ((primeEncode P.toList w).length : ℕ∞) :=
    DescriptionMethod.ecomplexity_le_length h_produces

  -- 8. Show that the description is shorter than L.
  have h_bound :=
    primeEncode_length P.toList w h_primes

  rw [hw] at h_bound

  have h_short :
      (primeEncode P.toList w).length < L :=
    lt_of_le_of_lt h_bound hL

  -- 9. Combine the complexity bounds in ℕ∞ and transfer back to ℕ.
  have h_long :
      L ≤ (primeEncode P.toList w).length :=
    ENat.natCast_le_natCast.mp
      (le_trans h_incomp h_complexity)

  -- 10. Contradiction.
  exact (not_lt_of_ge h_long) h_short

end KolmogorovPrimes
