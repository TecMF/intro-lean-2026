import KolmogorovPrimes.Basic
import KolmogorovPrimes.SelfTerminatingCode
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Infinitude of primes via exponent tuple compression

Preparatory results: bound prime factorization exponents,
encode and decode their list, and bound the length of its description.
The factorization-based description method and final contradiction remain
to be formalized.
-/
namespace KolmogorovPrimes

/-! ## 1. Exponent Extraction and Reconstruction -/

/--
Extracts the exponent of each prime in the given list
from the prime factorization of n.
-/
def extractExponents (ps : List ℕ) (n : ℕ) : List ℕ :=
  ps.map (fun p => n.factorization p)

/--
Extracting exponents preserves the length
of the original prime list.
-/
theorem length_extractExponents (ps : List ℕ) (n : ℕ) :
    (extractExponents ps n).length = ps.length := by
  simp [extractExponents]

/--
Reconstructs a natural number from a list of primes
and their corresponding exponents.

Returns zero if the lists have different lengths.
-/
def reconstructFromExponents : List ℕ → List ℕ → ℕ
  | [], [] => 1
  | p :: ps, e :: es =>
    p ^ e * reconstructFromExponents ps es
  | _, _ => 0

/--
Reconstruction from extracted exponents is equivalent
to multiplying the corresponding prime powers.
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
If a finite set contains every prime number, then
extracting and reconstructing the exponents recovers n.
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
Exponent Bound Lemma:
If a prime (or any integer `p ≥ 2`) raised to the power `e` divides a non-zero integer `n`,
then the exponent satisfies `e ≤ ⌊log₂ n⌋`.
Proof idea: `2^e ≤ p^e ≤ n`, and taking `⌊log₂ ·⌋` on both sides yields `e ≤ ⌊log₂ n⌋`.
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
Every extracted prime exponent is bounded by log₂ n.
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
Decodes exactly k self-terminating natural numbers,
returning the recovered exponents and remaining bits.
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
Decoding a sequence of encoded exponents recovers
the original list and preserves the remaining bits.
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

/-! ## 4. Length Bound for the Encoded Exponent Tuple -/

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

end KolmogorovPrimes
