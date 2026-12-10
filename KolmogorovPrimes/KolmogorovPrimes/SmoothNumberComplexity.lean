import KolmogorovPrimes.InfinitudePrimes

/-!
# Smooth Numbers and Relative Description Complexity

The factorization-based encoder and decoder work for any finite set of primes
that contains the support of the particular number being represented. They
do not require the contradictory hypothesis that every prime is in that set.

This module generalizes the reconstruction and production lemmas, bounds the
relative complexity of words whose associated numbers have restricted prime
support, and applies the counting form of incompressibility to those words.

The complexity is relative to the fixed method, not to a universal machine.
It may be infinite for a word that the method cannot produce. The cardinality
bound is a conservative consequence of the verified code lengths, not a
sharp estimate for smooth numbers or a new result about prime distribution.
The previously audited infinitude theorem remains unchanged.
-/

namespace KolmogorovPrimes

open Cslib
open Cslib.Kolmogorov

/-! ## 1. Reconstruction with local support -/

/-- Reconstruction only needs the support of the particular factorization
to be contained in the fixed finite set. No primality hypothesis on the
extra entries of P is required: their exponents are zero. -/
theorem reconstruct_extract_eq_self_of_support_subset
    (P : Finset ℕ) (n : ℕ) (hn : n ≠ 0)
    (h_support : n.factorization.support ⊆ P) :
    reconstructFromExponents P.toList
      (extractExponents P.toList n) = n := by
  rw [reconstruct_extract_eq_prod, Finset.prod_map_toList]
  have h_prod :
      n.factorization.support.prod
        (fun p => p ^ n.factorization p) =
      P.prod (fun p => p ^ n.factorization p) := by
    apply Finset.prod_subset h_support
    intro p hp hnot
    have hz : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp hnot
    simp [hz]
  rw [← h_prod]
  exact Nat.prod_factorization_pow_eq_self hn

/-- The prime encoder and decoder are inverse on words whose associated
positive natural numbers have factorization support contained in P. -/
theorem decodePrimeWord_encode_of_support_subset
    (P : Finset ℕ) (w : BinWord)
    (h_support : (wordToNat w).factorization.support ⊆ P) :
    decodePrimeWord P.toList (primeEncode P.toList w) = w := by
  have hd :
      decodeExponents P.toList.length
        (encodeExponents (extractExponents P.toList (wordToNat w))) =
      some (extractExponents P.toList (wordToNat w), []) := by
    simpa only [List.append_nil, length_extractExponents]
      using decodeExponents_encode (extractExponents P.toList (wordToNat w)) []
  have hr :=
    reconstruct_extract_eq_self_of_support_subset P (wordToNat w)
      (wordToNat_ne_zero w) h_support
  unfold primeEncode decodePrimeWord
  rw [hd]
  change
    (bin (reconstructFromExponents P.toList
      (extractExponents P.toList (wordToNat w)))).reverse.tail.reverse = w
  rw [hr, bin_wordToNat]
  simp [List.reverse_append]

/-- The encoded tape produces the original word for the fixed method,
provided that the associated number has no prime factor outside P. -/
theorem primeDescriptionMethod_produces_of_support_subset
    (P : Finset ℕ) (w : BinWord)
    (h_support : (wordToNat w).factorization.support ⊆ P) :
    (primeDescriptionMethod P.toList).Produces
      (primeEncode P.toList w) w := by
  change w ∈ Computation.pure
    (decodePrimeWord P.toList (primeEncode P.toList w))
  rw [decodePrimeWord_encode_of_support_subset P w h_support]
  exact (Computation.mem_pure_iff w w).mpr rfl

/-! ## 2. Relative complexity and prime factors -/

/-- The uniform description-length bound for a set of k primes and words of
length L. This is a natural number before it is embedded in ℕ∞. -/
def primeDescriptionBound (P : Finset ℕ) (L : ℕ) : ℕ :=
  P.card * (2 * Nat.log2 L + 3)

/-- A word whose associated number has prime support contained in P admits
a description of at most primeDescriptionBound P w.length bits. Primality
of the entries of P is used in the existing exponent-length estimate. -/
theorem ecomplexity_le_primeDescriptionBound
    (P : Finset ℕ) (w : BinWord)
    (h_primes : ∀ p ∈ P, Nat.Prime p)
    (h_support : (wordToNat w).factorization.support ⊆ P) :
    (primeDescriptionMethod P.toList).ecomplexity w ≤
      (primeDescriptionBound P w.length : ℕ∞) := by
  have h_produces :=
    primeDescriptionMethod_produces_of_support_subset P w h_support
  have h_complexity :
      (primeDescriptionMethod P.toList).ecomplexity w ≤
        ((primeEncode P.toList w).length : ℕ∞) :=
    DescriptionMethod.ecomplexity_le_length h_produces
  have h_list : ∀ p ∈ P.toList, Nat.Prime p := by
    intro p hp
    exact h_primes p (Finset.mem_toList.mp hp)
  have h_length :
      (primeEncode P.toList w).length ≤
        primeDescriptionBound P w.length := by
    simpa [primeDescriptionBound] using
      primeEncode_length P.toList w h_list
  exact h_complexity.trans (ENat.natCast_le_natCast.mpr h_length)

/-- Contrapositive of the complexity upper bound: if the relative complexity
exceeds the uniform bound, the associated number has a prime divisor outside
the fixed set. Infinite relative complexity is allowed. -/
theorem exists_prime_factor_outside_of_high_complexity
    (P : Finset ℕ) (w : BinWord)
    (h_primes : ∀ p ∈ P, Nat.Prime p)
    (h_complexity :
      (primeDescriptionBound P w.length : ℕ∞) <
        (primeDescriptionMethod P.toList).ecomplexity w) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ wordToNat w ∧ p ∉ P := by
  classical
  by_contra h
  have h_support : (wordToNat w).factorization.support ⊆ P := by
    intro p hp
    by_contra hpP
    rw [Nat.support_factorization] at hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ wordToNat w :=
      Nat.dvd_of_mem_primeFactorsList
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
    exact h ⟨p, hp_prime, hp_dvd, hpP⟩
  exact (not_lt_of_ge
    (ecomplexity_le_primeDescriptionBound P w h_primes h_support))
    h_complexity

/-! ## 3. Counting words with restricted prime support -/

/-- Words of length L whose sentinel-associated numbers have factorization
support contained in P. For P equal to the primes up to y, these are the
words associated with y-smooth numbers. -/
def smoothWords (P : Finset ℕ) (L : ℕ) : Set BinWord :=
  {w | w.length = L ∧ (wordToNat w).factorization.support ⊆ P}

/-- Fewer than 2^(B+1) words of length L have associated numbers with prime
support contained in P, where B = |P| * (2 * log₂ L + 3).

The strict threshold B+1 is necessary because valid descriptions may have
length exactly B. The result uses Complexitylib's bound on the number of
objects of complexity below a given threshold. -/
theorem encard_smooth_words_lt
    (P : Finset ℕ) (L : ℕ)
    (h_primes : ∀ p ∈ P, Nat.Prime p) :
    (smoothWords P L).encard <
      (2 : ℕ∞) ^ (primeDescriptionBound P L + 1) := by
  have h_subset :
      smoothWords P L ⊆
        {w : BinWord |
          (primeDescriptionMethod P.toList).ecomplexity w <
            ((primeDescriptionBound P L + 1 : ℕ) : ℕ∞)} := by
    intro w hw
    change w.length = L ∧
      (wordToNat w).factorization.support ⊆ P at hw
    obtain ⟨hw_length, hw_support⟩ := hw
    have h_upper :=
      ecomplexity_le_primeDescriptionBound P w h_primes hw_support
    rw [hw_length] at h_upper
    exact lt_of_le_of_lt h_upper
      (ENat.natCast_lt_natCast.mpr
        (Nat.lt_succ_self (primeDescriptionBound P L)))
  exact (Set.encard_le_encard h_subset).trans_lt
    ((primeDescriptionMethod P.toList).encard_setOf_ecomplexity_lt
      (primeDescriptionBound P L + 1))

/-! ## 4. Application: escaping any fixed prime set -/

/-- At any length strictly exceeding the description bound, there exists a
word of that length whose associated number has a prime divisor outside P.
Incompressibility chooses the word after the method has been fixed. -/
theorem exists_word_with_prime_factor_outside
    (P : Finset ℕ) (L : ℕ)
    (h_primes : ∀ p ∈ P, Nat.Prime p)
    (h_length : primeDescriptionBound P L < L) :
    ∃ w : BinWord, w.length = L ∧
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ wordToNat w ∧ p ∉ P := by
  obtain ⟨w, hw, h_incomp⟩ :=
    exists_incompressible_word (primeDescriptionMethod P.toList) L
  have h_lt : primeDescriptionBound P w.length < L := by
    simpa only [hw] using h_length
  have h_high :
      (primeDescriptionBound P w.length : ℕ∞) <
        (primeDescriptionMethod P.toList).ecomplexity w :=
    lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr h_lt) h_incomp
  exact ⟨w, hw,
    exists_prime_factor_outside_of_high_complexity P w h_primes h_high⟩

/-- Every finite set consisting of primes omits some prime, directly from the
local reconstruction and complexity results. This is a corollary of the
extension, not an invocation of the existing infinitude theorem. -/
theorem exists_prime_outside_finset_by_incompressibility
    (P : Finset ℕ) (h_primes : ∀ p ∈ P, Nat.Prime p) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∉ P := by
  obtain ⟨L, hL⟩ := exists_compression_length P.card
  have h_length : primeDescriptionBound P L < L := by
    simpa only [primeDescriptionBound] using hL
  obtain ⟨w, hw, p, hp, hdvd, hnot⟩ :=
    exists_word_with_prime_factor_outside P L h_primes h_length
  exact ⟨p, hp, hnot⟩

end KolmogorovPrimes
