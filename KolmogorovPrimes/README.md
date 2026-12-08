# Infinitude of Primes via the Incompressibility Method in Lean 4

**Gabriel Resende Machado — INF2290 (2026.2), PUC-Rio.**

## Objective

Formalize a proof of the infinitude of prime numbers using the incompressibility method, following Exercise 9.1 of Schöning and Pruim's *Gems of Theoretical Computer Science*, Topic 9. The goal is to prove `Set.Infinite {p : ℕ | Nat.Prime p}` without using an existing infinitude-of-primes theorem to close the argument.

Assuming finitely many primes, a positive natural number can be reconstructed from a fixed list of prime factors and their exponents. For sufficiently long binary words, the encoded exponent list would be shorter than the word itself. A description method based on this reconstruction would therefore contradict the existence of an incompressible word for that same method.

## Active modules

| Module | Responsibility |
| --- | --- |
| `Basic.lean` | Binary representation and decoding, bit-sentinel embedding of arbitrary words, length bounds, and the incompressibility theorem from Complexitylib. |
| `SelfTerminatingCode.lean` | Elementary self-terminating code `bar`, its length, decoder and decoding correctness. |
| `InfinitudePrimes.lean` | Prime factorization, exponent encoding and decoding, description method, growth inequality, and the unconditional infinitude theorem. |
| `SmoothNumberComplexity.lean` | Experimental extension on restricted prime support, relative complexity and smooth-word cardinality. |
| `DependencyAudit.lean` | Build-time inspection of transitive proof dependencies, a Mathlib control check, and axiom validation. |

## Experimental extension (develop)

For a fixed finite set P of primes and a binary word w, the new module
generalizes reconstruction to the hypothesis that the support of the
factorization of wordToNat w is contained in P. It then establishes the
following results:

- A valid factorization-based description for every such word.
- Relative extended complexity at most B = |P| * (2 * floor(log2 L) + 3).
- A prime divisor outside P whenever relative complexity exceeds B.
- Fewer than 2^(B+1) length-L words with prime support restricted to P.
- An incompressibility-based witness of a prime outside any finite prime set.

The bound uses the total natural logarithm convention at L = 0. The
complexity is relative to the fixed decoder and can be infinite; the
cardinality bound is not a sharp smooth-number estimate. No mathematical
novelty or upstream-library acceptance is claimed.

Validate the extension in the pinned environment:

```bash
lake build KolmogorovPrimes.SmoothNumberComplexity
lake build
lake env lean KolmogorovPrimes/DependencyAudit.lean
```

The extension compiled successfully in the pinned environment (2,713 Lake jobs,
reported by the project author). The original infinitude proof is unchanged.
The dependency audit now includes the original target and all eight extension
theorems, with theorem-specific positive dependency checks, the original
forbidden-name list, an additional prohibition on using the project's original
infinitude theorem in the extension, and the standard axiom allowlist.
Successful execution of the extended audit remains to be confirmed.

## Current status

The source contains the unconditional theorem `KolmogorovPrimes.infinite_primes_by_incompressibility` and its supporting lemmas. The dependency audit has been added; successful compilation and the audit results must still be confirmed in the pinned Lean environment.

The older weak prime number theorem and iterated coding work is outside the revised scope and remains available in Git history. The existing report and presentation under `docs/` reflect the earlier scope and will be revised separately.

## Build

Install Lean and Lake through [elan](https://github.com/leanprover/elan); the version is pinned in `lean-toolchain`. From the directory containing `lakefile.toml`:

```bash
lake exe cache get
lake build
```

## Dependency audit

The root library imports `DependencyAudit.lean`, so the check runs when Lake elaborates that module. To run it explicitly, from this project directory:

```bash
lake build KolmogorovPrimes.InfinitudePrimes
lake env lean KolmogorovPrimes/DependencyAudit.lean
```

The audit inspects the types and bodies of reachable declarations, including opaque proof bodies, with a visited set. It checks that the Mathlib control theorem reaches `Nat.exists_infinite_primes`, rejects known Mathlib infinitude statements and aliases in the project's proof, confirms the intended factorization and incompressibility dependencies, and checks the axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`). Missing declarations or unexpected axioms fail the check. The file intentionally does not use the `module` header, to retain access to imported private declaration bodies.

This is a reproducible metaprogramming check against identified forbidden dependencies, not a theorem of absolute logical independence. Do not claim a successful audit until the command has actually completed successfully.

## References

- U. Schöning and R. Pruim, [*Gems of Theoretical Computer Science*, Topic 9](docs/references/schoning_topic9_kolmogorov_complexity.pdf), Springer, 1998.
- [Mathlib](https://github.com/leanprover-community/mathlib4).
- [Complexitylib](https://github.com/cslib-community/complexitylib).
