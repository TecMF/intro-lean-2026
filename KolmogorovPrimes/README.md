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
| `InfinitudePrimes.lean` | Exponent bounds, exponent list encoding and decoding, and total description length bound. |

## Current status

The foundational declarations and decoding correctness proofs are present. The extraction and reconstruction of prime factorizations, construction of the description method, growth inequality, and unconditional infinitude theorem remain to be formalized. A successful build of the existing declarations does not by itself establish the final theorem.

The older weak prime number theorem and iterated coding work is outside the revised scope and remains available in Git history. The existing report and presentation under `docs/` reflect the earlier scope and will be revised separately.

## Build

Install Lean and Lake through [elan](https://github.com/leanprover/elan); the version is pinned in `lean-toolchain`. From the directory containing `lakefile.toml`:

```bash
lake exe cache get
lake build
```

## References

- U. Schöning and R. Pruim, [*Gems of Theoretical Computer Science*, Topic 9](docs/references/schoning_topic9_kolmogorov_complexity.pdf), Springer, 1998.
- [Mathlib](https://github.com/leanprover-community/mathlib4).
- [Complexitylib](https://github.com/cslib-community/complexitylib).
