# Prime Factorization and Relative Kolmogorov Complexity in Lean 4

**Gabriel Resende Machado — INF2290 (2026.2), PUC-Rio.**

Smooth numbers and the infinitude of primes via the incompressibility method.

## Objective

Formalize, in Lean 4, a connection between prime factorization and relative Kolmogorov complexity. The construction starts from Exercise 9.1 of Schöning and Pruim's *Gems of Theoretical Computer Science*, Topic 9, which proves the infinitude of primes by incompressibility, and generalizes it to an arbitrary finite set of primes.

Each binary word is associated with a positive natural number through a sentinel bit. For a fixed finite set P of primes, the exponents of that number's factorization are written with a verified self-terminating code, and a fixed decoder reconstructs the word. Reconstruction only requires that P contain the prime factors of that particular number, not every prime. This local condition yields:

1. an upper bound B = |P| · (2 · ⌊log₂ L⌋ + 3) on the relative complexity of length-L words whose associated number has all its prime factors in P;
2. a prime divisor outside P for every word whose relative complexity exceeds B;
3. fewer than 2^(B+1) words of length L whose associated number has prime support contained in P.

The infinitude of primes, `Set.Infinite {p : ℕ | Nat.Prime p}`, follows as an application of the construction: if the primes were finite, the exponent list would describe every sufficiently long word in fewer bits than its length, contradicting the existence of an incompressible word for the same method. No existing infinitude-of-primes theorem is used to close the argument.

The contribution is a reusable, mechanically checked integration of arithmetic and descriptive complexity, not a new estimate for the distribution of primes.

## Active modules

| Module | Responsibility |
| --- | --- |
| `Basic.lean` | Binary representation and decoding, bit-sentinel embedding of arbitrary words, length bounds, and the incompressibility theorem from Complexitylib. |
| `SelfTerminatingCode.lean` | Elementary self-terminating code `bar`, its length, decoder and decoding correctness. |
| `InfinitudePrimes.lean` | Prime factorization, exponent encoding and decoding, description method, growth inequality, and the unconditional infinitude theorem. |
| `SmoothNumberComplexity.lean` | Restricted prime support: generalized reconstruction, relative complexity bound, prime factor outside a finite set, and cardinality of words with restricted prime support. |
| `DependencyAudit.lean` | Build-time inspection of transitive proof dependencies for all nine audited theorems, a Mathlib control check, and axiom validation. |

`Main.lean` defines the `kolmogorovprimes` executable, which only prints the project identification; the proofs are checked when the modules are elaborated.

## Restricted prime support

For a fixed finite set P of primes and a binary word w, `SmoothNumberComplexity.lean` replaces the hypothesis "P contains every prime" by the local hypothesis that the support of the factorization of `wordToNat w` is contained in P. It establishes the following theorems:

| Theorem | Statement |
| --- | --- |
| `reconstruct_extract_eq_self_of_support_subset` | The exponent list over P reconstructs n whenever the prime support of n is contained in P. |
| `decodePrimeWord_encode_of_support_subset` | The prime decoder inverts the prime encoder under the same condition. |
| `primeDescriptionMethod_produces_of_support_subset` | The encoded tape is a valid description of w for the fixed method. |
| `ecomplexity_le_primeDescriptionBound` | Relative extended complexity is at most B = `primeDescriptionBound P L`. |
| `exists_prime_factor_outside_of_high_complexity` | Relative complexity above B implies a prime divisor of `wordToNat w` outside P. |
| `encard_smooth_words_lt` | Fewer than 2^(B+1) length-L words have prime support restricted to P. |
| `exists_word_with_prime_factor_outside` | If B < L, some word of length L has a prime divisor outside P. |
| `exists_prime_outside_finset_by_incompressibility` | Every finite set of primes omits some prime. |

The bound uses the total `Nat.log2` convention at L = 0. The complexity is relative to the fixed decoder, not to a universal machine, and may be infinite for words the decoder cannot produce. The cardinality bound is conservative, not a sharp smooth-number estimate. The last theorem does not invoke the original infinitude theorem, whose proof is unchanged. No mathematical novelty or upstream-library acceptance is claimed.

## Current status

All modules compile in the pinned environment (see [Setup and build](#setup-and-build)). Building the extension alone runs 2,713 Lake jobs; the complete build, including the extended audit, runs 4,071 jobs. These counts are build tasks, not numbers of theorems.

The dependency audit passes for all nine targets: the original theorem `KolmogorovPrimes.infinite_primes_by_incompressibility` and the eight theorems listed above. For every target, Lean reports only `propext`, `Classical.choice` and `Quot.sound`; no target depends on `sorryAx`, on an identified Mathlib infinitude theorem or, for the extension, on the original infinitude theorem.

The article describing the formalization is in [docs/report](docs/report), and a Portuguese study guide covering every declaration is in [docs/study](docs/study). The older weak prime number theorem and iterated coding work is outside the current scope and remains available in Git history.

## Setup and build

The steps below reproduce the build from scratch on Linux, macOS or Windows through WSL 2. Run every command in a POSIX shell.

### 1. Prerequisites

- `git` and `curl`.
- About 12 GB of free disk space: about 8 GB for the project's `.lake` directory, 3 GB for the Lean toolchain in `~/.elan` and 0.5 GB for the Mathlib cache in `~/.cache/mathlib`.
- A network connection for the first build, to download the toolchain, the dependencies and the precompiled Mathlib cache.
- On Windows, use WSL 2 with a Linux distribution and follow the Linux steps inside it.

The environment is fully pinned; the files `lean-toolchain` and `lake-manifest.json` are the source of truth:

| Component | Version or revision |
| --- | --- |
| Lean and Lake | `leanprover/lean4:v4.36.0-rc2` |
| Complexitylib | `fc70c51eddf647ccd145be50dde5c192c6e8bb12` |
| CSLib | `bbd24fa3168878912552ee490c57775f5013e52d` |
| Mathlib | `69552756cd8a2d2d48763cf7279fd814d6a1224d` |

### 2. Install elan

[elan](https://github.com/leanprover/elan) installs Lean and Lake and selects the version requested by each project's `lean-toolchain` file.

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o elan-init.sh
sh elan-init.sh -y --default-toolchain none
rm elan-init.sh
source "$HOME/.elan/env"
elan --version
```

`--default-toolchain none` avoids installing an unrelated default version. The installer adds `~/.elan/bin` to the shell profile; `source` makes it available in the current shell. If `elan` is already installed, skip this step.

### 3. Clone the repository

The restricted-prime-support extension is on the `develop` branch.

```bash
git clone --branch develop https://github.com/gabrielrmachado/intro-lean-2026.git
cd intro-lean-2026/KolmogorovPrimes
```

All remaining commands are run from this directory, which contains `lakefile.toml`.

### 4. Install the pinned toolchain

```bash
lean --version
```

On the first call, elan downloads the version in `lean-toolchain`. The output must report `Lean (version 4.36.0-rc2, ...)`.

### 5. Download the dependencies and the Mathlib cache

```bash
lake exe cache get
```

Lake first clones the dependencies at the revisions recorded in `lake-manifest.json` into `.lake/packages`, then `cache get` downloads precompiled Mathlib files. Without the cache, Mathlib is compiled locally, which takes much longer.

Do not run `lake update`. `lakefile.toml` requests Complexitylib at `rev = "main"`; `lake update` would move it, and transitively CSLib and Mathlib, to their latest revisions, which may require a different Lean version and break the build.

### 6. Build and check the proofs

```bash
lake build
```

This elaborates every module, so a successful build means Lean's kernel accepted all proofs. Because the root module imports `DependencyAudit.lean`, the build also runs the dependency audit and prints its messages (see [Dependency audit](#dependency-audit)). The build ends with `Build completed successfully (4071 jobs).` With the Mathlib cache, it takes a few minutes on a typical machine.

Warnings of the form ``imports `Mathlib...` from package `mathlib`, which is designed for use with the module system`` are expected and harmless: the project files do not use the `module` header, and `DependencyAudit.lean` must not use it (see [Dependency audit](#dependency-audit)).

To build only one module, name it, for example `lake build KolmogorovPrimes.SmoothNumberComplexity`.

Optionally, run the executable:

```bash
lake exe kolmogorovprimes
```

Lake first replays the build messages and then prints `KolmogorovPrimes: infinitude of primes via incompressibility.`

### 7. Troubleshooting

- `lake` or `lean` not found: run `source "$HOME/.elan/env"` or open a new shell.
- A different Lean version is reported: run the commands from the `KolmogorovPrimes` directory, so that its `lean-toolchain` is used, and check that no `elan override` is set (`elan show`).
- Mathlib is compiled from source: the cache download failed or was skipped. Run `lake exe cache get` again before `lake build`.
- Dependencies were modified accidentally, for example by `lake update`: restore the pinned files and rebuild from a clean state.

  ```bash
  git checkout -- lake-manifest.json lakefile.toml lean-toolchain
  rm -rf .lake
  lake exe cache get
  lake build
  ```

### 8. Editor (optional)

Install [VS Code](https://code.visualstudio.com/) with the `lean4` extension (`leanprover.lean4`) and open the `KolmogorovPrimes` folder, not the repository root, so that the extension finds `lakefile.toml`. Run step 5 before opening the Lean files to avoid compiling Mathlib in the editor.

### 9. Build the report (optional)

The article in `docs/report` uses the bundled `acmart` class (`docs/report/config`), `abntex2cite`, Libertine, newtx, Inconsolata and `latexmk`. A full TeX Live installation provides everything:

```bash
# Debian/Ubuntu
sudo apt install texlive-full latexmk
# Fedora
sudo dnf install texlive-scheme-full latexmk
# macOS
brew install --cask mactex
```

For a smaller installation, these packages are sufficient:

```bash
# Debian/Ubuntu
sudo apt install texlive-latex-recommended texlive-latex-extra texlive-fonts-recommended \
  texlive-fonts-extra texlive-publishers texlive-bibtex-extra latexmk
# Fedora
sudo dnf install texlive-scheme-basic texlive-collection-latexrecommended \
  texlive-collection-latexextra texlive-collection-fontsrecommended \
  texlive-collection-fontsextra texlive-collection-publishers latexmk
```

Then compile from the report directory:

```bash
cd docs/report
latexmk -pdf main.tex
```

The output is `docs/report/main.pdf`. Without `latexmk`, run `pdflatex main`, `bibtex main`, `pdflatex main`, `pdflatex main`. See [docs/report/README.md](docs/report/README.md) for the report structure.

## Dependency audit

The root library imports `DependencyAudit.lean`, so the check runs when Lake elaborates that module. To run it explicitly, after `lake build`, from this project directory:

```bash
lake env lean KolmogorovPrimes/DependencyAudit.lean
```

The audit inspects the types and bodies of reachable declarations, including opaque proof bodies, with a visited set. It checks that the Mathlib control theorem reaches `Nat.exists_infinite_primes`, rejects known Mathlib infinitude statements and aliases in the project's proof, confirms the intended factorization and incompressibility dependencies, and checks the axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`). Each of the eight extension theorems is audited separately with its own required dependencies, and must also avoid the project's original infinitude theorem. Missing declarations or unexpected axioms fail the check. The file intentionally does not use the `module` header, to retain access to imported private declaration bodies.

A successful run prints, among the `#print axioms` output:

```text
Control passed: the existing Mathlib proof was detected.
Dependency audit passed: 9170 declarations inspected.
No listed Mathlib infinitude theorem occurs in the dependency closure.
The intended factorization and incompressibility results were detected.
Axioms reported by Lean: [propext, Classical.choice, Quot.sound]
Extension audit passed: KolmogorovPrimes.reconstruct_extract_eq_self_of_support_subset; 5378 declarations inspected.
...
Restricted-prime-support extension: all eight dependency audits passed.
```

A failure is reported as an error and the command exits with a nonzero status. The declaration counts depend on the pinned library revisions.

This is a reproducible metaprogramming check against identified forbidden dependencies, not a theorem of absolute logical independence.

## References

- U. Schöning and R. Pruim, [*Gems of Theoretical Computer Science*, Topic 9](docs/references/schoning_topic9_kolmogorov_complexity.pdf), Springer, 1998.
- [Mathlib](https://github.com/leanprover-community/mathlib4).
- [Complexitylib](https://github.com/cslib-community/complexitylib).
- [CSLib](https://github.com/leanprover/cslib).
