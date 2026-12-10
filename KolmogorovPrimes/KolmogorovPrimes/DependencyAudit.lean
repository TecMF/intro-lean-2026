import KolmogorovPrimes.SmoothNumberComplexity
import Lean

/-!
# Transitive Dependency Audit

This metaprogram inspects the elaborated proof of
`KolmogorovPrimes.infinite_primes_by_incompressibility`. It traverses reachable
declaration types, available bodies, and inductive/recursor dependencies,
rejects the listed Mathlib infinitude-of-primes results, and checks that the
intended factorization and incompressibility results occur in the closure.
It also checks the axiom allowlist, including a separate check using Lean's
own axiom collector.

The file deliberately omits the `module` header so that the audit can access
imported proof bodies rather than only their public signatures. A control
check must detect the existing Euclidean proof in Mathlib. This is a
reproducible check against identified dependencies, not a theorem of logical
independence or a test of every mathematically equivalent proposition.
The extension on restricted prime support is also audited theorem by theorem.
Run `lake env lean KolmogorovPrimes/DependencyAudit.lean` after building the
mathematical modules to repeat the audit.
-/

open Lean

namespace KolmogorovPrimes.DependencyAudit

/-- Standard classical axioms permitted by the audit; other axioms, including `sorryAx`, are rejected. -/
private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

/-- Identified Mathlib infinitude-of-primes declarations and aliases to reject in the target's dependency closure. -/
private def forbidden : List Name :=
  [`Nat.exists_infinite_primes,
   `Nat.not_bddAbove_setOfPred_prime,
   `Nat.infinite_setOfPred_prime,
   `Nat.Primes.infinite,
   `Nat.not_bddAbove_setOf_prime,
   `Nat.infinite_setOf_prime]

/--
Collects the constants referenced in a declaration's type and available
body (including opaque bodies). For inductive types and recursors, also
includes the associated constructors, inductive names and recursor rules.
-/
private def directDependencies (info : ConstantInfo) : List Name :=
  let typeDeps := info.type.getUsedConstants.toList
  let valueDeps :=
    match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstants.toList
    | none => []
  let extraDeps :=
    match info with
    | .inductInfo val => val.all ++ val.ctors
    | .recInfo val =>
      val.all ++ val.rules.flatMap (fun rule =>
        rule.ctor :: rule.rhs.getUsedConstants.toList)
    | _ => []
  typeDeps ++ valueDeps ++ extraDeps

/--
Traverses the reachable declaration graph from the pending list `todo`.
The visited set `seen` prevents repeated visits and handles cycles between
inductive types, constructors and recursors. Missing declarations and
axioms outside the allowlist cause an error rather than being silently
skipped. On success, returns the set of visited names.
-/
private partial def collectDependencies
    (env : Lean.Kernel.Environment)
    (todo : List Name)
    (seen : Std.HashSet Name) : Except String (Std.HashSet Name) := do
  match todo with
  | [] => return seen
  | name :: rest =>
    if seen.contains name then
      collectDependencies env rest seen
    else
      match env.find? name with
      | none => throw s!"Cannot inspect declaration: {name}"
      | some info =>
        if let .axiomInfo _ := info then
          unless allowedAxioms.contains name do
            throw s!"Unexpected axiom or unavailable proof body: {name}"
        collectDependencies env
          (directDependencies info ++ rest) (seen.insert name)

-- Informational report produced by Lean itself.
#print axioms KolmogorovPrimes.infinite_primes_by_incompressibility

-- Execute the audit at elaboration time; a failed condition is a build error.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let kernelEnv := env.toKernelEnv
  let target := `KolmogorovPrimes.infinite_primes_by_incompressibility
  let control := `Nat.infinite_setOfPred_prime

  -- Control: the Mathlib proof must lead to Euclid's infinitude theorem.
  let controlDeps ←
    match collectDependencies kernelEnv [control] {} with
    | .ok deps => pure deps
    | .error msg => throwError "Control audit failed: {msg}"
  unless controlDeps.contains `Nat.exists_infinite_primes do
    throwError "Control audit failed: Euclid's theorem was not detected."
  logInfo "Control passed: the existing Mathlib proof was detected."

  -- Check the actual proof and all its reachable declarations.
  let deps ←
    match collectDependencies kernelEnv [target] {} with
    | .ok result => pure result
    | .error msg => throwError "Dependency audit failed: {msg}"
  for name in forbidden do
    if deps.contains name then
      throwError "Forbidden dependency in {target}: {name}"

  -- Positive checks: the intended mathematical ingredients must occur in the closure.
  let required : List Name :=
    [`Nat.prod_factorization_pow_eq_self,
     `Cslib.Kolmogorov.DescriptionMethod.exists_length_eq_le_ecomplexity,
     `Cslib.Kolmogorov.DescriptionMethod.ecomplexity_le_length]
  for name in required do
    unless deps.contains name do
      throwError "Expected dependency not found: {name}"

  -- Independent check with Lean's own transitive axiom collector.
  let axioms ← Lean.collectAxioms target
  for name in axioms do
    unless allowedAxioms.contains name do
      throwError "Unexpected axiom in {target}: {name}"

  logInfo m!"Dependency audit passed: {deps.size} declarations inspected."
  logInfo "No listed Mathlib infinitude theorem occurs in the dependency closure."
  logInfo "The intended factorization and incompressibility results were detected."
  logInfo m!"Axioms reported by Lean: {axioms.toList}"

/-! ## Restricted-prime-support extension

Audit every theorem separately. In addition to the original forbidden list,
reject the project's original infinitude theorem: the extension must not
derive its conclusions by reusing that theorem. Required dependencies vary
with the role of each theorem. The cardinality theorem must reach the
counting result in Complexitylib, whereas the two existence corollaries
must reach the incompressible-word existence result.
-/

#print axioms KolmogorovPrimes.encard_smooth_words_lt
#print axioms KolmogorovPrimes.exists_prime_outside_finset_by_incompressibility

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let kernelEnv := env.toKernelEnv

  let factorization := `Nat.prod_factorization_pow_eq_self
  let upperBound :=
    `Cslib.Kolmogorov.DescriptionMethod.ecomplexity_le_length
  let counting :=
    `Cslib.Kolmogorov.DescriptionMethod.encard_setOf_ecomplexity_lt
  let existence :=
    `Cslib.Kolmogorov.DescriptionMethod.exists_length_eq_le_ecomplexity

  let targets : List (Name × List Name) :=
    [(`KolmogorovPrimes.reconstruct_extract_eq_self_of_support_subset,
        [factorization]),
     (`KolmogorovPrimes.decodePrimeWord_encode_of_support_subset,
        [factorization, `KolmogorovPrimes.decodeExponents_encode,
         `KolmogorovPrimes.bin_wordToNat]),
     (`KolmogorovPrimes.primeDescriptionMethod_produces_of_support_subset,
        [factorization, `KolmogorovPrimes.decodePrimeWord_encode_of_support_subset]),
     (`KolmogorovPrimes.ecomplexity_le_primeDescriptionBound,
        [factorization, upperBound, `KolmogorovPrimes.primeEncode_length]),
     (`KolmogorovPrimes.exists_prime_factor_outside_of_high_complexity,
        [factorization, upperBound,
         `KolmogorovPrimes.ecomplexity_le_primeDescriptionBound]),
     (`KolmogorovPrimes.encard_smooth_words_lt,
        [factorization, upperBound, counting,
         `KolmogorovPrimes.ecomplexity_le_primeDescriptionBound]),
     (`KolmogorovPrimes.exists_word_with_prime_factor_outside,
        [factorization, upperBound, existence,
         `KolmogorovPrimes.exists_prime_factor_outside_of_high_complexity]),
     (`KolmogorovPrimes.exists_prime_outside_finset_by_incompressibility,
        [factorization, upperBound, existence,
         `KolmogorovPrimes.exists_word_with_prime_factor_outside,
         `KolmogorovPrimes.exists_compression_length])]

  let extensionForbidden :=
    `KolmogorovPrimes.infinite_primes_by_incompressibility :: forbidden

  for (target, required) in targets do
    let deps ←
      match collectDependencies kernelEnv [target] {} with
      | .ok result => pure result
      | .error msg => throwError "Extension audit failed for {target}: {msg}"
    for name in extensionForbidden do
      if deps.contains name then
        throwError "Forbidden dependency in {target}: {name}"
    for name in required do
      unless deps.contains name do
        throwError "Expected dependency not found in {target}: {name}"
    let axioms ← Lean.collectAxioms target
    for name in axioms do
      unless allowedAxioms.contains name do
        throwError "Unexpected axiom in {target}: {name}"
    logInfo m!"Extension audit passed: {target}; {deps.size} declarations inspected."
    logInfo m!"Axioms reported by Lean: {axioms.toList}"

  logInfo "Restricted-prime-support extension: all eight dependency audits passed."

end KolmogorovPrimes.DependencyAudit
