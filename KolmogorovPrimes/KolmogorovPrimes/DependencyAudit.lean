import KolmogorovPrimes.InfinitudePrimes
import Lean

/-!
# Dependency audit

This file is deliberately a non-`module` Lean file: the audit needs the
private bodies of imported declarations, not only their public signatures.
It checks the transitive dependencies of the actual elaborated proof.

This is a metaprogramming check, not a theorem of logical independence.
It rejects known Mathlib infinitude-of-primes results and unexpected axioms.
The control check must detect the existing Euclidean proof in Mathlib.
-/

open Lean

namespace KolmogorovPrimes.DependencyAudit

/-- Axioms permitted by this project's audit policy. -/
private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

/-- Known Mathlib statements of infinitude of the primes and their aliases. -/
private def forbidden : List Name :=
  [`Nat.exists_infinite_primes,
   `Nat.not_bddAbove_setOfPred_prime,
   `Nat.infinite_setOfPred_prime,
   `Nat.Primes.infinite,
   `Nat.not_bddAbove_setOf_prime,
   `Nat.infinite_setOf_prime]

/-- Constants referenced by a declaration's type and implementation. -/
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
Traverse the dependency graph. The visited set prevents repeated work
and cycles between inductive types, constructors and recursors.
Missing declarations and unexpected axioms are errors, not silent skips.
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

-- The commands below fail compilation when an audit condition is violated.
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

  -- Positive checks: these intended ingredients must really be used.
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

end KolmogorovPrimes.DependencyAudit
