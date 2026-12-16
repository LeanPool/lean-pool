/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Switch.GeneratedExpressions
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Geometry.LogDifferential.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Valuative domination lemma (statement)

A generated chart dominates the rational charts for a single valuation, with
a strictness clause. The proof eliminates the variables one at a time using
the general rational linear change of variables and the dlog isometry.

Informal reading: work in a field `K` of characteristic zero with a tuple
`x` algebraically independent over ℚ and a volume functional `ℓ` on
differentials, normalized so `dx` has volume one. Given a valuation
(trivial on ℚ) and a finite set `S` of tests in ℚ(`x`), there is a generated
expression `j` dominating all logarithmic Jacobians (`ℓ` applied to the
tuple of logarithmic differentials) of tuples `f` of elements of `S`.
The comparison is by the multiplicative valuation. And it is strict if
every entry of `f` is a unit but some nonzero test is not.
-/

@[expose] public section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open KaehlerDifferential OAI.NumberTheory.Vojta.Geometry

/-- The local criterion for domination of the test data at valuation rings. -/
def ValuativeDominationCriterion : Prop :=
  ∀ {K I : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    (O : ValuationSubring K) (_ : ∀ q, algebraMap ℚ K q ∈ O)
    (x : I → K) (ℓ : Ω[K⁄ℚ] [⋀^I]→ₗ[K] K) (_ : ℓ (D ℚ K ∘ x) = 1)
    (S : Finset K) (_ : ∀ t ∈ S, t ∈ IntermediateField.adjoin ℚ (Set.range x)),
    ∃ (j : K) (l : Multiset ℕ), Generated x j l ∧
      ∀ f : I → K, (∀ i, f i ∈ S) →
        O.valuation (ℓ (dlog ℚ ∘ f)) ≤ O.valuation j ∧
        ((∀ i, O.valuation (f i) = 1) → (∃ t ∈ S, t ≠ 0 ∧ O.valuation t ≠ 1) →
          O.valuation (ℓ (dlog ℚ ∘ f)) < O.valuation j)

end OAI.NumberTheory.Vojta.Unbounded.Switch
