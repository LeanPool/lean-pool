/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.BinaryStatement
public import LeanPool.TernaryGoldbachCompletion.PrimeInterval
public import LeanPool.TernaryGoldbachCompletion.LowerPrefix
public import LeanPool.TernaryGoldbachCompletion.RouteOnArcs

/-! # FiniteGaussian

Part of the certified ternary Goldbach development. -/

@[expose] public section

open TernaryGoldbach
namespace GoldbachFinite

theorem through_1e20_of_rh (rh : RiemannHypothesis)
    (bg : BinaryGoldbachUpTo 1262000000002) : TernaryGoldbachUpTo (10 ^ 20) := by
  apply through_1e20_gaussian _ bg
  intro x hx hX
  exact Explicit.exists_prime_in_sqrt_interval rh (by norm_num at hx ⊢; exact hx)
    (hX.trans (by norm_num))

theorem ternary_on_rational_arcs (rh : RiemannHypothesis)
    (bg : BinaryGoldbachUpTo 1262000000002)
    (arcs : ∀ N : ℕ, Odd N → 10 ^ 20 ≤ N →
      GoldbachRoute.CentralExpansion N ∧ GoldbachRoute.TwistedEstimate N) : Statement :=
  statement_of_upTo_of_from (through_1e20_of_rh rh bg) (GoldbachRoute.large_on_rational_arcs arcs)

theorem ternary_of_pointwise (rh : RiemannHypothesis)
    (bg : BinaryGoldbachUpTo 1262000000002)
    (arcs : ∀ N : ℕ, Odd N → 10 ^ 20 ≤ N →
      GoldbachRoute.CentralExpansion N ∧ GoldbachRoute.MinorEstimate N) : Statement :=
  statement_of_upTo_of_from (through_1e20_of_rh rh bg) (GoldbachRoute.large_of_pointwise arcs)

end GoldbachFinite
