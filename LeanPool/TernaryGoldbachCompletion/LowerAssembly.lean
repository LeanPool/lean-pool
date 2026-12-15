/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.BinaryStatement
public import LeanPool.TernaryGoldbachCompletion.LowerCutoff
public import LeanPool.TernaryGoldbachCompletion.LowerModel

/-! # LowerAssembly

Part of the certified ternary Goldbach development. -/

@[expose] public section

open MeasureTheory Real TernaryGoldbach GoldbachEnergy GoldbachRoute
namespace GoldbachFinite

theorem ternary_from_two_e19 (rh : RiemannHypothesis)
    (bg : BinaryGoldbachUpTo 564383557524)
    (hmin : ∀ N : ℕ, Odd N → 2 * 10 ^ 19 ≤ N →
      ∀ u ∈ minorArcs N, ‖wave N u‖ ≤ 0.315 * N / Real.log N)
    (hmaj : ∀ N : ℕ, Odd N → 2 * 10 ^ 19 ≤ N →
      (restrictedModel N).re - 0.005 * (N : ℝ) ^ 2 ≤
        (∫ u in Set.Ioc (0 : ℝ) 1 \ minorArcs N, integrand N u).re) : Statement := by
  apply statement_of_upTo_of_from (through_two_e19_of_rh rh bg)
  exact fun N hodd hn => primes_from_two_e19_comparison hodd hn (hmin N hodd hn) (hmaj N hodd hn)
end GoldbachFinite
