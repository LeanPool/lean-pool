/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Normalization and absolute convergence of the Fredholm series

The empty tuple has mass one, so the zeroth term is one. At every order the
integral of the minor norm gives a bound for the norm of the signed term.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace KPZDirectedLandscape.Fredholm

theorem term_zero {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    {μ : Measure X} [SigmaFinite μ] (K : Kernel 𝕜 μ) : term K 0 = 1 := by
  simp only [term, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, one_mul, minor,
    Matrix.det_isEmpty, integral_const, tupleMeasure, measureReal_def, Measure.pi_empty_univ,
    ENNReal.toReal_one, one_smul]

theorem summable_norm_term {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    {μ : Measure X} [SigmaFinite μ] (K : Kernel 𝕜 μ) : Summable (fun k => ‖term K k‖) := by
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg (term K k)) ?_
    K.property.summable_abs_integrals
  intro k
  have hfactorial : 0 ≤ (k.factorial : ℝ) :=
    Nat.cast_nonneg _
  have hnorm : ‖(k.factorial : 𝕜)‖ = (k.factorial : ℝ) := by
    rw [← RCLike.ofReal_natCast, RCLike.norm_ofReal, abs_of_nonneg hfactorial]
  simp only [term, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, hnorm,
    div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) hfactorial

end KPZDirectedLandscape.Fredholm
