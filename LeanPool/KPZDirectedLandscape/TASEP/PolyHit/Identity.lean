/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-! Uniqueness of a real polynomial from its values on an integer left half-line. -/

public section

namespace KPZDirectedLandscape.TASEP

theorem polyHit_polynomial_eq_of_eval_eq_on_Iic (p q : Polynomial ℝ) (a : ℤ)
    (h : ∀ z : ℤ, z ≤ a → p.eval (z : ℝ) = q.eval (z : ℝ)) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine ((Set.Iic_infinite a).image (Int.cast_injective (α := ℝ)).injOn).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

end KPZDirectedLandscape.TASEP
