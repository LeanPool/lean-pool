/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Poly.Polynomial
import LeanPool.KPZDirectedLandscape.TASEP.Poly.Intervals2
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Probability.ConditionalProbability

/-! A nonzero backward difference forces an exact degree increment for its primitive. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem eq_of_eval_eq_on_integers {p q : Polynomial ℝ}
    (h : ∀ z : ℤ, p.eval (z : ℝ) = q.eval (z : ℝ)) : p = q := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Int.cast_injective (α := ℝ))).mono ?_
  rintro _ ⟨z, rfl⟩
  exact h z

open Classical in
private theorem backward_difference_natDegree_lt (q : Polynomial ℝ)
    (h : q.comp (X - C 1) - q ≠ 0) :
    (q.comp (X - C 1) - q).natDegree < q.natDegree := by
  have hd : (X - C 1 : Polynomial ℝ).natDegree = 1 := natDegree_X_sub_C 1
  have hc : (q.comp (X - C 1)).natDegree = q.natDegree := by
    rw [natDegree_comp, hd, mul_one]
  have hl : (q.comp (X - C 1)).leadingCoeff = q.leadingCoeff := by
    rw [leadingCoeff_comp (by rw [hd]; decide), (monic_X_sub_C 1).leadingCoeff, one_pow, mul_one]
  have hcoeff : (q.comp (X - C 1) - q).coeff q.natDegree = 0 := by
    rw [coeff_sub, ← hc, coeff_natDegree, hl, hc, coeff_natDegree, sub_self]
  have hle := natDegree_sub_le (q.comp (X - C 1)) q
  rw [hc, max_self] at hle
  refine lt_of_le_of_ne hle fun he => ?_
  rw [← he, coeff_natDegree, leadingCoeff_eq_zero] at hcoeff
  exact h hcoeff

open Classical in
/-- The anchored backward primitive of a nonzero polynomial has degree one higher. -/
theorem anchoredDifferenceInverse_polynomial_exact_degree (a : ℤ)
    (p : Polynomial ℝ) (hp : p ≠ 0) :
    ∃ q : Polynomial ℝ, q ≠ 0 ∧ q.natDegree = p.natDegree + 1 ∧
      ∀ z : ℤ, anchoredDifferenceInverse a (fun w : ℤ => p.eval (w : ℝ)) z = q.eval (z : ℝ) := by
  obtain ⟨q, hle, hq⟩ := anchoredDifferenceInverse_polynomial a p
  have he : q.comp (X - C 1) - q = p := by
    apply eq_of_eval_eq_on_integers
    intro z
    rw [eval_sub, eval_comp, eval_sub, eval_X, eval_C, ← Int.cast_one, ← Int.cast_sub,
      ← hq, ← hq, anchoredDifferenceInverse_sub]
  have hn : q ≠ 0 := by
    intro hz
    apply hp
    rw [← he, hz, zero_comp, sub_zero]
  have hlt : p.natDegree < q.natDegree := by
    rw [← he]
    exact backward_difference_natDegree_lt q (he ▸ hp)
  exact ⟨q, hn, by omega, hq⟩

end KPZDirectedLandscape.TASEP
