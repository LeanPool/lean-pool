/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Probability.ConditionalProbability

/-! A nonzero power of a forward transfer requires a sufficient gap between its levels. -/

public section

namespace KPZDirectedLandscape.TASEP

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

open Classical in
/-- Each multiplication by a forward transfer consumes at least one level. -/
theorem forward_matrix_pow_eq_zero_of_level_gap {γ : Type*} [Fintype γ] [DecidableEq γ]
    {r : ℕ} (level : γ → Fin r) (W : Matrix γ γ ℝ)
    (hW : ∀ a b, W a b ≠ 0 → level a < level b) (k : ℕ) (a b : γ)
    (hgap : (level b).val < (level a).val + k) : (W ^ k) a b = 0 := by
  induction k generalizing a with
  | zero =>
      have hab : a ≠ b := by
        rintro rfl
        exact (Nat.lt_irrefl _) hgap
      rw [pow_zero, Matrix.one_apply_ne hab]
  | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hac : W a c = 0
      · rw [hac, zero_mul]
      · have hlt : (level a).val < (level c).val := hW a c hac
        rw [ih c (by omega), mul_zero]

end KPZDirectedLandscape.TASEP
