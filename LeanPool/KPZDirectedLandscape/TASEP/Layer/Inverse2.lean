/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Layer.PathForward2
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import LeanPool.KPZDirectedLandscape.TASEP.Layer.Inverse
import Mathlib.Probability.ConditionalProbability

/-! The inverse of the finite forward transfer, as in BFPS (3.36)–(3.37). -/

public section

namespace KPZDirectedLandscape.TASEP

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

open Classical in
/-- Strictly forward transfers give a finite geometric inverse with positive coefficients. -/
theorem forward_matrix_inverse {γ : Type*} [Fintype γ] [DecidableEq γ]
    {r : ℕ} (level : γ → Fin r) (W : Matrix γ γ ℝ)
    (hW : ∀ a b, W a b ≠ 0 → level a < level b) :
    (1 - W).det ≠ 0 ∧ (1 - W)⁻¹ = ∑ k ∈ Finset.range r, W ^ k := by
  have hpow := forward_matrix_pow_eq_zero level W hW
  have hdet := forward_matrix_det_ne_zero_of_pow_eq_zero W r hpow
  exact ⟨hdet, left_inv_eq_right_inv
    (Matrix.nonsing_inv_mul (1 - W) (isUnit_iff_ne_zero.mpr hdet))
    (forward_matrix_mul_geom_sum W r hpow)⟩

open Classical in
/-- An inverse entry is the empty-path contribution and the sum of products along
paths of lengths one through `r - 1`. -/
theorem forward_matrix_inverse_apply {γ : Type*} [Fintype γ] [DecidableEq γ]
    {r : ℕ} (level : γ → Fin r) (W : Matrix γ γ ℝ)
    (hW : ∀ a b, W a b ≠ 0 → level a < level b) (a b : γ) :
    ((1 - W)⁻¹) a b = (1 : Matrix γ γ ℝ) a b +
      ∑ k ∈ Finset.range (r - 1), ∑ path : Fin k → γ, layerPathWeight W k a b path := by
  cases r with
  | zero => exact Fin.elim0 (level a)
  | succ r =>
      rw [(forward_matrix_inverse level W hW).2, Matrix.sum_apply, Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, pow_zero, layer_matrix_pow_succ_apply, add_comm]

end KPZDirectedLandscape.TASEP
