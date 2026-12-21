/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import LeanPool.KPZDirectedLandscape.TASEP.Layer.PathForward
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ConditionalProbability

/-! Nilpotence and the entrywise ordered path expansion for transfers. -/

public section

namespace KPZDirectedLandscape.TASEP

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

open Classical in
/-- There is no nonzero transfer through as many steps as there are available levels. -/
theorem forward_matrix_pow_eq_zero {γ : Type*} [Fintype γ] [DecidableEq γ]
    {r : ℕ} (level : γ → Fin r) (W : Matrix γ γ ℝ)
    (hW : ∀ a b, W a b ≠ 0 → level a < level b) : W ^ r = 0 := by
  ext a b
  exact forward_matrix_pow_eq_zero_of_level_gap level W hW r a b
    ((level b).isLt.trans_le (Nat.le_add_left r (level a).val))

open Classical in
/-- The product of successive edge weights from `a` to `b` through the indicated sites,
in their indexed order. -/
@[expose] def layerPathWeight {γ : Type*} (W : Matrix γ γ ℝ) :
    (k : ℕ) → γ → γ → (Fin k → γ) → ℝ
  | 0, a, b, _ => W a b
  | k + 1, a, b, path => W a (path 0) * layerPathWeight W k (path 0) b (Fin.tail path)

open Classical in
/-- A positive matrix power sums the ordered products through all intermediate sites. -/
theorem layer_matrix_pow_succ_apply {γ : Type*} [Fintype γ] [DecidableEq γ]
    (W : Matrix γ γ ℝ) (k : ℕ) (a b : γ) :
    (W ^ (k + 1)) a b = ∑ path : Fin k → γ, layerPathWeight W k a b path := by
  induction k generalizing a with
  | zero => simp [layerPathWeight]
  | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      simp_rw [ih, Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Fin.consEquiv (fun _ => γ)) _ _ (by
        rintro ⟨c, path⟩
        simp [Fin.consEquiv, layerPathWeight])

end KPZDirectedLandscape.TASEP
