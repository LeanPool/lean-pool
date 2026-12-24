/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.QPower.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Pascal

/-! Polynomial representatives for the normalized extended walk rewards in MQR (2.22). -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem polyHit_qBar_polynomial (m : ℕ+) (w : ℤ) :
    ∃ p : Polynomial ℝ, ∀ z : ℤ, qBar m w z = (2 : ℝ) ^ z * p.eval (z : ℝ) := by
  refine ⟨Polynomial.C ((2 : ℝ) ^ (-w)) *
    (polyChoosePolynomial (m.val - 1)).comp
      (Polynomial.C (↑(w - 1) : ℝ) - Polynomial.X), fun z => ?_⟩
  have harg : ((w - 1 : ℤ) : ℝ) - (z : ℝ) = ((w - z - 1 : ℤ) : ℝ) := by
    rw [← Int.cast_sub, sub_right_comm w 1 z]
  simp only [qBar, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, harg, eval_polyChoosePolynomial_intCast]
  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_eq_add_neg]

end KPZDirectedLandscape.TASEP
