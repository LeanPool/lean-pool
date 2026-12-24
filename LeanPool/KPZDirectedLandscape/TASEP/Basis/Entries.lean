/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Basis.Transfer2
import Mathlib.Probability.ConditionalProbability

/-! Entrywise convergence of the signed layer kernel on expanding finite rectangles. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology Matrix

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem continuous_bfps_kernel_with_inverse {N : ℕ} (t : ℝ) (y : Config N)
    (a b : Fin N × ℤ) :
    Continuous (bfpsKernelWithInverse t y a b) := by
  unfold bfpsKernelWithInverse
  refine continuous_const.add (continuous_finsetSum _ fun j _ => continuous_const.mul ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun i _ => (continuous_id.matrix_elem j i).mul continuous_const

open Classical in
theorem eventually_rectangle_kernel_close {N : ℕ} (t : ℝ≥0) (y : Config N)
    {L : ℤ} (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ))
    (a b : Fin N × ℤ) (ha : L ≤ a.2) (hb : L ≤ b.2) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ U : ℤ in atTop,
      ∃ (haU : a.2 ≤ U) (hbU : b.2 ≤ U),
        let D : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ := 1 - rectangleW
        ∃ (hD : D.det ≠ 0)
          (hM : ((rectangleB * D⁻¹) * rectangleC (bfpsTerminal t y)).det ≠ 0),
          |signedLayerKernel rectangleB (rectangleC (bfpsTerminal t y)) D hD hM
                (a.1, ⟨a.2, Finset.mem_Icc.mpr ⟨ha, haU⟩⟩)
                (b.1, ⟨b.2, Finset.mem_Icc.mpr ⟨hb, hbU⟩⟩) -
            (2 : ℝ) ^ (a.2 - b.2) * biorthogonalKernel t y a b| < δ := by
  have ht := (continuous_bfps_kernel_with_inverse t y a b).continuousAt.tendsto.comp
    (tendsto_bfps_rebasedMoment_inverse t y L hL)
  rw [bfps_kernel_at_inverse_limit] at ht
  have hclose := Metric.tendsto_nhds.mp ht δ hδ
  filter_upwards [eventually_ge_atTop a.2, eventually_ge_atTop b.2,
    bfps_eventually_rectangle_moment_det_ne_zero t y L hL, hclose] with U haU hbU hM hU
  refine ⟨haU, hbU, bfps_rectangle_transfer_det_ne_zero N L U, hM, ?_⟩
  rw [bfps_signed_layer_eq_rebased_entry t y hL]
  exact (Real.dist_eq _ _).symm.trans_lt hU

end KPZDirectedLandscape.TASEP
