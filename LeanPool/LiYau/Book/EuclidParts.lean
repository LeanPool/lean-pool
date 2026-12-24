/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Parts

/-! # Integration by parts for smooth coefficients against compact Lipschitz tests -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal ContDiff
namespace LiYau.Book
noncomputable section
namespace Euclidean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F φ : E → ℝ} {S : Set E} {x y : E}
variable {K : ℝ≥0}

theorem gradient_mem (l : LipschitzWith K F) (k : HasCompactSupport F) :
    MemLp (gradient F) 2 := by
  have m : Measurable (gradient F) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ _)
  refine (memLp_indicator_const 2 k.isCompact.measurableSet.nullMeasurableSet
    (K : ℝ) (.inr k.isCompact.measure_lt_top.ne)).mono' m.aestronglyMeasurable ?_
  filter_upwards with x
  by_cases h : x ∈ tsupport F
  · rw [indicator_of_mem h,gradient,LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ l
  simp [indicator_of_notMem h,gradient,fderiv_of_notMem_tsupport ℝ h]

theorem parts (l : LipschitzWith K F) (k : HasCompactSupport F)
    (c : ContDiff ℝ 1 φ) (w : E) :
    (∫ x, lineDeriv ℝ φ x w * F x) =
      -(∫ x, φ x * inner ℝ w (gradient F x)) := by
  obtain ⟨r,i⟩ := k.isCompact.isBounded.subset_ball (0:E)
  obtain ⟨L,h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:E) r) (c.locallyLipschitz.locallyLipschitzOn)
  obtain ⟨g,b,e⟩ := h.extend_real
  rw [← integral_neg]
  refine Eq.trans ?_ ((b.integral_lineDeriv_mul_eq (μ := volume) l k w).trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    by_cases q : x ∈ tsupport F
    · have j : φ =ᶠ[𝓝 x] g := by
        filter_upwards [isOpen_ball.mem_nhds (i q)] with y a
        exact e (ball_subset_closedBall a)
      rw [j.lineDeriv_eq]
    simp [image_eq_zero_of_notMem_tsupport q]
  apply integral_congr_ae
  filter_upwards [l.ae_differentiableAt] with x hx
  rw [← grad_line hx,inner_neg_right,real_inner_comm w]
  by_cases q : x ∈ tsupport F
  · rw [e (ball_subset_closedBall (i q))];ring
  simp [gradient,fderiv_of_notMem_tsupport ℝ q]

end Euclidean
end
end LiYau.Book
