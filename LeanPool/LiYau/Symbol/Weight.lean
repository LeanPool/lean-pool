/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import LeanPool.LiYau.Form.Product

/-! # Weighted L² estimates stable under form convergence -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
namespace DiffusionSymbol
namespace Comparison

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {v w : Lp ℝ 2 μ}
  {φ f g : X → ℝ} {M B : ℝ}

theorem weight_mem (c : AEStronglyMeasurable φ μ)
    (j : ∀ x, 0 ≤ φ x) (p : ∀ x, φ x ≤ M) (e : ⇑v =ᵐ[μ] f) :
    Integrable (fun x => φ x * f x ^ 2) μ := by
  have a := (FormData.sq_L2 v e).1
  apply (a.const_mul M).mono' (c.mul a.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (j x) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (p x) (sq_nonneg _)

theorem weight_le (c : AEStronglyMeasurable φ μ)
    (j : ∀ x, 0 ≤ φ x) (p : ∀ x, φ x ≤ M) (e : ⇑v =ᵐ[μ] f) (h : ⇑w =ᵐ[μ] g) :
    (∫ x, φ x * f x ^ 2 ∂μ) ≤
      2 * (∫ x, φ x * g x ^ 2 ∂μ) + (2*M) * ‖v-w‖^2 := by
  obtain ⟨i,l⟩ := FormData.sq_L2 (v-w) (Lp.coeFn_sub _ _ |>.trans (e.sub h))
  rw [← l,← integral_const_mul,← integral_const_mul,
    ← integral_add ((weight_mem c j p h).const_mul _) (i.const_mul _)]
  apply integral_mono (weight_mem c j p e)
    (((weight_mem c j p h).const_mul _).add (i.const_mul _))
  intro x
  simp only [Pi.sub_apply,Pi.add_apply]
  have u := mul_nonneg (j x) (sq_nonneg (f x - 2*g x))
  linarith only [u,mul_le_mul_of_nonneg_right (p x) (sq_nonneg (f x - g x))]

end Comparison
end DiffusionSymbol
end
end LiYau
