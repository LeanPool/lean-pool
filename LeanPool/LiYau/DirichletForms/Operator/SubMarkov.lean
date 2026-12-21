/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Dirichlet.Radon
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Sub-Markov operators, independent of the form and resolvent -/

@[expose] public section

namespace DirichletForms

open MeasureTheory Filter
open scoped CompactlySupported

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Preservation of the a.e. unit interval. This does not require 1 ∈ L². -/
def IsSubMarkovOperator (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) →
    ∀ᵐ x ∂μ, 0 ≤ J f x ∧ J f x ≤ 1

/-- Positivity on nonnegative, essentially bounded L² functions. -/
theorem IsSubMarkovOperator.nonneg_of_bounded
    {J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hJ : IsSubMarkovOperator μ J)
    (f : Lp ℝ 2 μ) (M : ℝ) (hM : 0 < M)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ M) :
    ∀ᵐ x ∂μ, 0 ≤ J f x := by
  have hi : 0 < M⁻¹ := inv_pos.mpr hM
  have hs : ∀ᵐ x ∂μ, 0 ≤ (M⁻¹ • f) x ∧ (M⁻¹ • f) x ≤ 1 := by
    filter_upwards [hf, Lp.coeFn_smul M⁻¹ f] with x hx he
    change (M⁻¹ • f) x = M⁻¹ * f x at he
    rw [he]
    refine ⟨mul_nonneg hi.le hx.1, ?_⟩
    calc
      M⁻¹ * f x ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hx.2 hi.le
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have ht := hJ (M⁻¹ • f) hs
  rw [map_smul] at ht
  filter_upwards [ht, Lp.coeFn_smul M⁻¹ (J f)] with x hx he
  change (M⁻¹ • J f) x = M⁻¹ * J f x at he
  have hp : 0 ≤ M⁻¹ * J f x := by rw [← he]; exact hx.1
  by_contra! hn
  exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg hi hn)

section Cc

variable [TopologicalSpace X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]

/-- The bounded positivity needed for the product functional. No total-mass
assumption, nor the full positivity of J on unbounded functions, is used. -/
theorem IsSubMarkovOperator.nonneg_cc
    {J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hJ : IsSubMarkovOperator μ J)
    (f : C_c(X, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    ∀ᵐ x ∂μ, 0 ≤ J (ccToL2 μ f) x := by
  let M := ‖f.toBoundedContinuousFunction‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  apply IsSubMarkovOperator.nonneg_of_bounded μ hJ (ccToL2 μ f) M hM
  filter_upwards [ccToL2_ae_eq μ f] with x hx
  rw [hx]
  refine ⟨hf x, ?_⟩
  have hb := BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction x
  change ‖f x‖ ≤ ‖f.toBoundedContinuousFunction‖ at hb
  rw [Real.norm_eq_abs, abs_of_nonneg (hf x)] at hb
  dsimp [M]
  linarith

end Cc
end DirichletForms
