/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Dirichlet

/-! # Time change by a Borel function bounded above and away from zero almost everywhere -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}


/-- A measurable weight with positive lower and finite upper bounds almost everywhere. -/
structure Weight (μ : Measure X) where
  /-- The underlying measurable weight function. -/
  h : X → ℝ
  measurable : Measurable h
  /-- The positive lower bound for the weight. -/
  a : ℝ
  /-- The upper bound for the weight. -/
  b : ℝ
  pos : 0 < a
  le : a ≤ b
  bounds : ∀ᵐ x ∂μ, a ≤ h x ∧ h x ≤ b

namespace Weight
variable (w : Weight μ)

/-- The reference measure with density equal to the square of the weight. -/
def vol := μ.withDensity fun x => ENNReal.ofReal (w.h x ^ 2)

theorem lower : ENNReal.ofReal (w.a ^ 2) • μ ≤ w.vol := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [w.bounds] with x hx
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ w.pos.le hx.1 _)

theorem upper : w.vol ≤ ENNReal.ofReal (w.b ^ 2) • μ := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [w.bounds] with x hx
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (w.pos.le.trans hx.1) hx.2 _)

theorem unit : ENNReal.ofReal (w.a ^ 2) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (pow_pos w.pos _)).ne'

theorem rev : μ ≤ (ENNReal.ofReal (w.a ^ 2))⁻¹ • w.vol := by
  intro s
  have l := w.lower s
  change ENNReal.ofReal (w.a ^ 2) * μ s ≤ w.vol s at l
  exact (ENNReal.inv_mul_cancel_left w.unit ENNReal.ofReal_ne_top).symm.le.trans
    (mul_le_mul_right l _)

theorem ac : w.vol ≪ μ := Measure.absolutelyContinuous_of_le_smul w.upper
theorem back : μ ≪ w.vol := Measure.absolutelyContinuous_of_le_smul w.rev

theorem ae : ae w.vol = ae μ := le_antisymm w.ac.ae_le w.back.ae_le

/-- View an L² function for the reference measure in the weighted L² space. -/
def forward : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 w.vol :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top w.upper

/-- View an L² function for the weighted measure in the original L² space. -/
def backward : Lp ℝ 2 w.vol →L[ℝ] Lp ℝ 2 μ :=
  Lp.LpToLpOfMeasureLeSMul (ENNReal.inv_ne_top.mpr w.unit) w.rev

theorem forward_ae (f : Lp ℝ 2 μ) : ⇑(w.forward f) =ᵐ[μ] f :=
  w.back.ae_eq (Lp.coeFn_LpToLpOfMeasureLeSMul _ w.upper f)

theorem backward_ae (f : Lp ℝ 2 w.vol) : ⇑(w.backward f) =ᵐ[μ] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ w.rev f

/-- The continuous linear identification of the original and weighted L² spaces. -/
def transport : Lp ℝ 2 μ ≃L[ℝ] Lp ℝ 2 w.vol where
  toLinearMap := w.forward.toLinearMap
  invFun := w.backward
  left_inv f := Lp.ext ((w.backward_ae _).trans (w.forward_ae f))
  right_inv f := Lp.ext (w.ac.ae_eq ((w.forward_ae _).trans (w.backward_ae f)))
  continuous_toFun := w.forward.continuous
  continuous_invFun := w.backward.continuous

theorem integral (f : X → ℝ) :
    (∫ x, f x ∂w.vol) = ∫ x, w.h x ^ 2 * f x ∂μ := by
  rw [vol,integral_withDensity_eq_integral_toReal_smul (w.measurable.pow_const 2).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (sq_nonneg _)]

end Weight
end
end LiYau
