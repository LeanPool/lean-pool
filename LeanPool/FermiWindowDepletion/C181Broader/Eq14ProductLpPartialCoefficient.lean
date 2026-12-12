/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Eq14 Product Lp Partial Coefficient -/

public section
noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace C181Broader

private theorem square_norm_L2_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  calc
    _ = RCLike.re (inner ℂ f f) := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
    _ = ∫ x, RCLike.re (inner ℂ (f x) (f x)) ∂μ := by
      rw [L2.inner_def, integral_re (L2.integrable_inner f f)]
    _ = _ := by simp only [inner_self_eq_norm_sq]

/-- A product vector's partial coefficient against any fixed second
L² vector is genuinely in the first L² space. This is the required
bounded-section lemma for completeness of products of the two actual
aperture eigenbases; it is not a claim that the products are already
complete. The applications use the finite restricted Lebesgue factors. -/
theorem eq14_product_lp_partial_coefficient
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (w : Lp ℂ 2 (μ.prod ν)) (v : Lp ℂ 2 ν) :
    MemLp (fun x => ∫ y, inner ℂ (v y) (w (x, y)) ∂ν) 2 μ := by
  let W (z : X × Y) := inner ℂ (v z.2) (w z)
  have hv : MemLp (fun z : X × Y => v z.2) 2 (μ.prod ν) := (Lp.memLp v).comp_snd μ
  let V := hv.toLp (fun z : X × Y => v z.2)
  have hW : Integrable W (μ.prod ν) := by
    apply (L2.integrable_inner V w).congr
    filter_upwards [hv.coeFn_toLp] with z hz
    simp only [W, show V z = v z.2 from hz]
  let C (x : X) := ∫ y, W (x, y) ∂ν
  have hC : Integrable C μ := hW.integral_prod_left
  have hSq : Integrable (fun z : X × Y => ‖w z‖ ^ 2) (μ.prod ν) :=
    (Lp.memLp w).integrable_norm_pow (p := 2) two_ne_zero
  have hInt : Integrable (fun x => ‖v‖ ^ 2 * ∫ y, ‖w (x, y)‖ ^ 2 ∂ν) μ :=
    hSq.integral_prod_left.const_mul _
  have hBound : ∀ᵐ x ∂μ, ‖C x‖ ^ 2 ≤ ‖v‖ ^ 2 * ∫ y, ‖w (x, y)‖ ^ 2 ∂ν := by
    filter_upwards [(Lp.aestronglyMeasurable w).prodMk_left, hSq.prod_right_ae] with x hSm hSqx
    have hx : MemLp (fun y => w (x, y)) 2 ν := (memLp_two_iff_integrable_sq_norm hSm).2 hSqx
    let wx := hx.toLp (fun y => w (x, y))
    have hxEq : ⇑wx =ᵐ[ν] (fun y => w (x, y)) := hx.coeFn_toLp
    have hInner : C x = inner ℂ v wx := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hxEq] with y hy
      simp only [W, hy]
    have hNu : ‖wx‖ ^ 2 = ∫ y, ‖w (x, y)‖ ^ 2 ∂ν := by
      rw [square_norm_L2_integral]
      apply integral_congr_ae
      filter_upwards [hxEq] with y hy
      simp only [hy]
    rw [hInner]
    calc
      _ ≤ (‖v‖ * ‖wx‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) v wx) 2
      _ = _ := by rw [mul_pow, hNu]
  apply (memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).2
  exact hInt.mono_nonneg (hC.aestronglyMeasurable.norm.pow 2)
    (Eventually.of_forall fun x => sq_nonneg ‖C x‖) hBound

end C181Broader
