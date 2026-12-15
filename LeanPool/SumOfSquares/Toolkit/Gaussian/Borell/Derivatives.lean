/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Gaussian.Quadrant
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# The first derivatives of Borell's function

For `-1 < t < 1` and `x, y ∈ (0, 1)`, with `z = Φ⁻¹(x)`, `w = Φ⁻¹(y)`, and `σ = √(1 - t²)`,
Borell's function `J_t` (`SoS.Gaussian.Borell.kernel`) has the partial derivatives
`∂_x J_t(x, y) = Φ((w - t z)/σ)` (`SoS.Gaussian.Borell.kernel_deriv_x`) and
`∂_y J_t(x, y) = Φ((z - t w)/σ)` (`SoS.Gaussian.Borell.kernel_deriv_y`), and along a line through
`(0, 1)²` the derivative `J_x a + J_y b` (`SoS.Gaussian.Borell.kernel_line_deriv`).

By Plackett's identity, `J_t(x, y) = ∫_{s ≤ z} φ(s) Φ((w - t s)/σ) ds`
(`SoS.Gaussian.kernel_eq_setIntegral`), so the fundamental theorem of calculus and
`(Φ⁻¹)' = 1/φ(Φ⁻¹)` give `∂_x J_t = φ(z) Φ((w - t z)/σ)/φ(z)`; the derivative in `y` follows by
symmetry. The partial derivatives are continuous on `(0, 1)²`, so `J_t` is differentiable there
(`hasStrictFDerivAt_uncurry_coprod`), which gives the derivative along lines.

The statements follow OpenAI's `openai/math`, file
`lean/OAI/Computability/MaxCut/Estimates/Density.lean`, commit `4eaee87`, which also obtains the
derivative in `y` by symmetry and the derivative along lines from the continuity of the partial
derivatives; the derivative in `x` is computed there by differentiating under the integral in `r`,
here from Plackett's identity.
-/

@[expose] public section

namespace SoS

namespace Gaussian

namespace Borell

open MeasureTheory Set Filter Topology

/-- The fundamental theorem of calculus on half-lines: `b ↦ ∫_{s ≤ b} g` has derivative `g(a)` at
`a`, for continuous integrable `g`. -/
private theorem hasDerivAt_setIntegral_Iic {g : ℝ → ℝ} (hg : Continuous g) (hi : Integrable g)
    (a : ℝ) : HasDerivAt (fun b ↦ ∫ s in Iic b, g s) (g a) a := by
  have h (b : ℝ) : ∫ s in Iic b, g s = (∫ s in Iic 0, g s) + ∫ s in (0 : ℝ)..b, g s := by
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
    ring
  rw [funext h]
  exact (hg.integral_hasStrictDerivAt 0 a).hasDerivAt.const_add _

/-- `∂_x J_t(x, y) = Φ((Φ⁻¹(y) - t Φ⁻¹(x))/σ)` for `-1 < t < 1` and `x, y ∈ (0, 1)`. -/
theorem kernel_deriv_x {t x y : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun z => kernel t z y) (cdf (conditionalArg t (quantile x) (quantile y))) x := by
  have hc : Continuous fun s ↦ conditionalArg t s (quantile y) := by
    unfold conditionalArg
    fun_prop
  have hg : Continuous fun s ↦ density s * cdf (conditionalArg t s (quantile y)) :=
    density_continuous.mul (cdf_continuous.comp hc)
  have h := (hasDerivAt_setIntegral_Iic hg (integrable_density_mul_cdf hc.aemeasurable)
    (quantile x)).comp x (quantile_deriv hx)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · field_simp [(density_pos (quantile x)).ne']
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact kernel_eq_setIntegral ht hz hy

/-- `∂_y J_t(x, y) = Φ((Φ⁻¹(x) - t Φ⁻¹(y))/σ)` for `-1 < t < 1` and `x, y ∈ (0, 1)`. -/
theorem kernel_deriv_y {t x y : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (kernel t x) (cdf (conditionalArg t (quantile y) (quantile x))) y :=
  (kernel_deriv_x ht hy hx).congr_of_eventuallyEq (Eventually.of_forall (kernel_symm t x))

/-- `(x, y) ↦ J_x(x, y)` and `(x, y) ↦ J_x(y, x)` are continuous at points of `(0, 1)²`. -/
private theorem continuousAt_kernelX {t x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) : ContinuousAt (fun p : ℝ × ℝ ↦ kernelX t p.1 p.2) (x, y) ∧
      ContinuousAt (fun p : ℝ × ℝ ↦ kernelX t p.2 p.1) (x, y) := by
  have hqx : ContinuousAt (fun p : ℝ × ℝ ↦ quantile p.1) (x, y) :=
    (quantile_deriv hx).continuousAt.comp continuousAt_fst
  have hqy : ContinuousAt (fun p : ℝ × ℝ ↦ quantile p.2) (x, y) :=
    (quantile_deriv hy).continuousAt.comp continuousAt_snd
  exact ⟨cdf_continuous.continuousAt.comp ((hqy.sub (continuousAt_const.mul hqx)).div_const _),
    cdf_continuous.continuousAt.comp ((hqx.sub (continuousAt_const.mul hqy)).div_const _)⟩

/-- On `(0, 1)²`, `J_t` is differentiable with derivative `(a, b) ↦ J_x a + J_y b`. -/
private theorem hasStrictFDerivAt_kernel {t x y : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasStrictFDerivAt (fun p : ℝ × ℝ ↦ kernel t p.1 p.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (kernelX t x y)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (kernelX t y x))) (x, y) := by
  have hU : ∀ᶠ p in 𝓝 (x, y), p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx, hy⟩
  have hL : Continuous (ContinuousLinearMap.toSpanSingleton ℝ : ℝ → ℝ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous
  refine hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (x, y)) (f := kernel t)
    (f₁ := fun x y ↦ ContinuousLinearMap.toSpanSingleton ℝ (kernelX t x y))
    (f₂ := fun x y ↦ ContinuousLinearMap.toSpanSingleton ℝ (kernelX t y x)) ?_ ?_ ?_ ?_
  · filter_upwards [hU] with p hp using (kernel_deriv_x ht hp.1 hp.2).hasFDerivAt
  · filter_upwards [hU] with p hp using (kernel_deriv_y ht hp.1 hp.2).hasFDerivAt
  · exact hL.continuousAt.comp (continuousAt_kernelX hx hy).1
  · exact hL.continuousAt.comp (continuousAt_kernelX hx hy).2

/-- Along a line through a point of `(0, 1)²`, `J_t(x + v a, y + v b)` has derivative
`J_x a + J_y b` in `v`, for `-1 < t < 1`. -/
theorem kernel_line_deriv {t x y a b u : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hx : x + u * a ∈ Ioo (0 : ℝ) 1) (hy : y + u * b ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun v : ℝ => kernel t (x + v * a) (y + v * b))
      (kernelX t (x + u * a) (y + u * b) * a +
        kernelX t (y + u * b) (x + u * a) * b) u := by
  have hline : HasDerivAt (fun v : ℝ ↦ (x + v * a, y + v * b)) (a, b) u :=
    ((hasDerivAt_mul_const a).const_add x).prodMk ((hasDerivAt_mul_const b).const_add y)
  refine ((hasStrictFDerivAt_kernel ht hx hy).hasFDerivAt.comp_hasDerivAt u hline).congr_deriv ?_
  simp [mul_comm]

end Borell

end Gaussian

end SoS
