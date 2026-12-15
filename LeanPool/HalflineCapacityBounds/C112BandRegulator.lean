/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112BandTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential half-line regularization of the scalar kernel in C112 (6). -/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace C112

/-- The scalar exponential has an integrable norm on the negative half-line. -/
theorem halfLineRegulator_integrable {ε : ℝ} (hε : 0 < ε) (ρ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (((ε : ℂ) + (ρ : ℂ) * Complex.I) * (x : ℂ)))
      (Iio 0) := by
  rw [← integrableOn_Iic_iff_integrableOn_Iio]
  exact integrableOn_exp_mul_complex_Iic (by simpa using hε) 0

/-- Exact negative-half-line integral with the positive exponential regulator. -/
theorem halfLineRegulator_integral {ε : ℝ} (hε : 0 < ε) (ρ : ℝ) :
    (∫ x in Iio (0 : ℝ), Complex.exp (((ε : ℂ) + (ρ : ℂ) * Complex.I) * (x : ℂ))) =
      ((ε : ℂ) + (ρ : ℂ) * Complex.I)⁻¹ := by
  rw [← integral_Iic_eq_integral_Iio,
    integral_exp_mul_complex_Iic (a := (ε : ℂ) + (ρ : ℂ) * Complex.I) (by simpa using hε)]
  simp

/-- The literal regularized endpoint-difference kernel. -/
@[expose] def regulatedKernel (ε u v : ℝ) : ℂ :=
  (2 * Complex.I * (Real.sin (u ^ 2 - v ^ 2) : ℂ)) /
    ((ε : ℂ) + (((2 * Real.pi * (v - u) : ℝ) : ℂ) * Complex.I))

private theorem regulatorDenom_im (ε ρ : ℝ) :
    ((ε : ℂ) + (ρ : ℂ) * Complex.I).im = ρ := by simp

/-- Off the diagonal the regulator tends to the exact divided difference in (6). -/
theorem regulatedKernel_tendsto {u v : ℝ} (huv : u ≠ v) :
    Tendsto (fun ε ↦ regulatedKernel ε u v) (𝓝[>] (0 : ℝ))
      (𝓝 (bandBackflowKernel u v : ℂ)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hc : (v : ℂ) - (u : ℂ) ≠ 0 := by exact_mod_cast hd
  have hden : ((0 : ℝ) : ℂ) + ((2 * Real.pi * (v - u) : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro hz
    apply mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hd
    rw [← regulatorDenom_im (0 : ℝ) (2 * Real.pi * (v - u)), hz, Complex.zero_im]
  have hcont : ContinuousAt (fun ε ↦ regulatedKernel ε u v) 0 := by
    unfold regulatedKernel
    exact continuousAt_const.div (by fun_prop) hden
  have hzero : regulatedKernel 0 u v = (bandBackflowKernel u v : ℂ) := by
    rw [regulatedKernel, bandBackflowKernel, ite_eq_right huv]
    push_cast
    rw [show (u : ℂ) - (v : ℂ) = -((v : ℂ) - (u : ℂ)) by ring]
    field_simp [hπ, hc, Complex.I_ne_zero]
    ring
  rw [← hzero]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- The dominating bound for the band kernel, uniform in the regulator and valid on
the diagonal as well. -/
theorem norm_regulatedKernel_le (ε u v : ℝ) :
    ‖regulatedKernel ε u v‖ ≤ |u + v| / Real.pi := by
  by_cases huv : u = v
  · subst v
    simpa [regulatedKernel] using div_nonneg (abs_nonneg (u + u)) Real.pi_pos.le
  · let ρ := 2 * Real.pi * (v - u)
    let den := (ε : ℂ) + (ρ : ℂ) * Complex.I
    have hd : 0 < |u - v| := abs_pos.mpr (sub_ne_zero.mpr huv)
    have hden : 2 * Real.pi * |u - v| ≤ ‖den‖ := by
      calc
        _ = |den.im| := by
          rw [show den.im = ρ from regulatorDenom_im ε ρ]
          dsimp [ρ]
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), abs_sub_comm]
        _ ≤ _ := Complex.abs_im_le_norm den
    have hden_pos : 0 < ‖den‖ :=
      (mul_pos (mul_pos two_pos Real.pi_pos) hd).trans_le hden
    have hsin : |Real.sin (u ^ 2 - v ^ 2)| ≤ |u - v| * |u + v| := by
      calc
        _ ≤ |u ^ 2 - v ^ 2| := Real.abs_sin_le_abs
        _ = _ := by rw [show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring, abs_mul]
    unfold regulatedKernel
    change ‖(2 * Complex.I * (Real.sin (u ^ 2 - v ^ 2) : ℂ)) / den‖ ≤ _
    rw [norm_div]
    apply (div_le_iff₀ hden_pos).2
    calc
      _ = 2 * |Real.sin (u ^ 2 - v ^ 2)| := by
        rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * (|u - v| * |u + v|) := mul_le_mul_of_nonneg_left hsin two_pos.le
      _ = (|u + v| / Real.pi) * (2 * Real.pi * |u - v|) := by
        field_simp [Real.pi_ne_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (div_nonneg (abs_nonneg _) Real.pi_pos.le)

end C112

end

end
