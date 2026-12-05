/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HarmonicMehlerAxis

/-!
# Symmetry and row mass of the harmonic Mehler kernel

The ground-state factors and the displacement Gaussian combine to give a
symmetric quadratic form. Completing the square in the endpoint gives an
integrable translated Gaussian envelope, uniform in the starting point.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace C187.PassB

noncomputable section

theorem harmonicMehlerAxis_nonneg (ω t x y : ℝ) : 0 ≤ harmonicMehlerAxis ω t x y := by
  unfold harmonicMehlerAxis Mehler.axis Mehler.density
  positivity

theorem measurable_harmonicMehlerAxis (ω t : ℝ) :
    Measurable (Function.uncurry (harmonicMehlerAxis ω t)) := by
  unfold Function.uncurry harmonicMehlerAxis Mehler.axis Mehler.density
  fun_prop

private theorem harmonicMehlerAxis_symmetric_form {ω t : ℝ}
    (hω : 0 < ω) (ht : 0 < t) (x y : ℝ) :
    let s := Mehler.scale ω t
    let q := Mehler.drift ω t
    harmonicMehlerAxis ω t x y =
      (Real.sqrt 2 / Real.sqrt s / (2 * Real.sqrt Real.pi)) *
        Real.exp (-ω * t / 2 -
          ((1 + q ^ 2) * (x ^ 2 + y ^ 2) - 4 * q * x * y) / (4 * s)) := by
  intro s q
  have hs : 0 < s := Mehler.scale_pos hω ht
  have hscale : 2 * ω * s = 1 - q ^ 2 := by
    dsimp only [s, q, Mehler.scale, Mehler.drift]
    rw [pow_two, ← Real.exp_add, show -ω * t + -ω * t = -(2 * ω) * t by ring]
    field_simp [hω.ne']
  have hfreq : ω = (1 - q ^ 2) / (2 * s) := by
    apply (eq_div_iff (by positivity : 2 * s ≠ 0)).2
    calc
      ω * (2 * s) = 2 * ω * s := by ring
      _ = _ := hscale
  have hdisp : (q * (Real.sqrt 2 * x) - Real.sqrt 2 * y) ^ 2 = 2 * (q * x - y) ^ 2 := by
    rw [show q * (Real.sqrt 2 * x) - Real.sqrt 2 * y = Real.sqrt 2 * (q * x - y) by ring,
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : -ω * t / 2 - ω * x ^ 2 / 2 + ω * y ^ 2 / 2 -
      (2 * (q * x - y) ^ 2) / (4 * s) =
      -ω * t / 2 - ((1 + q ^ 2) * (x ^ 2 + y ^ 2) - 4 * q * x * y) / (4 * s) := by
    rw [hfreq]
    field_simp [hs.ne']
    ring
  unfold harmonicMehlerAxis Mehler.axis Mehler.density
  change Real.exp (-ω * t / 2 - ω * x ^ 2 / 2 + ω * y ^ 2 / 2) *
    (Real.sqrt 2 * (Real.exp (-(q * (Real.sqrt 2 * x) - Real.sqrt 2 * y) ^ 2 / (4 * s)) /
      Real.sqrt s / (2 * Real.sqrt Real.pi))) = _
  rw [hdisp]
  calc
    _ = (Real.sqrt 2 / Real.sqrt s / (2 * Real.sqrt Real.pi)) *
        (Real.exp (-ω * t / 2 - ω * x ^ 2 / 2 + ω * y ^ 2 / 2) *
          Real.exp (-(2 * (q * x - y) ^ 2) / (4 * s))) := by ring
    _ = _ := by rw [← Real.exp_add, neg_div, ← sub_eq_add_neg, hexp]

/-- The scalar kernel on oscillator endpoint coordinates is symmetric. -/
theorem harmonicMehlerAxis_symm {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) (x y : ℝ) :
    harmonicMehlerAxis ω t x y = harmonicMehlerAxis ω t y x := by
  rw [harmonicMehlerAxis_symmetric_form hω ht x y, harmonicMehlerAxis_symmetric_form hω ht y x]
  congr 2
  ring

/-- Each row is integrable and the same finite mass bound holds at every start. -/
theorem harmonicMehlerAxis_rowMass_le_two {ω t : ℝ}
    (hω : 0 < ω) (ht : 0 < t) (x : ℝ) :
    Integrable (harmonicMehlerAxis ω t x) volume ∧
      (∫ y, harmonicMehlerAxis ω t x y) ≤ 2 := by
  let s := Mehler.scale ω t
  let q := Mehler.drift ω t
  let A := (1 + q ^ 2) / (4 * s)
  let B := 2 * q / (1 + q ^ 2)
  let D := (1 - q ^ 2) ^ 2 / (4 * s * (1 + q ^ 2))
  let k := 1 / (4 * s)
  let C := Real.sqrt 2 / Real.sqrt s / (2 * Real.sqrt Real.pi)
  let F (y : ℝ) := Real.exp (-k * (y - B * x) ^ 2)
  have hs : 0 < s := Mehler.scale_pos hω ht
  have hq : 0 < 1 + q ^ 2 := by positivity
  have hk : 0 < k := by dsimp only [k]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hAk : k ≤ A := by
    dsimp only [k, A]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  have hSquare (y : ℝ) :
      -((1 + q ^ 2) * (x ^ 2 + y ^ 2) - 4 * q * x * y) / (4 * s) =
        -A * (y - B * x) ^ 2 - D * x ^ 2 := by
    dsimp only [A, B, D]
    field_simp [hs.ne', hq.ne']
    ring
  have hle (y : ℝ) : harmonicMehlerAxis ω t x y ≤ C * F y := by
    rw [harmonicMehlerAxis_symmetric_form hω ht x y]
    change C * Real.exp (-ω * t / 2 -
      ((1 + q ^ 2) * (x ^ 2 + y ^ 2) - 4 * q * x * y) / (4 * s)) ≤ C * F y
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    rw [show -ω * t / 2 - ((1 + q ^ 2) * (x ^ 2 + y ^ 2) - 4 * q * x * y) / (4 * s) =
        -ω * t / 2 + (-((1 + q ^ 2) * (x ^ 2 + y ^ 2) - 4 * q * x * y) /
          (4 * s)) by ring, hSquare]
    have h₁ := mul_le_mul_of_nonneg_right hAk (sq_nonneg (y - B * x))
    have h₂ : 0 ≤ D * x ^ 2 := mul_nonneg hD (sq_nonneg _)
    have h₃ : 0 ≤ ω * t := mul_nonneg hω.le ht.le
    change _ ≤ -k * (y - B * x) ^ 2
    linarith only [h₁, h₂, h₃]
  have hF : Integrable F volume := by
    have hbase := integrable_exp_neg_mul_sq hk
    have hp := measurePreserving_add_left (volume : Measure ℝ) (-(B * x))
    refine (hp.integrable_comp_of_integrable hbase).congr (ae_of_all volume fun y ↦ ?_)
    change Real.exp (-k * (-(B * x) + y) ^ 2) = Real.exp (-k * (y - B * x) ^ 2)
    rw [show -(B * x) + y = y - B * x by ring]
  have hMeas : Measurable (harmonicMehlerAxis ω t x) :=
    (measurable_harmonicMehlerAxis ω t).of_uncurry_left (x := x)
  have hInt : Integrable (harmonicMehlerAxis ω t x) volume := by
    apply (hF.const_mul C).mono' hMeas.aestronglyMeasurable
    exact ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (harmonicMehlerAxis_nonneg ω t x y)]
      exact hle y
  have hMass : (∫ y, F y) = Real.sqrt (Real.pi / k) := by
    calc
      _ = ∫ y : ℝ, Real.exp (-k * (-(B * x) + y) ^ 2) := by
        apply integral_congr_ae
        exact ae_of_all volume fun y ↦ by
          change Real.exp (-k * (y - B * x) ^ 2) = _
          rw [show y - B * x = -(B * x) + y by ring]
      _ = _ := (integral_add_left_eq_self (fun y : ℝ => Real.exp (-k * y ^ 2)) (-(B*x))).trans
        (integral_gaussian k)
  have hFour : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hCoeff : C * Real.sqrt (Real.pi / k) = Real.sqrt 2 := by
    have harg : Real.pi / k = 4 * (s * Real.pi) := by
      dsimp only [k]
      field_simp [hs.ne']
    dsimp only [C]
    rw [harg, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul hs.le, hFour]
    field_simp [Real.sqrt_ne_zero'.mpr hs, Real.sqrt_ne_zero'.mpr Real.pi_pos]
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ y, C * F y := integral_mono hInt (hF.const_mul C) hle
    _ = Real.sqrt 2 := by rw [integral_const_mul, hMass, hCoeff]
    _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    _ = 2 := hFour

theorem harmonicMehlerAxis_lintegral_le_two {ω t : ℝ}
    (hω : 0 < ω) (ht : 0 < t) (x : ℝ) :
    (∫⁻ y, ENNReal.ofReal (harmonicMehlerAxis ω t x y)) ≤ (2 : ℝ≥0∞) := by
  have h := harmonicMehlerAxis_rowMass_le_two hω ht x
  rw [← ofReal_integral_eq_lintegral_ofReal h.1
    (ae_of_all volume (harmonicMehlerAxis_nonneg ω t x)), ← ENNReal.ofReal_ofNat]
  exact ENNReal.ofReal_le_ofReal h.2

end

end C187.PassB
