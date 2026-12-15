/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.FourierRepresentative
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The exact rectangular amplitude and its inverse sinc window in cyclic
Fourier conventions. The outer L²-integrable majorant follows from actual
Plancherel, without estimating an improper integral. -/

@[expose] public section
noncomputable section
namespace C182Rank
open Set MeasureTheory FourierTransform
open scoped FourierTransform Real ENNReal
/-- Frequency profile equal to `1 / (2 * a)` on `[-a, a]` and zero outside it. -/
def sincBox (a : ℝ) (ξ : ℝ) : ℂ :=
  (Icc (-a) a).indicator (fun _ => ((2*a : ℝ) : ℂ)⁻¹) ξ

/-- Spatial sinc window with argument `2 * π * a * y`. -/
def sincWindow (a y : ℝ) : ℝ := Real.sinc (2*Real.pi*a*y)
/-- Closed transverse interval with endpoints `-1 / (8 * a)` and `1 / (8 * a)`. -/
def transverseCore (a : ℝ) := Icc (-(1/(8*a))) (1/(8*a))
/-- Transverse coordinates whose absolute value is at least `1 / a`. -/
def transverseTail (a : ℝ) := {y : ℝ | 1/a ≤ |y|}

theorem sincBox_L1 (a : ℝ) : Integrable (sincBox a) := by
  refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
  exact integrableOn_const (isCompact_Icc.measure_lt_top.ne)

theorem sincBox_L2 (a : ℝ) : MemLp (sincBox a) 2 := by
  apply (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (-a) a)) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.measure_lt_top.ne)
  exact memLp_const _

theorem sincBox_zeros (a ξ : ℝ) (h : ξ ∉ Icc (-a) a) : sincBox a ξ = 0 := indicator_of_notMem h _

theorem symmetric_cexp_integral {A : ℝ} (hA : 0 ≤ A) (r : ℝ) :
    (∫ x in Icc (-A) A, Complex.exp (((r*x : ℝ) : ℂ)*Complex.I)) =
      ((2*A*Real.sinc (r*A) : ℝ) : ℂ) := by
  have hAe : -A ≤ A := by linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAe]
  by_cases hr : r = 0
  · simp [hr]
    ring
  change (∫ x in -A..A, (fun s : ℝ => Complex.exp ((s:ℂ)*Complex.I)) (r*x)) = _
  have hh := intervalIntegral.integral_comp_mul_left (a := -A) (b := A)
    (fun s : ℝ => Complex.exp ((s:ℂ)*Complex.I)) hr
  rw [hh, mul_neg, integral_exp_mul_I_eq_sinc]
  simp only [Complex.real_smul]
  push_cast
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  field_simp

theorem sincBox_inverse {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (𝓕⁻ (sincBox a) : ℝ → ℂ) y = sincWindow a y := by
  rw [Real.fourierInv_eq']
  simp only [Real.inner_apply, smul_eq_mul]
  have hI : (∫ ξ, Complex.exp (((2 * Real.pi * (ξ * y) : ℝ) : ℂ) * Complex.I) * sincBox a ξ) =
      (∫ ξ in Icc (-a) a, Complex.exp (((2 * Real.pi * y * ξ : ℝ) : ℂ)*Complex.I) *
        ((2*a : ℝ) : ℂ)⁻¹) := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with ξ
    have harg : 2 * Real.pi * (ξ*y) = 2*Real.pi*y*ξ := by ring
    rw [harg,sincBox]
    by_cases hmem : ξ ∈ Icc (-a) a <;> simp [hmem]
  rw [hI, integral_mul_const, symmetric_cexp_integral ha.le]
  unfold sincWindow
  have harg : 2 * Real.pi * y * a = 2 * Real.pi * a * y := by ring
  rw [harg]
  push_cast
  have ha' : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp

theorem sincWindow_sq_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun y => (sincWindow a y)^2) := by
  have h := inverse_memLp_of_L1_L2 (sincBox_L1 a) (sincBox_L2 a)
  have he : (𝓕⁻ (sincBox a) : ℝ → ℂ) = fun y => (sincWindow a y : ℂ) := funext (sincBox_inverse ha)
  rw [he] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

theorem sincWindow_core {a y : ℝ} (ha : 0 < a) (hy : y ∈ transverseCore a) :
    1/2 ≤ sincWindow a y := by
  have hy' : |y| ≤ 1/(8*a) := abs_le.mpr hy
  have he : |2*Real.pi*a*y| ≤ Real.pi / 4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi*a)]
    calc
      _ ≤ 2*Real.pi*a*(1/(8*a)) := mul_le_mul_of_nonneg_left hy' (by positivity)
      _ = _ := by field_simp; ring
  have hc := Real.cos_le_sinc (he.trans_lt (by linarith [Real.pi_pos]))
  have hcos : Real.cos (Real.pi/4) ≤ Real.cos (2*Real.pi*a*y) := by
    rw [← Real.cos_abs (2*Real.pi*a*y)]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, he.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ he
  refine le_trans ?_ (hcos.trans hc)
  rw [Real.cos_pi_div_four]
  have hh := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

theorem sincWindow_tail {a y : ℝ} (ha : 0 < a) (hy : y ∈ transverseTail a) :
    |sincWindow a y| ≤ 1/4 := by
  have hl : 2*Real.pi ≤ |2*Real.pi*a*y| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi*a)]
    calc
      2*Real.pi = 2*Real.pi*a*(1/a) := by field_simp
      _ ≤ 2*Real.pi*a*|y| := mul_le_mul_of_nonneg_left (show 1/a ≤ |y| from hy) (by positivity)
  have h4 : 4 ≤ |2*Real.pi*a*y| := (by linarith [Real.two_le_pi] : 4 ≤ 2*Real.pi).trans hl
  have hn : 2*Real.pi*a*y ≠ 0 := by intro h; rw [h,abs_zero] at h4; norm_num at h4
  unfold sincWindow
  rw [Real.sinc_of_ne_zero hn, abs_div, div_le_iff₀ (abs_pos.mpr hn)]
  exact (Real.abs_sin_le_one _).trans (by linarith)

end C182Rank
