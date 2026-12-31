/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.AngularMismatch
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # SineChartIntegral for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open MeasureTheory
open scoped Interval

/-- Exact one-coordinate sine-chart substitution on the occupied interval.
The reciprocal square-root is the measure Jacobian that must be carried in
the later two-coordinate J0 comparison. -/
theorem sine_chart_interval_integral (h : ℝ → ℂ) (hh : Continuous h) :
    (∫ u in (-(1 / 25 : ℝ))..(1 / 25 : ℝ),
      ((1 / Real.sqrt (1 - u ^ 2) : ℝ) • h (Real.arcsin u))) =
    ∫ θ in Real.arcsin (-(1 / 25 : ℝ))..Real.arcsin (1 / 25 : ℝ), h θ := by
  have hb (u : ℝ) (hu : u ∈ Set.uIcc (-(1 / 25 : ℝ)) (1 / 25 : ℝ)) :
      -1 < u ∧ u < 1 := by
    have hab : (-(1 / 25 : ℝ)) ≤ 1 / 25 := by norm_num
    rw [Set.uIcc_of_le hab] at hu
    constructor <;> linarith [hu.1, hu.2]
  have hd (u : ℝ) (hu : u ∈ Set.uIcc (-(1 / 25 : ℝ)) (1 / 25 : ℝ)) :
      HasDerivAt Real.arcsin (1 / Real.sqrt (1 - u ^ 2)) u := by
    obtain ⟨hlo,hhi⟩ := hb u hu
    exact Real.hasDerivAt_arcsin (by linarith) (by linarith)
  have hc : ContinuousOn (fun u : ℝ => 1 / Real.sqrt (1 - u ^ 2))
      (Set.uIcc (-(1 / 25 : ℝ)) (1 / 25 : ℝ)) := by
    intro u hu
    obtain ⟨hlo,hhi⟩ := hb u hu
    have hpos : 0 < 1 - u ^ 2 := by nlinarith
    have hsqrt : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hcont : ContinuousAt (fun v : ℝ => 1 / Real.sqrt (1 - v ^ 2)) u := by
      fun_prop (disch := assumption)
    exact hcont.continuousWithinAt
  exact intervalIntegral.integral_deriv_smul_comp' hd hc hh.continuousOn

/-- The two transverse chart coordinates can be changed to sine coordinates
without discarding either Jacobian. The continuity hypotheses are stated
separately so this lemma can be applied to the prepared spectrum. -/
theorem sine_chart_double_integral (g : ℝ → ℝ → ℂ)
    (hrow : ∀ θ, Continuous (g θ))
    (hcol : Continuous (fun θ =>
      ∫ φ in Real.arcsin (-(1 / 25 : ℝ))..Real.arcsin (1 / 25 : ℝ), g θ φ)) :
    (∫ u in (-(1 / 25 : ℝ))..(1 / 25 : ℝ),
      ((1 / Real.sqrt (1 - u ^ 2) : ℝ) •
        (∫ v in (-(1 / 25 : ℝ))..(1 / 25 : ℝ),
          ((1 / Real.sqrt (1 - v ^ 2) : ℝ) •
            g (Real.arcsin u) (Real.arcsin v))))) =
    ∫ θ in Real.arcsin (-(1 / 25 : ℝ))..Real.arcsin (1 / 25 : ℝ),
      ∫ φ in Real.arcsin (-(1 / 25 : ℝ))..Real.arcsin (1 / 25 : ℝ), g θ φ := by
  have hinner (u : ℝ) :
      (∫ v in (-(1 / 25 : ℝ))..(1 / 25 : ℝ),
        ((1 / Real.sqrt (1 - v ^ 2) : ℝ) •
          g (Real.arcsin u) (Real.arcsin v))) =
      ∫ φ in Real.arcsin (-(1 / 25 : ℝ))..Real.arcsin (1 / 25 : ℝ),
        g (Real.arcsin u) φ :=
    sine_chart_interval_integral (g (Real.arcsin u)) (hrow _)
  simp_rw [hinner]
  exact sine_chart_interval_integral
    (fun θ => ∫ φ in Real.arcsin (-(1 / 25 : ℝ))..Real.arcsin (1 / 25 : ℝ), g θ φ)
    hcol

/-- The exact one-coordinate measure Jacobian is within a rational bound of
the uniform measure throughout the prepared narrow ring's occupied band. -/
theorem sine_chart_jacobian_bounds {u : ℝ} (hu : |u| ≤ (1 / 25 : ℝ)) :
    (1 : ℝ) ≤ 1 / Real.sqrt (1 - u ^ 2) ∧
      1 / Real.sqrt (1 - u ^ 2) ≤ (625 / 624 : ℝ) := by
  have hu2 : u ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := by
    have habs : |u| ≤ |(1 / 25 : ℝ)| := by simpa using hu
    simpa using (sq_le_sq.mpr habs)
  have hylo : (624 / 625 : ℝ) ≤ 1 - u ^ 2 := by nlinarith
  have hyhi : 1 - u ^ 2 ≤ (1 : ℝ) := by nlinarith [sq_nonneg u]
  have hypos : 0 ≤ 1 - u ^ 2 := by linarith
  have hdpos : 0 < Real.sqrt (1 - u ^ 2) :=
    Real.sqrt_pos.2 (by linarith)
  have hdsq : (Real.sqrt (1 - u ^ 2)) ^ 2 = 1 - u ^ 2 :=
    Real.sq_sqrt hypos
  have hdhi : Real.sqrt (1 - u ^ 2) ≤ 1 := by nlinarith
  have hdlo : (624 / 625 : ℝ) ≤ Real.sqrt (1 - u ^ 2) := by
    nlinarith [sq_nonneg (Real.sqrt (1 - u ^ 2))]
  constructor
  · apply (le_div_iff₀ hdpos).2
    nlinarith
  · apply (div_le_iff₀ hdpos).2
    nlinarith

/-- Quantitative two-coordinate angular-weight distortion. The later Fourier
comparison can integrate this pointwise inequality against the positive radial
taper, with no fitted coefficient. -/
theorem sine_chart_double_jacobian_bounds {u v : ℝ}
    (hu : |u| ≤ (1 / 25 : ℝ)) (hv : |v| ≤ (1 / 25 : ℝ)) :
    (1 : ℝ) ≤ (1 / Real.sqrt (1 - u ^ 2)) * (1 / Real.sqrt (1 - v ^ 2)) ∧
      (1 / Real.sqrt (1 - u ^ 2)) * (1 / Real.sqrt (1 - v ^ 2)) ≤
        (625 / 624 : ℝ) ^ 2 := by
  obtain ⟨hu1,hu2⟩ := sine_chart_jacobian_bounds hu
  obtain ⟨hv1,hv2⟩ := sine_chart_jacobian_bounds hv
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hv1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu2) (sub_nonneg.mpr hv2)]

/-- The inverse-sine Fourier phase differs from a circular plane-wave phase
only at cubic order on the occupied band. -/
theorem arcsin_phase_error {u : ℝ} (hu : |u| ≤ (1 / 25 : ℝ)) :
    |Real.arcsin u - u| ≤ (2 / 25 : ℝ) ^ 3 / 6 := by
  have habs : -(1 / 25 : ℝ) ≤ u ∧ u ≤ 1 / 25 := abs_le.mp hu
  have hsin : Real.sin (Real.arcsin u) = u :=
    Real.sin_arcsin (by linarith [habs.1]) (by linarith [habs.2])
  have hangle : |Real.arcsin u| ≤ Real.pi / 2 :=
    abs_le.mpr (Real.arcsin_mem_Icc u)
  have hratio := Real.mul_abs_le_abs_sin hangle
  rw [hsin] at hratio
  have hpi : |Real.arcsin u| ≤ 2 * |u| := by
    have hp : 0 < Real.pi := Real.pi_pos
    have huabs : 0 ≤ |u| := abs_nonneg u
    have hfour := Real.pi_lt_four
    have hratio' : (2 * |Real.arcsin u|) / Real.pi ≤ |u| := by
      calc
        _ = (2 / Real.pi) * |Real.arcsin u| := by ring
        _ ≤ |u| := hratio
    have hmul := (div_le_iff₀ hp).mp hratio'
    have hscale : Real.pi * |u| ≤ 4 * |u| :=
      mul_le_mul_of_nonneg_right hfour.le huabs
    nlinarith
  have hsmall : |Real.arcsin u| ≤ (2 / 25 : ℝ) := by
    nlinarith [hu]
  have hpow : |Real.arcsin u|^3 ≤ (2 / 25 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) hsmall 3
  have herr := C19Airy.sin_phase_error (Real.arcsin u)
  rw [hsin, abs_sub_comm] at herr
  exact herr.trans (div_le_div_of_nonneg_right hpow (by norm_num))

/-- The actual inverse-sine Fourier phase differs from the circular
plane-wave phase by a controlled amount in both transverse directions. -/
theorem sine_chart_pair_phase_error {u v : ℝ} (m n : ℝ)
    (hu : |u| ≤ (1 / 25 : ℝ)) (hv : |v| ≤ (1 / 25 : ℝ)) :
    ‖C19Airy.phase (m * Real.arcsin u + n * Real.arcsin v) -
      C19Airy.phase (m * u + n * v)‖ ≤
      (|m|+|n|) * ((2 / 25 : ℝ) ^ 3 / 6) := by
  have he := phase_chord_le
    (m * Real.arcsin u + n * Real.arcsin v) (m * u + n * v)
  have hid : m * Real.arcsin u + n * Real.arcsin v - (m * u + n * v) =
      m * (Real.arcsin u - u) + n * (Real.arcsin v - v) := by ring
  rw [hid] at he
  have hu' := arcsin_phase_error hu
  have hv' := arcsin_phase_error hv
  have hsum := abs_add_le (m * (Real.arcsin u - u)) (n * (Real.arcsin v - v))
  rw [abs_mul, abs_mul] at hsum
  have hm : |m| * |Real.arcsin u - u| ≤
      |m| * ((2 / 25 : ℝ) ^ 3 / 6) :=
    mul_le_mul_of_nonneg_left hu' (abs_nonneg _)
  have hn : |n| * |Real.arcsin v - v| ≤
      |n| * ((2 / 25 : ℝ) ^ 3 / 6) :=
    mul_le_mul_of_nonneg_left hv' (abs_nonneg _)
  calc
    _ ≤ |m * (Real.arcsin u - u) + n * (Real.arcsin v - v)| := he
    _ ≤ |m| * |Real.arcsin u - u| +
          |n| * |Real.arcsin v - v| := hsum
    _ ≤ (|m|+|n|) * ((2 / 25 : ℝ) ^ 3 / 6) := by nlinarith

/-- Pointwise comparison of the exact sine-chart Fourier kernel with a
uniformly weighted circular plane-wave kernel. Its right side separates
the inverse-sine phase error from the nonuniform measure Jacobian. -/
theorem sine_chart_weighted_kernel_error {u v : ℝ} (m n : ℝ)
    (hu : |u| ≤ (1 / 25 : ℝ)) (hv : |v| ≤ (1 / 25 : ℝ)) :
    ‖((((1 / Real.sqrt (1 - u ^ 2)) *
        (1 / Real.sqrt (1 - v ^ 2))) : ℝ) : ℂ) *
        C19Airy.phase (m * Real.arcsin u + n * Real.arcsin v) -
      C19Airy.phase (m * u + n * v)‖ ≤
      (625 / 624 : ℝ) ^ 2 * (|m|+|n|) * ((2 / 25 : ℝ) ^ 3 / 6) +
        ((625 / 624 : ℝ) ^ 2 - 1) := by
  let J : ℝ := (1 / Real.sqrt (1 - u ^ 2)) * (1 / Real.sqrt (1 - v ^ 2))
  let C : ℝ := (625 / 624) ^ 2
  let e : ℝ := (|m|+|n|) * ((2 / 25 : ℝ) ^ 3 / 6)
  have hJ := sine_chart_double_jacobian_bounds hu hv
  have hJle : J ≤ C := hJ.2
  have hp := sine_chart_pair_phase_error m n hu hv
  have hJnonneg : 0 ≤ J := le_trans (by norm_num : (0 : ℝ) ≤ 1) hJ.1
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hmul : J * ‖C19Airy.phase (m * Real.arcsin u + n * Real.arcsin v) -
      C19Airy.phase (m * u + n * v)‖ ≤ C * e := by
    exact (mul_le_mul_of_nonneg_left hp hJnonneg).trans
      (mul_le_mul_of_nonneg_right hJ.2 he)
  have hid : (J : ℂ) * C19Airy.phase (m * Real.arcsin u + n * Real.arcsin v) -
      C19Airy.phase (m * u + n * v) =
      (J : ℂ) * (C19Airy.phase (m * Real.arcsin u + n * Real.arcsin v) -
        C19Airy.phase (m * u + n * v)) +
      ((J - 1 : ℝ) : ℂ) * C19Airy.phase (m * u + n * v) := by
    push_cast
    ring
  suffices hmain : ‖(J : ℂ) *
      C19Airy.phase (m * Real.arcsin u + n * Real.arcsin v) -
      C19Airy.phase (m * u + n * v)‖ ≤ C * e + (C - 1) by
    simpa only [J, C, e, mul_assoc] using hmain
  rw [hid]
  calc
    _ ≤ ‖(J : ℂ) * (C19Airy.phase (m * Real.arcsin u + n * Real.arcsin v) -
            C19Airy.phase (m * u + n * v))‖ +
          ‖((J - 1 : ℝ) : ℂ) * C19Airy.phase (m * u + n * v)‖ := norm_add_le _ _
    _ = J * ‖C19Airy.phase (m * Real.arcsin u + n * Real.arcsin v) -
            C19Airy.phase (m * u + n * v)‖ + (J - 1) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        C19Airy.norm_phase, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hJnonneg, abs_of_nonneg (by linarith [hJ.1])]
    _ ≤ C * e + (C - 1) := by linarith [hmul, hJle]

/-- Integrating the exact pointwise chart error against any nonnegative
prepared taper preserves the same relative error coefficient. The next
application must identify the prepared torus spectrum with such a taper. -/
theorem sine_chart_taper_integral_error (μ : Measure (ℝ × ℝ))
    (w : ℝ × ℝ → ℝ) (m n : ℝ)
    (hw : Integrable w μ)
    (hpos : ∀ᵐ p ∂μ, 0 ≤ w p)
    (hsupport : ∀ᵐ p ∂μ, w p ≠ 0 →
      |p.1| ≤ (1 / 25 : ℝ) ∧ |p.2| ≤ (1 / 25 : ℝ))
    (hactual : Integrable (fun p : ℝ × ℝ => (w p : ℂ) *
      (((((1 / Real.sqrt (1 - p.1 ^ 2)) *
          (1 / Real.sqrt (1 - p.2 ^ 2))) : ℝ) : ℂ) *
        C19Airy.phase (m * Real.arcsin p.1 + n * Real.arcsin p.2))) μ)
    (hideal : Integrable (fun p : ℝ × ℝ =>
      (w p : ℂ) * C19Airy.phase (m * p.1 + n * p.2)) μ) :
    ‖(∫ p, (w p : ℂ) *
        (((((1 / Real.sqrt (1 - p.1 ^ 2)) *
            (1 / Real.sqrt (1 - p.2 ^ 2))) : ℝ) : ℂ) *
          C19Airy.phase (m * Real.arcsin p.1 + n * Real.arcsin p.2)) ∂μ) -
      ∫ p, (w p : ℂ) * C19Airy.phase (m * p.1 + n * p.2) ∂μ‖ ≤
      ((625 / 624 : ℝ) ^ 2 * (|m|+|n|) * ((2 / 25 : ℝ) ^ 3 / 6) +
        ((625 / 624 : ℝ) ^ 2 - 1)) * (∫ p, w p ∂μ) := by
  let ε : ℝ := (625 / 624 : ℝ) ^ 2 * (|m|+|n|) *
      ((2 / 25 : ℝ) ^ 3 / 6) + ((625 / 624 : ℝ) ^ 2 - 1)
  let A : (ℝ × ℝ) → ℂ := fun p =>
    ((((1 / Real.sqrt (1 - p.1 ^ 2)) *
        (1 / Real.sqrt (1 - p.2 ^ 2))) : ℝ) : ℂ) *
      C19Airy.phase (m * Real.arcsin p.1 + n * Real.arcsin p.2)
  let B : (ℝ × ℝ) → ℂ := fun p => C19Airy.phase (m * p.1 + n * p.2)
  have hpoint : ∀ᵐ p ∂μ,
      ‖(w p : ℂ) * A p - (w p : ℂ) * B p‖ ≤ w p * ε := by
    filter_upwards [hpos, hsupport] with p hp hs
    by_cases hz : w p = 0
    · simp [hz]
    · have hbound := sine_chart_weighted_kernel_error m n (hs hz).1 (hs hz).2
      have heq : (w p : ℂ) * A p - (w p : ℂ) * B p =
          (w p : ℂ) * (A p - B p) := by ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left hbound hp
  change ‖(∫ p, (w p : ℂ) * A p ∂μ) -
      ∫ p, (w p : ℂ) * B p ∂μ‖ ≤ ε * ∫ p, w p ∂μ
  rw [← integral_sub hactual hideal]
  calc
    ‖∫ p, ((w p : ℂ) * A p - (w p : ℂ) * B p) ∂μ‖ ≤
        ∫ p, ‖(w p : ℂ) * A p - (w p : ℂ) * B p‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ p, w p * ε ∂μ :=
      integral_mono_ae (hactual.sub hideal).norm (hw.mul_const ε) hpoint
    _ = ε * ∫ p, w p ∂μ := by
      rw [integral_mul_const]
      ring

end C19Bessel
