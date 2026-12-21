/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteChamberEntranceDensity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Hermite generating function and circle coefficients

The generating function for the probabilists' Hermite polynomials in the
normalization recorded in `hermiteMode_normalization` from Adler–van Moerbeke
(7.2). The Cauchy coefficient and phase estimates are auxiliary steps in this
direct circle proof.
-/

@[expose] public section

open Polynomial

namespace PathLaws

/-- The derivatives of the Hermite generating function, using
`Polynomial.hermite_succ` in this direct circle proof. -/
theorem hermite_generating_iteratedDeriv (n : ℕ) (x z : ℂ) :
    iteratedDeriv n (fun t : ℂ => Complex.exp (x * t - t ^ 2 / 2)) z =
      aeval (x - z) (hermite n) * Complex.exp (x * z - z ^ 2 / 2) := by
  induction n generalizing z with
  | zero => simp [iteratedDeriv_zero, hermite_zero]
  | succ n ih =>
    -- Differentiate the induction hypothesis, applying the affine chain rule.
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun t : ℂ =>
      Complex.exp (x * t - t ^ 2 / 2)) = fun t =>
      aeval (x - t) (hermite n) * Complex.exp (x * t - t ^ 2 / 2) from funext ih]
    have hp : HasDerivAt (fun t : ℂ => aeval (x - t) (hermite n))
        (-(aeval (x - z) (derivative (hermite n)))) z := by
      convert (Polynomial.hasDerivAt_aeval (hermite n) (x - z)).comp z
        ((hasDerivAt_const z x).sub (hasDerivAt_id z)) using 1
      · rfl
      · simp
    have he : HasDerivAt (fun t : ℂ => Complex.exp (x * t - t ^ 2 / 2))
        ((x - z) * Complex.exp (x * z - z ^ 2 / 2)) z := by
      convert (((hasDerivAt_const z x).mul (hasDerivAt_id z)).sub
        (((hasDerivAt_id z).pow 2).div_const 2)).cexp using 1
      all_goals simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
      all_goals ring
    change deriv ((fun t : ℂ => aeval (x - t) (hermite n)) * (fun t => Complex.exp (x * t - t ^ 2 /
      2))) z = _
    rw [(hp.mul he).deriv, hermite_succ, map_sub, map_mul, aeval_X]
    ring

/-- The generating-function coefficient follows from
`DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul`.
`ContinuousOn.circleIntegrable` supplies the separate integrability claim. -/
theorem hermite_generating_circle (n : ℕ) (x : ℂ) (r : ℝ) (hr : 0 < r) :
    CircleIntegrable (fun z : ℂ => (1 / z ^ (n + 1)) *
      Complex.exp (x * z - z ^ 2 / 2)) 0 r ∧
    (∮ z in C(0, r), (1 / z ^ (n + 1)) * Complex.exp (x * z - z ^ 2 / 2)) =
      (2 * Real.pi * Complex.I / n.factorial) * aeval x (hermite n) := by
  -- The denominator is nonzero on the positive-radius circle.
  have hc : ContinuousOn (fun z : ℂ => (1 / z ^ (n + 1)) *
      Complex.exp (x * z - z ^ 2 / 2)) (Metric.sphere 0 r) := by
    apply (continuousOn_const.div (continuousOn_id.pow _) ?_).mul
      ((continuous_const.mul continuous_id |>.sub (continuous_id.pow 2 |>.div_const
        2)).cexp.continuousOn)
    intro z hz
    apply pow_ne_zero
    intro hz0
    change z = 0 at hz0
    subst z
    simp only [Metric.mem_sphere, dist_self] at hz
    exact hr.ne' hz.symm
  refine ⟨hc.circleIntegrable hr.le, ?_⟩
  -- Evaluate the Cauchy formula at zero using the derivative identity.
  have hd : Differentiable ℂ (fun z : ℂ => Complex.exp (x * z - z ^ 2 / 2)) := by
    fun_prop
  have h := (hd.differentiableOn (s := Metric.closedBall (0 : ℂ)
    r)).circleIntegral_one_div_sub_center_pow_smul hr n
  simpa [hermite_generating_iteratedDeriv, smul_eq_mul] using h

/-- The positive-radius coefficient formula in angular coordinates, including
its interval integrability, from `hermite_generating_circle`. -/
theorem hermite_generating_angle (n : ℕ) (x : ℂ) (r : ℝ) (hr : 0 < r) :
    IntervalIntegrable (fun θ : ℝ => (circleMap 0 r θ * Complex.I) *
      ((1 / (circleMap 0 r θ) ^ (n + 1)) *
        Complex.exp (x * circleMap 0 r θ - (circleMap 0 r θ) ^ 2 / 2)))
      MeasureTheory.volume 0 (2 * Real.pi) ∧
    (∫ θ : ℝ in 0..2 * Real.pi, (circleMap 0 r θ * Complex.I) *
      ((1 / (circleMap 0 r θ) ^ (n + 1)) *
        Complex.exp (x * circleMap 0 r θ - (circleMap 0 r θ) ^ 2 / 2))) =
      (2 * Real.pi * Complex.I / n.factorial) * aeval x (hermite n) := by
  -- Parametrize the Cauchy integral and retain integrability of its pullback.
  have h := hermite_generating_circle n x r hr
  refine ⟨?_, ?_⟩
  · have hi : IntervalIntegrable (fun θ : ℝ => (1 / (circleMap 0 r θ) ^ (n + 1)) *
        Complex.exp (x * circleMap 0 r θ - (circleMap 0 r θ) ^ 2 / 2))
        MeasureTheory.volume 0 (2 * Real.pi) := h.1
    exact hi.continuousOn_mul
      ((continuous_circleMap 0 r).mul continuous_const).continuousOn
  · simpa only [circleIntegral, deriv_circleMap, smul_eq_mul] using h.2

/-- The angular coefficient identity from `hermite_generating_angle`, with the
Gaussian and factorial normalization of `hermiteMode`. The Gaussian
normalization is the one in Adler–van Moerbeke (7.2); the coefficient identity
is an auxiliary step in this direct circle proof. -/
theorem hermiteMode_angle (n : ℕ) (x r : ℝ) (hr : 0 < r) :
    IntervalIntegrable (fun θ : ℝ => (circleMap 0 r θ * Complex.I) *
      ((1 / (circleMap 0 r θ) ^ (n + 1)) *
        Complex.exp ((x : ℂ) * circleMap 0 r θ - (circleMap 0 r θ) ^ 2 / 2)))
      MeasureTheory.volume 0 (2 * Real.pi) ∧
    ((2 * Real.pi * Complex.I / n.factorial) * (hermiteMode n x : ℂ)) =
      ((Real.sqrt (ProbabilityTheory.gaussianPDFReal 0 1 x) / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)
        *
        (∫ θ : ℝ in 0..2 * Real.pi, (circleMap 0 r θ * Complex.I) *
          ((1 / (circleMap 0 r θ) ^ (n + 1)) *
            Complex.exp ((x : ℂ) * circleMap 0 r θ - (circleMap 0 r θ) ^ 2 / 2))) := by
  -- Insert the real Gaussian and factorial normalization in the angle formula.
  have h := hermite_generating_angle n (x : ℂ) r hr
  refine ⟨h.1, ?_⟩
  rw [h.2]
  have hp : (aeval (x : ℂ) (hermite n)) = ((aeval x (hermite n) : ℝ) : ℂ) := by
    exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) x (hermite n)
  rw [hp]
  simp only [hermiteMode, Complex.ofReal_div, Complex.ofReal_mul]
  ring

/-- The zero-mean unit-variance case of `ProbabilityTheory.gaussianPDFReal_def`. -/
private theorem gaussianPDFReal_zero_one (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 1
  ring_nf

/-- The normalized Hermite mode in Adler–van Moerbeke (7.2), expressed in the
unit-variance coordinate. -/
theorem hermiteMode_normalization (n : ℕ) (x : ℝ) :
    hermiteMode n x = aeval x (hermite n) *
      ((Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ * Real.exp (-(x ^ 2 / 4))) /
      Real.sqrt (n.factorial : ℝ) := by
  -- Insert the common density expansion, then take its nonnegative square root.
  have hg := gaussianPDFReal_zero_one x
  rw [hermiteMode, hg, Real.sqrt_mul (by positivity), Real.sqrt_inv, ← Real.exp_half]
  congr 2
  congr 1
  ring_nf

/-- The phase of the Hermite generating-function integral on a circle. -/
noncomputable def hermiteCirclePhase (n : ℕ) (x r θ : ℝ) : ℂ :=
  ((x * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
    ((r ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) -
    ((n : ℂ) * (θ : ℂ)) * Complex.I

/-- The real difference in the Hermite circle phase follows from the double-angle
identity `Real.cos_two_mul`; this phase calculation is an auxiliary step in the
direct circle proof. -/
theorem hermiteCirclePhase_real_difference (n : ℕ) (x r θ : ℝ) :
    (hermiteCirclePhase n x r θ - hermiteCirclePhase n x r 0).re =
      r * (Real.cos θ - 1) * (x - r * (Real.cos θ + 1)) := by
  -- Take real parts and use the double-angle identity.
  have h (a t : ℝ) :
      ((a : ℂ) * Complex.exp ((t : ℂ) * Complex.I)).re = a * Real.cos t := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hphase (t : ℝ) : (((n : ℂ) * (t : ℂ)) * Complex.I).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  simp only [hermiteCirclePhase, Complex.sub_re, h, hphase, sub_zero, mul_zero,
    Real.cos_zero, mul_one, Real.cos_two_mul]
  ring

/-- A Gaussian envelope for the Hermite circle phase, using
`Real.cos_le_one_sub_mul_cos_sq`; this bound is an auxiliary step in the direct
circle proof. -/
theorem hermiteCirclePhase_gaussian_bound (n : ℕ) (x r θ : ℝ)
    (hr : 0 ≤ r) (hx : 2 * r ≤ x) (hθ : |θ| ≤ Real.pi) :
    ‖Complex.exp (hermiteCirclePhase n x r θ - hermiteCirclePhase n x r 0)‖ ≤
      Real.exp (-(2 / Real.pi ^ 2 * r * (x - 2 * r)) * θ ^ 2) := by
  -- Reduce the exponential bound to the exact real-part identity.
  rw [Complex.norm_exp, hermiteCirclePhase_real_difference]
  apply Real.exp_le_exp.mpr
  have hleft : r * (Real.cos θ - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr (Real.cos_le_one θ))
  have hright : x - 2 * r ≤ x - r * (Real.cos θ + 1) := by
    nlinarith [mul_nonneg hr (sub_nonneg.mpr (Real.cos_le_one θ))]
  -- Apply the cosine chord estimate on the principal angle interval.
  have hchord := Real.cos_le_one_sub_mul_cos_sq hθ
  calc
    _ ≤ r * (Real.cos θ - 1) * (x - 2 * r) :=
      mul_le_mul_of_nonpos_left hright hleft
    _ ≤ r * (-(2 / Real.pi ^ 2 * θ ^ 2)) * (x - 2 * r) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hr) (sub_nonneg.mpr hx)
    _ = _ := by ring

/-- Remove the constant term in the turning-point substitution for the Hermite
circle phase, using `Complex.exp_add` for the double-angle term. -/
theorem hermiteCirclePhase_compensated (n : ℕ) (a b u h s : ℝ)
    (ha : a ^ 2 = (n : ℝ)) :
    let w : ℂ := ((1 - h : ℝ) : ℂ) * Complex.exp (((h * s : ℝ) : ℂ) * Complex.I)
    hermiteCirclePhase n (2 * a + b * u) (a * (1 - h)) (h * s) -
      ((3 * (n : ℝ) / 2 + a * b * u + (n : ℝ) * Real.log (1 - h) : ℝ) : ℂ) =
      (n : ℂ) * (2 * w - w ^ 2 / 2 - 3 / 2 -
        (Real.log (1 - h) : ℂ) - Complex.I * (h * s : ℝ)) +
      ((a * b * u : ℝ) : ℂ) * (w - 1) := by
  -- Replace the double-angle exponential by the square of the single angle.
  have hexp : Complex.exp (((2 * (h * s) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((h * s : ℝ) : ℂ) * Complex.I) ^ 2 := by
    rw [pow_two, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  -- Expand the phase, using the turning-point relation for the radius.
  dsimp only
  rw [hermiteCirclePhase, hexp]
  push_cast
  have ha' : (a : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast ha
  rw [← ha']
  ring

/-- The angular integrand is the exponential of the circle phase with its
radius and Jacobian factors, by `circleMap_zero` and `Complex.exp_sub`.
This pointwise identity is used in the direct circle proof. -/
theorem hermiteCirclePhase_integrand (n : ℕ) (x r θ : ℝ) (hr : r ≠ 0) :
    (circleMap 0 r θ * Complex.I) *
      ((1 / (circleMap 0 r θ) ^ (n + 1)) *
        Complex.exp ((x : ℂ) * circleMap 0 r θ - (circleMap 0 r θ) ^ 2 / 2)) =
      Complex.I * ((r : ℂ) ^ n)⁻¹ * Complex.exp (hermiteCirclePhase n x r θ) := by
  -- Use the exponential addition formula for the double angle and Fourier factor.
  have he : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) ^ 2 := by
    rw [pow_two, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hp : Complex.exp (((n : ℂ) * (θ : ℂ)) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) ^ n := by
    rw [mul_assoc, Complex.exp_nat_mul]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hz : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  -- Cancel the radius and angular factors in the Cauchy denominator.
  have hphase : Complex.exp (hermiteCirclePhase n x r θ) =
      Complex.exp ((x : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 / 2) /
        Complex.exp (((n : ℂ) * (θ : ℂ)) * Complex.I) := by
    rw [hermiteCirclePhase, he, Complex.exp_sub]
    congr 1
    push_cast
    ring_nf
  rw [hphase, hp]
  simp only [circleMap_zero, pow_succ, mul_pow, div_eq_mul_inv]
  field_simp

/-- The actual normalized Hermite mode has the phase integral obtained from
`hermiteMode_angle` and `hermiteCirclePhase_integrand`, with an
interval-integrable integrand. -/
theorem hermiteMode_circlePhase (n : ℕ) (x r : ℝ) (hr : 0 < r) :
    IntervalIntegrable (fun θ : ℝ => Complex.exp (hermiteCirclePhase n x r θ))
      MeasureTheory.volume 0 (2 * Real.pi) ∧
    ((2 * Real.pi * Complex.I / n.factorial) * (hermiteMode n x : ℂ)) =
      ((Real.sqrt (ProbabilityTheory.gaussianPDFReal 0 1 x) / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)
        *
      (Complex.I * ((r : ℂ) ^ n)⁻¹) *
      (∫ θ : ℝ in 0..2 * Real.pi, Complex.exp (hermiteCirclePhase n x r θ)) := by
  -- The phase exponential is continuous on the compact angle interval.
  have hc : Continuous (fun θ : ℝ => Complex.exp (hermiteCirclePhase n x r θ)) := by
    unfold hermiteCirclePhase
    fun_prop
  refine ⟨hc.intervalIntegrable _ _, ?_⟩
  -- Substitute the pointwise phase identity into the established mode integral.
  rw [(hermiteMode_angle n x r hr).2]
  have hi : (∫ θ : ℝ in 0..2 * Real.pi, (circleMap 0 r θ * Complex.I) *
      ((1 / (circleMap 0 r θ) ^ (n + 1)) *
        Complex.exp ((x : ℂ) * circleMap 0 r θ - (circleMap 0 r θ) ^ 2 / 2))) =
      (∫ θ : ℝ in 0..2 * Real.pi, (Complex.I * ((r : ℂ) ^ n)⁻¹) *
        Complex.exp (hermiteCirclePhase n x r θ)) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact hermiteCirclePhase_integrand n x r θ hr.ne'
  rw [hi, intervalIntegral.integral_const_mul]
  ring

open Set MeasureTheory in
/-- Rescale the centered period in `hermiteMode_circlePhase` and extend its
real integrand by zero off the scaled interval. -/
theorem hermiteMode_scaled_circle (n : ℕ) (x r h c : ℝ) (hr : 0 < r) (hh : 0 < h) :
    let f := {s : ℝ | |h*s| ≤ Real.pi}.indicator (fun s =>
      (Complex.exp (hermiteCirclePhase n x r (h*s) - (c : ℂ))).re)
    Integrable f ∧ hermiteMode n x =
      (Real.sqrt (n.factorial : ℝ) * Real.sqrt (ProbabilityTheory.gaussianPDFReal 0 1 x) *
        (r ^ n)⁻¹ * Real.exp c * h / (2 * Real.pi)) * ∫ s, f s := by
  intro f
  let G (θ : ℝ) := Complex.exp (hermiteCirclePhase n x r θ)
  let H (θ : ℝ) := Complex.exp (hermiteCirclePhase n x r θ - (c : ℂ))
  let A := Real.pi / h
  -- The zero extension agrees with the scaled phase on the compact angle interval.
  have hset : {s : ℝ | |h*s| ≤ Real.pi} = Icc (-A) A := by
    ext s
    change |h*s| ≤ Real.pi ↔ -A ≤ s ∧ s ≤ A
    dsimp [A]
    rw [abs_le, ← neg_div, div_le_iff₀ hh, le_div_iff₀ hh, mul_comm s h]
  have hH : Continuous H := by unfold H hermiteCirclePhase; fun_prop
  have hF : Continuous (fun s : ℝ => (H (h*s)).re) := by fun_prop
  have hA : 0 < A := div_pos Real.pi_pos hh
  have hfi : Integrable f := by
    change Integrable ({s : ℝ | |h*s| ≤ Real.pi}.indicator (fun s => (H (h*s)).re))
    rw [hset]
    exact hF.integrableOn_Icc.integrable_indicator measurableSet_Icc
  refine ⟨hfi, ?_⟩
  -- Periodicity of the Cauchy integrand permits centering its angle interval.
  have hper : Function.Periodic G (2 * Real.pi) := by
    intro θ
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    apply mul_left_cancel₀ (show Complex.I * ((r : ℂ)^n)⁻¹ ≠ 0 from
      mul_ne_zero Complex.I_ne_zero (inv_ne_zero (pow_ne_zero n hrC)))
    unfold G
    simp only [← hermiteCirclePhase_integrand n x r _ hr.ne', periodic_circleMap 0 r θ]
  have hperiod : (∫ θ in 0..2 * Real.pi, G θ) = ∫ θ in -Real.pi..Real.pi, G θ := by
    simpa only [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      hper.intervalIntegral_add_eq 0 (-Real.pi)
  -- Extract the constant phase, apply the angle Jacobian and take real parts.
  have hGH : (∫ θ in -Real.pi..Real.pi, G θ) =
      (Real.exp c : ℂ) * ∫ θ in -Real.pi..Real.pi, H θ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [G, H, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    ring
  have hscale : h • (∫ s in -A..A, H (h*s)) = ∫ θ in -Real.pi..Real.pi, H θ := by
    simpa only [A, mul_neg, mul_div_cancel₀ _ hh.ne', mul_comm h Real.pi] using
      (intervalIntegral.smul_integral_comp_mul_left (a := -A) (b := A) H h)
  have hreal : (∫ s in -A..A, H (h*s)).re = ∫ s, f s := by
    have hi : Continuous (fun s : ℝ => H (h*s)) := by fun_prop
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm
      (hi.intervalIntegrable (-A) A)]
    change (∫ s in -A..A, (H (h*s)).re) =
      ∫ s, {s : ℝ | |h*s| ≤ Real.pi}.indicator (fun s => (H (h*s)).re) s
    rw [hset, integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by linarith),
      integral_Icc_eq_integral_Ioc]
  let B := Real.sqrt (n.factorial : ℝ) * Real.sqrt (ProbabilityTheory.gaussianPDFReal 0 1 x) *
    (r ^ n)⁻¹ * Real.exp c * h / (2 * Real.pi)
  have hmode := (hermiteMode_circlePhase n x r hr).2
  change _ = _ * _ * (∫ θ in 0..2 * Real.pi, G θ) at hmode
  rw [hperiod, hGH, ← hscale, Complex.real_smul] at hmode
  have hs : (Real.sqrt (n.factorial : ℝ) : ℂ)^2 = (n.factorial : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n.factorial : (0 : ℝ) ≤ n.factorial)
  have he : (hermiteMode n x : ℂ) = (B : ℂ) * ∫ s in -A..A, H (h*s) := by
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hfct : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hsq : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show 0 < Real.sqrt (n.factorial : ℝ) by positivity).ne'
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    dsimp [B]
    push_cast
    field_simp at hmode ⊢
    have hratio : (n.factorial : ℂ) *
        ((Real.sqrt (ProbabilityTheory.gaussianPDFReal 0 1 x) / Real.sqrt (n.factorial : ℝ) : ℝ) :
          ℂ) =
        (Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (ProbabilityTheory.gaussianPDFReal 0 1 x) :
          ℂ) := by
      rw [Complex.ofReal_div, ← hs]
      field_simp
    rw [hratio] at hmode
    rw [← Complex.ofReal_exp]
    linear_combination hmode
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hreal] using congrArg Complex.re he

/-- Evaluate the scaled Hermite prefactor using
`Stirling.log_stirlingSeq_formula` and the unit-variance Gaussian density. -/
theorem hermiteCircle_stirling_prefactor (n : ℕ) (b h u : ℝ) (hn : 0 < n)
    (hh : 0 < h) (hh₁ : h < 1) (hlog : Real.log h = -(1/3) * Real.log (n : ℝ)) :
    let a := Real.sqrt (n : ℝ)
    let x := 2*a+b*u
    let r := a*(1-h)
    let c := 3*(n : ℝ)/2+a*b*u+(n : ℝ)*Real.log (1-h)
    (n : ℝ)^((1 : ℝ)/12) *
      (Real.sqrt (n.factorial : ℝ) * Real.sqrt (ProbabilityTheory.gaussianPDFReal 0 1 x) *
        (r^n)⁻¹ * Real.exp c * h / (2*Real.pi)) =
      Real.sqrt (Stirling.stirlingSeq n / Real.sqrt Real.pi) *
        Real.exp (-(b*u)^2/4) / (2*Real.pi) := by
  intro a x r c
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < a := Real.sqrt_pos.mpr hnR
  have hr : 0 < r := mul_pos ha (sub_pos.mpr hh₁)
  have hs : 0 < Stirling.stirlingSeq n := by unfold Stirling.stirlingSeq; positivity
  -- Take logarithms of the positive factors to expose their cancellations.
  have hg := gaussianPDFReal_zero_one x
  rw [hg]
  apply Real.log_injOn_pos
  · change 0 < _
    positivity
  · change 0 < _
    positivity
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_sqrt, Real.log_inv,
    Real.log_pow, Real.log_exp, Real.log_rpow hnR]
  rw [Stirling.log_stirlingSeq_formula, hlog]
  have hrad : Real.log r = Real.log (n : ℝ)/2 + Real.log (1-h) := by
    rw [show r = a*(1-h) from rfl, Real.log_mul ha.ne' (sub_pos.mpr hh₁).ne',
      show a = Real.sqrt (n : ℝ) from rfl, Real.log_sqrt hnR.le]
  rw [hrad, Real.log_div hnR.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_mul two_ne_zero hnR.ne']
  -- The quadratic Gaussian cancels the linear shift and the leading saddle exponent.
  have ha₂ : a^2 = (n : ℝ) := Real.sq_sqrt hnR.le
  dsimp only [x, c]
  linear_combination -ha₂

end PathLaws
