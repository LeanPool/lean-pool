/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteEdgeCircle
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Hermite edge circle estimates

Elementary estimates for the direct circle-integral approach to the normalized
edge limit. The phase, Cauchy integral, and Gaussian bounds below are auxiliary
steps in this direct proof; equation (7.2) of Adler–van Moerbeke supplies only
the Hermite normalization recorded in `hermiteMode_normalization`.
-/

@[expose] public section

namespace PathLaws
open Set Filter MeasureTheory
open scoped Topology

/-- The scaled circle variable has first-order displacement `-1 + i s`,
by `HasDerivAt.tendsto_slope_zero`; this is an auxiliary phase estimate in the
direct circle proof. -/
theorem hermiteCircle_scaled_displacement (s : ℝ) :
    Filter.Tendsto
      (fun h : ℂ => (((1 - h) * Complex.exp (h * ((s : ℂ) * Complex.I))) - 1) / h)
      (𝓝[≠] (0 : ℂ)) (𝓝 (-1 + (s : ℂ) * Complex.I)) := by
  -- Differentiate the scaled circle variable at the turning point.
  have hd : HasDerivAt (fun h : ℂ => (1 - h) * Complex.exp (h * ((s : ℂ) * Complex.I)))
      (-1 + (s : ℂ) * Complex.I) 0 := by
    convert (((hasDerivAt_const (0 : ℂ) 1).sub (hasDerivAt_id 0)).mul
      (((hasDerivAt_id (0 : ℂ)).mul_const ((s : ℂ) * Complex.I)).cexp)) using 1
    · rfl
    · simp
  -- The derivative is the limit of the corresponding difference quotient.
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero

/-- The turning-point angular integrand is the exponential of the compensated
phase, by `hermiteCirclePhase_integrand` and `hermiteCirclePhase_compensated`
as an auxiliary identity in the direct circle proof. -/
theorem hermiteCircle_scaled_integrand (n : ℕ) (a b u h s : ℝ)
    (ha : a ^ 2 = (n : ℝ)) (hr : a * (1 - h) ≠ 0) :
    let r := a * (1 - h)
    let w : ℂ := ((1 - h : ℝ) : ℂ) * Complex.exp (((h * s : ℝ) : ℂ) * Complex.I)
    let c : ℂ := ((3 * (n : ℝ) / 2 + a * b * u + (n : ℝ) * Real.log (1 - h) : ℝ) : ℂ)
    (circleMap 0 r (h * s) * Complex.I) *
      ((1 / (circleMap 0 r (h * s)) ^ (n + 1)) *
        Complex.exp (((2 * a + b * u : ℝ) : ℂ) * circleMap 0 r (h * s) -
          (circleMap 0 r (h * s)) ^ 2 / 2)) =
      Complex.I * ((r : ℂ) ^ n)⁻¹ * Complex.exp c *
        Complex.exp ((n : ℂ) * (2 * w - w ^ 2 / 2 - 3 / 2 -
          (Real.log (1 - h) : ℂ) - Complex.I * (h * s : ℝ)) +
          ((a * b * u : ℝ) : ℂ) * (w - 1)) := by
  -- Apply the circle parametrization and the exact compensated phase identity.
  dsimp only
  rw [hermiteCirclePhase_integrand n _ _ _ hr]
  have hp := hermiteCirclePhase_compensated n a b u h s ha
  dsimp only at hp
  rw [← hp, Complex.exp_sub]
  have hc : Complex.exp
      ((3 * (n : ℝ) / 2 + a * b * u + (n : ℝ) * Real.log (1 - h) : ℝ) : ℂ) ≠ 0 :=
    Complex.exp_ne_zero _
  field_simp

/-- Bound the real logarithmic remainder through cubic order at the inward
radius using `Real.hasDerivAt_log` and `monotoneOn_of_deriv_nonneg`. -/
theorem inwardRadius_log_remainder (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    0 ≤ -Real.log (1 - x) - x - x ^ 2 / 2 - x ^ 3 / 3 ∧
      -Real.log (1 - x) - x - x ^ 2 / 2 - x ^ 3 / 3 ≤ x ^ 4 / 2 := by
  -- Differentiate the remainder and its difference from the quartic bound.
  let f : ℝ → ℝ := fun y => -Real.log (1 - y) - y - y ^ 2 / 2 - y ^ 3 / 3
  let g : ℝ → ℝ := fun y => y ^ 4 / 2 - f y
  let s : Set ℝ := Icc 0 (1 / 2)
  have hdomain (y : ℝ) (hy : y ∈ s) : 0 < 1 - y := by
    have : y ≤ 1 / 2 := hy.2
    linarith
  have hf (y : ℝ) (hy : y ∈ s) : HasDerivAt f (y ^ 3 / (1 - y)) y := by
    have hlog := (Real.hasDerivAt_log (hdomain y hy).ne').comp y
      ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y))
    convert (((hlog.neg.sub (hasDerivAt_id y)).sub
      (((hasDerivAt_id y).pow 2).div_const 2)).sub
      (((hasDerivAt_id y).pow 3).div_const 3)) using 1
    · ext z
      simp only [f, Pi.sub_apply, Pi.neg_apply, Function.comp_apply, Pi.pow_apply, id_eq,
        div_eq_mul_inv]
    · norm_num [id_eq]
      field_simp [(hdomain y hy).ne']
      ring
  have hg (y : ℝ) (hy : y ∈ s) :
      HasDerivAt g (y ^ 3 * (1 - 2 * y) / (1 - y)) y := by
    convert ((((hasDerivAt_id y).pow 4).div_const 2).sub (hf y hy)) using 1
    · ext z
      simp only [f, g, Pi.sub_apply, Pi.pow_apply, id_eq, div_eq_mul_inv]
    · norm_num [id_eq]
      field_simp [(hdomain y hy).ne']
      ring
  -- Both quantities increase from zero on the inward-radius interval.
  have hmonoF : MonotoneOn f s :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hf y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have hm : y ∈ s := interior_subset hy
        rw [(hf y hm).deriv]
        exact div_nonneg (pow_nonneg hm.1 _) (hdomain y hm).le)
  have hmonoG : MonotoneOn g s :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun y hy => (hg y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hg y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have hm : y ∈ s := interior_subset hy
        have hy' : y ≤ 1 / 2 := hm.2
        rw [(hg y hm).deriv]
        exact div_nonneg (mul_nonneg (pow_nonneg hm.1 _) (by linarith)) (hdomain y hm).le)
  have hzero : (0 : ℝ) ∈ s := ⟨le_rfl, by norm_num⟩
  have hxf := hmonoF hzero (show x ∈ s from ⟨hx, hx'⟩) hx
  have hxg := hmonoG hzero (show x ∈ s from ⟨hx, hx'⟩) hx
  have hg0 : 0 ≤ g x := by simpa [g, f] using hxg
  exact ⟨by simpa [f] using hxf, sub_nonneg.mp hg0⟩

private theorem edge_exp_remainder (t : ℂ) :
    Tendsto (fun h : ℝ =>
      (Complex.exp ((h : ℂ) * t) -
        (1 + (h : ℂ) * t + ((h : ℂ) * t)^2 / 2 + ((h : ℂ) * t)^3 / 6)) /
          (h : ℂ)^3) (𝓝[>] 0) (𝓝 0) := by
  -- Pull the exponential Taylor remainder back along the scaled angle.
  by_cases ht : t = 0
  · subst t
    simp
  have hc : Tendsto (fun h : ℝ => (h : ℂ) * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).mul_const t
  have he := ((Complex.exp_sub_sum_range_succ_isLittleO_pow 3).tendsto_div_nhds_zero.comp
    hc).mul_const
    (t ^ 3)
  rw [zero_mul] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast (show 0 < h from hh).ne'
  simp only [Function.comp_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  field_simp

private theorem edge_log_remainder :
    Tendsto (fun h : ℝ =>
      ((-Real.log (1 - h) - h - h ^ 2 / 2 - h ^ 3 / 3 : ℝ) : ℂ) / (h : ℂ)^3)
      (𝓝[>] 0) (𝓝 0) := by
  -- Divide the real quartic bound by the positive cubic scale.
  have hb : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioc 0 (1 / 2) :=
    Ioc_mem_nhdsGT (by norm_num)
  have ht : Tendsto (fun h : ℝ => h / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_id.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).div_const 2
  have hlim : Tendsto (fun h : ℝ => (-Real.log (1 - h) - h - h ^ 2 / 2 - h ^ 3 / 3) / h^3)
      (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · filter_upwards [hb] with h hh
      exact div_nonneg (inwardRadius_log_remainder h hh.1.le hh.2).1 (pow_nonneg hh.1.le _)
    · filter_upwards [hb] with h hh
      apply (div_le_iff₀ (pow_pos hh.1 3)).2
      calc
        _ ≤ h^4 / 2 := (inwardRadius_log_remainder h hh.1.le hh.2).2
        _ = _ := by ring
  simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_zero] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp hlim

/-- Identify the cubic phase after lower-order cancellation using
`edge_exp_remainder` and `edge_log_remainder`. -/
theorem hermiteCircle_compensated_cubic (s : ℝ) :
    Tendsto (fun h : ℝ =>
      let w := (1 - (h : ℂ)) * Complex.exp ((h : ℂ) * ((s : ℂ) * Complex.I))
      (2*w - w^2/2 - 3/2 - (Real.log (1-h) : ℂ) - (h : ℂ) * ((s : ℂ) * Complex.I)) /
        (h : ℂ)^3)
      (𝓝[>] 0) (𝓝 (-(-1 + (s : ℂ) * Complex.I)^3 / 3)) := by
  let t : ℂ := (s : ℂ) * Complex.I
  -- Separate the two exponential remainders and the logarithmic remainder.
  have h₁ := edge_exp_remainder t
  have h₂ := edge_exp_remainder (2*t)
  have hc : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hm := (tendsto_const_nhds (x := (1 : ℂ))).sub hc
  have he := (((hm.const_mul 2).mul h₁).sub ((hm.pow 2 |>.div_const 2).mul h₂)).add
    edge_log_remainder
  simp only [mul_zero, sub_zero, add_zero] at he
  -- Collect the polynomial terms after cancellation through quadratic order.
  have hp : Tendsto (fun h : ℝ => -(-1+t)^3/3 +
      (h : ℂ) * ((2*t)^3/6 - (2*t)^2/4 - t^3/3) +
      (h : ℂ)^2 * (-(2*t)^3/12))
      (𝓝[>] 0) (𝓝 (-(-1+t)^3/3)) := by
    simpa using ((tendsto_const_nhds.add (hc.mul_const
      ((2*t)^3/6 - (2*t)^2/4 - t^3/3))).add
        ((hc.pow 2).mul_const (-(2*t)^3/12)))
  have ht := he.add hp
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast (show 0 < h from hh).ne'
  dsimp only
  have ha : ((1-(h : ℂ)) * Complex.exp ((h : ℂ) * t))^2 =
      (1-(h : ℂ))^2 * Complex.exp ((h : ℂ) * (2*t)) := by
    rw [mul_pow, pow_two (Complex.exp _), ← Complex.exp_add]
    congr 2
    ring
  change _ = (2*((1-(h : ℂ))*Complex.exp ((h : ℂ)*t)) -
    ((1-(h : ℂ))*Complex.exp ((h : ℂ)*t))^2/2 - 3/2 -
    (Real.log (1-h) : ℂ) - (h : ℂ)*t)/(h : ℂ)^3
  rw [ha]
  push_cast
  field_simp
  ring

private theorem airyContour_norm (u s : ℝ) :
    ‖Complex.exp ((1 + (s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (s : ℂ)*Complex.I))‖ =
      Real.exp (1/3-u) * Real.exp (-(1 : ℝ)*s^2) := by
  -- The real part of the cubic exponent is quadratic in the contour parameter.
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp [pow_succ, Complex.mul_re, Complex.mul_im]
  ring

/-- The complex Airy contour integrand on the line with real part one is
integrable by `airyContour_norm` and `integrable_exp_neg_mul_sq`. -/
theorem airyContour_exponential_integrable (u : ℝ) :
    Integrable (fun s : ℝ => Complex.exp
      ((1 + (s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (s : ℂ)*Complex.I))) := by
  -- Integrate the Gaussian norm of the exponential.
  exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
    (Real.exp (1/3-u))).mono (by fun_prop)
      (ae_of_all _ fun s => (airyContour_norm u s).le.trans (le_abs_self _))

/-- Take the real part of `airyContour_exponential_integrable` using
`MeasureTheory.Integrable.re`. -/
theorem airyContour_integrable (u : ℝ) :
    Integrable (fun s : ℝ => (Complex.exp
      ((1 + (s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (s : ℂ)*Complex.I))).re) :=
  (airyContour_exponential_integrable u).re

/-- The vertical Airy contour integral depends continuously on its real parameter
by `airyContour_norm` and `tendsto_integral_filter_of_dominated_convergence`. -/
theorem continuous_airyContour :
    (∀ u : ℝ, Integrable (fun s : ℝ => (Complex.exp
      ((1 + (s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (s : ℂ)*Complex.I))).re)) ∧
    Continuous (fun u : ℝ => (2 * Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
      ((1 + (s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (s : ℂ)*Complex.I))).re) := by
  refine ⟨airyContour_integrable, ?_⟩
  -- Dominate nearby contours by one Gaussian and use pointwise continuity.
  apply Continuous.const_mul _ _
  apply continuous_iff_continuousAt.mpr
  intro u
  apply tendsto_integral_filter_of_dominated_convergence
    (fun s => Real.exp (1/3-(u-1)) * Real.exp (-(1 : ℝ)*s^2))
  · exact Eventually.of_forall fun _ => (show Continuous (fun s : ℝ => (Complex.exp
        ((1 + (s : ℂ)*Complex.I)^3/3 - (_ : ℂ)*(1 + (s : ℂ)*Complex.I))).re) from
        by fun_prop).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (show u-1 < u by linarith)] with v hv
    refine ae_of_all _ fun s => (Complex.abs_re_le_norm _).trans ?_
    rw [airyContour_norm]
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
    have : u - 1 < v := hv
    linarith
  · exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _
  · exact ae_of_all _ fun s => (show Continuous (fun v : ℝ => (Complex.exp
        ((1 + (s : ℂ)*Complex.I)^3/3 - (v : ℂ)*(1 + (s : ℂ)*Complex.I))).re) from
        by fun_prop).continuousAt

/-- Combine `hermiteCirclePhase_gaussian_bound` with
`inwardRadius_log_remainder` to dominate the compensated integrand. -/
theorem hermiteCircle_compensated_gaussian (n : ℕ) (a b h M u s : ℝ)
    (ha : 0 < a) (ha₂ : a ^ 2 = (n : ℝ)) (hh : 0 < h) (hh₂ : h ≤ 1 / 2)
    (hn : (n : ℝ) * h ^ 3 = 1) (hab : a * b * h = 1)
    (hM : h * M ≤ 1) (hu : -M ≤ u) (hs : |h * s| ≤ Real.pi) :
    ‖Complex.exp (hermiteCirclePhase n (2 * a + b * u) (a * (1 - h)) (h * s) -
      ((3 * (n : ℝ) / 2 + a * b * u + (n : ℝ) * Real.log (1 - h) : ℝ) : ℂ))‖ ≤
      Real.exp (1 + M) * Real.exp (-(1 / Real.pi ^ 2) * s ^ 2) := by
  -- The scaled curvature is the product of the inward radius and the edge gap.
  let r := a * (1 - h)
  let x := 2 * a + b * u
  have hr : 0 < r := mul_pos ha (by linarith)
  have hgap : 1 ≤ 2 + h * u := by
    linarith [mul_le_mul_of_nonneg_left hu hh.le]
  have hcurv : r * (x - 2 * r) * h ^ 2 = (1 - h) * (2 + h * u) := by
    calc
      _ = (1 - h) * (2 * (a ^ 2 * h ^ 3) + (a * b * h) * (h * u)) := by
        dsimp [r, x]
        ring
      _ = _ := by rw [ha₂, hn, hab]; ring
  have hcurv' : 1 / 2 ≤ r * (x - 2 * r) * h ^ 2 := by
    rw [hcurv]
    linarith [mul_le_mul (show 1 / 2 ≤ 1 - h by linarith) hgap
      (by norm_num) (show 0 ≤ 1 - h by linarith)]
  have hx : 2 * r ≤ x := by
    by_contra! hxr
    have := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr hxr.le)) (sq_nonneg h)
    linarith
  -- Bound the constant part of the phase with the real logarithmic remainder.
  let c : ℂ := ((3 * (n : ℝ) / 2 + a * b * u + (n : ℝ) * Real.log (1 - h) : ℝ) : ℂ)
  have hc : (hermiteCirclePhase n x r 0 - c).re =
      (n : ℝ) * (-Real.log (1 - h) - h - h ^ 2 / 2) - u := by
    have hb : a * b * u * h = u := by
      linear_combination u * hab
    simp only [hermiteCirclePhase, Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero,
      mul_one, Complex.sub_re, Complex.ofReal_re]
    dsimp [c, x, r]
    linear_combination
      (2 * (1 - h) - (1 - h)^2/2) * ha₂ - hb
  have hcenter : (hermiteCirclePhase n x r 0 - c).re ≤ 1 + M := by
    rw [hc]
    have hlog := mul_le_mul_of_nonneg_left
      (inwardRadius_log_remainder h hh.le hh₂).2 (Nat.cast_nonneg n)
    have hquart : (n : ℝ) * h ^ 4 = h := by linear_combination h * hn
    linarith [show (n : ℝ) * (-Real.log (1 - h) - h - h ^ 2 / 2) ≤ 1 / 3 + h / 2 by
      linear_combination hlog + hn / 3 + hquart / 2]
  -- Combine the central bound with the Gaussian decay from the circle.
  have hangle :
      (1 / Real.pi ^ 2) * s ^ 2 ≤ (2 / Real.pi ^ 2 * r * (x - 2 * r)) * (h * s) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hcurv' (show 0 ≤ 2 / Real.pi^2 * s^2 by positivity)
    calc
      _ = (2 / Real.pi^2 * s^2) * (1/2) := by ring
      _ ≤ (2 / Real.pi^2 * s^2) * (r * (x - 2*r) * h^2) := hm
      _ = _ := by ring
  change ‖Complex.exp (hermiteCirclePhase n x r (h*s) - c)‖ ≤ _
  rw [show hermiteCirclePhase n x r (h*s) - c =
      (hermiteCirclePhase n x r (h*s) - hermiteCirclePhase n x r 0) +
        (hermiteCirclePhase n x r 0 - c) by ring, Complex.exp_add, norm_mul, mul_comm]
  exact mul_le_mul (by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hcenter)
    ((hermiteCirclePhase_gaussian_bound n x r (h*s) hr.le hx hs).trans
      (Real.exp_le_exp.mpr (by linarith))) (norm_nonneg _) (Real.exp_nonneg _)

/-- Combine `hermiteCircle_scaled_displacement` and
`hermiteCircle_compensated_cubic` to obtain the pointwise phase limit. -/
theorem tendsto_hermiteCircle_compensated_phase {a b h v : ℕ → ℝ} {u : ℝ}
    (hh : Tendsto h atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝 u))
    (hscale : ∀ᶠ n in atTop, (a n) ^ 2 = (n : ℝ) ∧ (n : ℝ) * (h n) ^ 3 = 1 ∧
      a n * b n * h n = 1) (s : ℝ) :
    Tendsto (fun n => hermiteCirclePhase n (2*a n + b n*v n) (a n*(1-h n)) (h n*s) -
      ((3*(n : ℝ)/2 + a n*b n*v n + (n : ℝ)*Real.log (1-h n) : ℝ) : ℂ))
      atTop (𝓝 ((u : ℂ)*(-1+(s : ℂ)*Complex.I) - (-1+(s : ℂ)*Complex.I)^3/3)) := by
  -- Compose the first-order displacement limit with the inward scales.
  have hhpos : ∀ᶠ n in atTop, 0 < h n := (tendsto_nhdsWithin_iff.mp hh).2
  have hhC : Tendsto (fun n => (h n : ℂ)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hh.mono_right nhdsWithin_le_nhds), ?_⟩
    filter_upwards [hhpos] with n hn
    simpa using hn.ne'
  have hd := (hermiteCircle_scaled_displacement s).comp hhC
  have hvc : Tendsto (fun n => (v n : ℂ)) atTop (𝓝 (u : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hv
  -- Add the displacement term to the cubic limit, using the exact compensation.
  have ht := (hvc.mul hd).add ((hermiteCircle_compensated_cubic s).comp hh)
  have hlimit : (u : ℂ)*(-1+(s : ℂ)*Complex.I) + (-(-1+(s : ℂ)*Complex.I)^3)/3 =
      (u : ℂ)*(-1+(s : ℂ)*Complex.I) - (-1+(s : ℂ)*Complex.I)^3/3 := by ring
  rw [← hlimit]
  refine ht.congr' ?_
  filter_upwards [hscale, hhpos] with n hn hpos
  have hc := hermiteCirclePhase_compensated n (a n) (b n) (v n) (h n) s hn.1
  dsimp only at hc
  rw [hc]
  have h₁ : (n : ℂ) * (h n : ℂ)^3 = 1 := by exact_mod_cast hn.2.1
  have h₂ : (a n : ℂ) * (b n : ℂ) * (h n : ℂ) = 1 := by exact_mod_cast hn.2.2
  have h₀ : (h n : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  dsimp only [Function.comp_apply]
  push_cast
  rw [show ((h n : ℂ) * (s : ℂ)) * Complex.I = (h n : ℂ) * ((s : ℂ) * Complex.I) by ring]
  have hd₁ : (n : ℂ) = 1 / (h n : ℂ)^3 := (eq_div_iff (pow_ne_zero _ h₀)).2 h₁
  have hd₂ : (a n : ℂ) * (b n : ℂ) = 1 / (h n : ℂ) := (eq_div_iff h₀).2 h₂
  rw [hd₁, hd₂]
  ring

/-- Pass the zero-extended angle integrals to the vertical Airy contour by
`tendsto_integral_filter_of_dominated_convergence`, using
`tendsto_hermiteCircle_compensated_phase` and `hermiteCircle_compensated_gaussian`. -/
theorem tendsto_hermiteCircle_compensated_integral {a b h v : ℕ → ℝ} {u : ℝ}
    (hh : Tendsto h atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝 u))
    (hscale : ∀ᶠ n in atTop, 0 < a n ∧ (a n) ^ 2 = (n : ℝ) ∧
      (n : ℝ) * (h n) ^ 3 = 1 ∧ a n * b n * h n = 1) :
    let f (n : ℕ) := {s : ℝ | |h n*s| ≤ Real.pi}.indicator (fun s =>
      (Complex.exp (hermiteCirclePhase n (2*a n + b n*v n) (a n*(1-h n)) (h n*s) -
        ((3*(n : ℝ)/2 + a n*b n*v n + (n : ℝ)*Real.log (1-h n) : ℝ) : ℂ))).re)
    (∀ᶠ n in atTop, Integrable (f n)) ∧
      Integrable (fun s : ℝ => (Complex.exp
        ((1+(s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1+(s : ℂ)*Complex.I))).re) ∧
      Tendsto (fun n => ∫ s, f n s) atTop (𝓝 (∫ s : ℝ, (Complex.exp
        ((1+(s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1+(s : ℂ)*Complex.I))).re)) := by
  intro f
  let M := 1-u
  let g (s : ℝ) := Real.exp (1+M) * Real.exp (-(1/Real.pi^2)*s^2)
  have hg : Integrable g := (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hh₀ := hh.mono_right nhdsWithin_le_nhds
  -- The cutoff is measurable and the uncompensated angular dependence is continuous.
  have hf (n : ℕ) : AEStronglyMeasurable (f n) := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator
    · unfold hermiteCirclePhase
      fun_prop
    · exact measurableSet_le (by fun_prop) measurable_const
  -- Choose one Gaussian on the eventual range of the scale and spatial coordinates.
  have hb : ∀ᶠ n in atTop, ∀ᵐ s ∂volume, ‖f n s‖ ≤ g s := by
    have hsmall : ∀ᶠ n in atTop, h n ≤ 1/2 :=
      (hh₀.eventually_lt_const (by norm_num)).mono fun _ hn => hn.le
    have hM : ∀ᶠ n in atTop, h n*M ≤ 1 := by
      have ht : Tendsto (fun n => h n*M) atTop (𝓝 0) := by simpa using hh₀.mul_const M
      exact (ht.eventually_lt_const zero_lt_one).mono fun _ hn => hn.le
    have hu : ∀ᶠ n in atTop, -M ≤ v n :=
      (hv.eventually_const_lt (by dsimp [M]; linarith)).mono fun _ hn => hn.le
    filter_upwards [hscale, (tendsto_nhdsWithin_iff.mp hh).2, hsmall, hM, hu] with n
      hn hp hsm hm huv
    refine ae_of_all _ fun s => ?_
    by_cases hs : s ∈ {s : ℝ | |h n*s| ≤ Real.pi}
    · dsimp [f]
      rw [indicator_of_mem hs]
      exact (Complex.abs_re_le_norm _).trans
        (hermiteCircle_compensated_gaussian n _ _ _ _ _ _ hn.1 hn.2.1 hp hsm
          hn.2.2.1 hn.2.2.2 hm huv hs)
    · dsimp [f]
      rw [indicator_of_notMem hs, abs_zero]
      dsimp [g]
      positivity
  refine ⟨hb.mono fun n hn => hg.mono' (hf n) hn, airyContour_integrable u, ?_⟩
  -- Reflect the limiting contour parameter using complex conjugation.
  apply tendsto_integral_filter_of_dominated_convergence g (Eventually.of_forall hf) hb hg
  refine ae_of_all _ fun s => ?_
  have hp := tendsto_hermiteCircle_compensated_phase hh hv (hscale.mono fun _ hn => hn.2) s
  have he := Complex.continuous_re.continuousAt.tendsto.comp hp.cexp
  have heq : (Complex.exp ((u : ℂ)*(-1+(s : ℂ)*Complex.I) -
      (-1+(s : ℂ)*Complex.I)^3/3)).re =
      (Complex.exp ((1+(s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1+(s : ℂ)*Complex.I))).re := by
    rw [← Complex.conj_re (Complex.exp _), ← Complex.exp_conj]
    congr 2
    simp [map_ofNat]
    ring
  rw [heq] at he
  apply he.congr'
  have hangle : Tendsto (fun n => |h n*s|) atTop (𝓝 0) := by
    simpa using (hh₀.mul_const s).abs
  filter_upwards [hangle.eventually_lt_const Real.pi_pos] with n hn
  dsimp [f, Function.comp_def]
  rw [indicator_of_mem (show s ∈ {s : ℝ | |h n*s| ≤ Real.pi} from hn.le)]

/-- The sequential soft-edge mode limit for Adler–van Moerbeke, Lemma 7.2.
The direct circle proof gives convergence of the normalized probabilists'
Hermite mode to the absolutely integrable vertical Airy contour. -/
theorem tendsto_hermiteMode_airyContour (v : ℕ → ℝ) (u : ℝ)
    (hv : Tendsto v atTop (𝓝 u)) :
    Integrable (fun s : ℝ => (Complex.exp
      ((1+(s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1+(s : ℂ)*Complex.I))).re) ∧
    Tendsto (fun n : ℕ => (n : ℝ)^((1 : ℝ)/12) *
      hermiteMode n (2 * Real.sqrt (n : ℝ) + (n : ℝ)^(-(1 : ℝ)/6) * v n))
      atTop (𝓝 ((2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
        ((1+(s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1+(s : ℂ)*Complex.I))).re)) := by
  let a (n : ℕ) := Real.sqrt (n : ℝ)
  let b (n : ℕ) := (n : ℝ)^(-(1 : ℝ)/6)
  let h (n : ℕ) := (n : ℝ)^(-(1 : ℝ)/3)
  -- The inward scale is positive and satisfies the exact turning-point relations.
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0
  have hh₀ : Tendsto h atTop (𝓝 0) := by
    simpa only [Function.comp_def, h, neg_div] using (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 :
      ℝ)/3)).comp
      tendsto_natCast_atTop_atTop
  have hh : Tendsto h atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hh₀, ?_⟩
    exact hn.mono fun n hn' => Real.rpow_pos_of_pos hn' _
  have hscale : ∀ᶠ n in atTop, 0 < a n ∧ (a n)^2 = (n : ℝ) ∧
      (n : ℝ) * (h n)^3 = 1 ∧ a n * b n * h n = 1 := by
    filter_upwards [hn] with n hn'
    refine ⟨Real.sqrt_pos.mpr hn', Real.sq_sqrt hn'.le, ?_, ?_⟩
    · dsimp [h]
      calc
        _ = (n : ℝ) * (n : ℝ)^(-1 : ℝ) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
          norm_num
        _ = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hn'.ne']
    · dsimp [a, b, h]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn', ← Real.rpow_add hn']
      norm_num
  have hi := tendsto_hermiteCircle_compensated_integral hh hv hscale
  -- Stirling supplies the prefactor limit including the angular Jacobian.
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [Function.comp_def, b, neg_div] using (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 :
      ℝ)/6)).comp
      tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun n => Real.exp (-(b n * v n)^2/4)) atTop (𝓝 1) := by
    simpa using (((hb.mul hv).pow 2).neg.div_const 4).rexp
  have hst : Tendsto
      (fun n => Real.sqrt (Stirling.stirlingSeq n / Real.sqrt Real.pi)) atTop (𝓝 1) := by
    have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
    simpa [hπ] using (Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi)).sqrt
  have hp := (hst.mul hg).div_const (2*Real.pi)
  simp only [mul_one, one_div] at hp
  refine ⟨hi.2.1, (hp.mul hi.2.2).congr' ?_⟩
  -- Replace the scaled integral and Stirling factor by the original mode.
  filter_upwards [hn, (tendsto_nhdsWithin_iff.mp hh).2,
    hh₀.eventually_lt_const zero_lt_one] with n hn' hh' hh₁
  have hr : 0 < a n * (1-h n) := mul_pos (Real.sqrt_pos.mpr hn') (sub_pos.mpr hh₁)
  have hm := (hermiteMode_scaled_circle n (2*a n+b n*v n) (a n*(1-h n)) (h n)
    (3*(n : ℝ)/2+a n*b n*v n+(n : ℝ)*Real.log (1-h n)) hr hh').2
  have hlog : Real.log (h n) = -(1/3) * Real.log (n : ℝ) := by
    dsimp [h]
    rw [Real.log_rpow hn']
    ring
  have he := hermiteCircle_stirling_prefactor n (b n) (h n) (v n) (by exact_mod_cast hn')
    hh' hh₁ hlog
  change _ = (n : ℝ)^((1 : ℝ)/12) * hermiteMode n (2*a n+b n*v n)
  rw [hm, ← mul_assoc, he]

end PathLaws
