/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAiryModeLimit

/-! # Outward Hermite circle estimate

The scaled logarithmic and angular estimate used in the circle argument for
Adler–van Moerbeke (2005), Lemma 7.2.
-/

@[expose] public section

namespace PathLaws
open scoped Topology

-- The radius and the spatial lower bound keep the angular coefficient positive.
private theorem inwardRadius_angular_product_le (α h M u : ℝ)
    (hα : 0 < α) (hh : 0 < h) (hr : α * h ≤ 1 / 2)
    (hM : h * M ≤ α) (hu : -M ≤ u) :
    α / 2 ≤ (1 - α * h) * (2 * α + h * u) := by
  have hrad : 1 / 2 ≤ 1 - α * h := by linarith
  have hgap : α ≤ 2 * α + h * u := by
    linarith [mul_le_mul_of_nonneg_left hu hh.le]
  have hp := mul_le_mul hrad hgap hα.le (by linarith : (0 : ℝ) ≤ 1 - α * h)
  linarith

/-- Combine `inwardRadius_log_remainder` with the angular coefficient comparison
needed to apply `hermiteCirclePhase_gaussian_bound` at the outward scaling. -/
theorem inwardRadius_scaled_gaussian_exponent_le (α h M u s : ℝ)
    (hα : 0 < α) (hh : 0 < h) (hr : α * h ≤ 1 / 2)
    (hM : h * M ≤ α) (hu : -M ≤ u) :
    (-Real.log (1 - α * h) - α * h - (α * h)^2 / 2) / h^3 -
        α * u - h * u^2 / 4 - (2 / Real.pi^2) * (1 - α * h) * (2 * α + h * u) * s^2
      ≤ α^3 / 3 + α^4 * h / 2 - α * u - h * u^2 / 4 - (α / Real.pi^2) * s^2 := by
  -- Bound the logarithmic remainder after the cubic scaling.
  have hlog := (inwardRadius_log_remainder (α * h) (mul_nonneg hα.le hh.le) hr).2
  have hratio :
      (-Real.log (1 - α * h) - α * h - (α * h)^2 / 2) / h^3
        ≤ α^3 / 3 + α^4 * h / 2 := by
    apply (div_le_iff₀ (pow_pos hh 3)).2
    nlinarith only [hlog]
  have hproduct := inwardRadius_angular_product_le α h M u hα hh hr hM hu
  have hangle : (α / Real.pi^2) * s^2 ≤
      (2 / Real.pi^2) * (1 - α * h) * (2 * α + h * u) * s^2 := by
    have := mul_le_mul_of_nonneg_left hproduct
      (show 0 ≤ (2 / Real.pi^2) * s^2 by positivity)
    calc
      _ = (2 / Real.pi^2) * s^2 * (α / 2) := by ring
      _ ≤ (2 / Real.pi^2) * s^2 * ((1 - α * h) * (2 * α + h * u)) := this
      _ = _ := by ring
  linarith only [hratio, hangle]

/-- The zero-angle phase at radius `a * (1 - α * h)` relative to the
compensation in `hermiteCircle_stirling_prefactor`, with the turning-point
relations from `tendsto_hermiteMode_airyContour`. -/
theorem hermiteCircle_outward_zero_phase (n a b α h u : ℝ)
    (ha : a ^ 2 = n) (hab : a * b * h = 1) :
    (2 * a + b * u) * (a * (1 - α * h)) - (a * (1 - α * h))^2 / 2 -
        (3 * n / 2 + a * b * u + n * Real.log (1 - α * h)) =
      n * (-Real.log (1 - α * h) - α * h - (α * h)^2 / 2) - α * u := by
  -- Expand the phase and use the two turning-point identities.
  linear_combination
    (3 / 2 - α * h - (α * h)^2 / 2) * ha - α * u * hab

/-- Adapt the earlier prefactor calculation at the outward radius using
`Stirling.log_stirlingSeq_formula` and `hermiteCircle_outward_zero_phase`. -/
theorem hermiteCircle_outward_stirling (n : ℕ) (b h α u : ℝ) (hn : 0 < n)
    (hh : 0 < h) (hr : α * h < 1)
    (hlog : Real.log h = -(1 / 3) * Real.log (n : ℝ))
    (hab : Real.sqrt (n : ℝ) * b * h = 1) :
    let a := Real.sqrt (n : ℝ)
    let x := 2*a+b*u
    let r := a*(1-α*h)
    let c : ℝ := x*r-r^2/2
    (n : ℝ)^((1 : ℝ)/12) *
      (Real.sqrt (n.factorial : ℝ) * Real.sqrt (ProbabilityTheory.gaussianPDFReal 0 1 x) *
        (r^n)⁻¹ * Real.exp c * h / (2*Real.pi)) =
      Real.sqrt (Stirling.stirlingSeq n / Real.sqrt Real.pi) *
        Real.exp ((n : ℝ) * (-Real.log (1-α*h)-α*h-(α*h)^2/2) - α*u - (b*u)^2/4) /
        (2*Real.pi) := by
  intro a x r c
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < a := Real.sqrt_pos.mpr hnR
  have hrpos : 0 < r := mul_pos ha (sub_pos.mpr hr)
  have hs : 0 < Stirling.stirlingSeq n := by unfold Stirling.stirlingSeq; positivity
  have hg : ProbabilityTheory.gaussianPDFReal 0 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 1
    ring_nf
  -- Take logarithms of the positive factors and insert Stirling's formula.
  rw [hg]
  apply Real.log_injOn_pos
  · change 0 < _
    positivity
  · change 0 < _
    positivity
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_sqrt, Real.log_inv,
    Real.log_pow, Real.log_exp, Real.log_rpow hnR]
  rw [Stirling.log_stirlingSeq_formula, hlog]
  have hrad : Real.log r = Real.log (n : ℝ)/2 + Real.log (1-α*h) := by
    rw [show r = a*(1-α*h) from rfl, Real.log_mul ha.ne' (sub_pos.mpr hr).ne',
      show a = Real.sqrt (n : ℝ) from rfl, Real.log_sqrt hnR.le]
  rw [hrad, Real.log_div hnR.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_mul two_ne_zero hnR.ne']
  -- The Gaussian normalization and zero-angle phase leave the spatial decay.
  have ha₂ : a^2 = (n : ℝ) := Real.sq_sqrt hnR.le
  have hp := hermiteCircle_outward_zero_phase (n : ℝ) a b α h u ha₂ hab
  dsimp only [x, c] at *
  nlinarith [sq_nonneg (b*u), hp]

open Set MeasureTheory in
/-- The rescaled actual circle integral is dominated by a full Gaussian
integral, by `hermiteMode_scaled_circle` and
`hermiteCirclePhase_gaussian_bound`. -/
theorem hermiteCircle_outward_integral_bound (n : ℕ) (x r h k : ℝ)
    (hr : 0 < r) (hh : 0 < h) (hx : 2 * r ≤ x) (hk : 0 < k)
    (hcoef : k ≤ (2 / Real.pi ^ 2 * r * (x - 2 * r)) * h ^ 2) :
    let c : ℝ := x*r-r^2/2
    let f := {s : ℝ | |h*s| ≤ Real.pi}.indicator (fun s =>
      (Complex.exp (hermiteCirclePhase n x r (h*s) - (c : ℂ))).re)
    Integrable f ∧ Integrable (fun s : ℝ => Real.exp (-k*s^2)) ∧
      |∫ s, f s| ≤ ∫ s : ℝ, Real.exp (-k*s^2) := by
  intro c f
  have hf : Integrable f := (hermiteMode_scaled_circle n x r h c hr hh).1
  have hg : Integrable (fun s : ℝ => Real.exp (-k*s^2)) := integrable_exp_neg_mul_sq hk
  -- The phase at zero is exactly the real constant extracted from the integral.
  have hc : hermiteCirclePhase n x r 0 = (c : ℂ) := by
    simp [hermiteCirclePhase, c]
  have hb (s : ℝ) : |f s| ≤ Real.exp (-k*s^2) := by
    by_cases hs : s ∈ {s : ℝ | |h*s| ≤ Real.pi}
    · change |({s : ℝ | |h*s| ≤ Real.pi}.indicator _ s)| ≤ _
      rw [indicator_of_mem hs, ← hc]
      refine (Complex.abs_re_le_norm _).trans ?_
      refine (hermiteCirclePhase_gaussian_bound n x r (h*s) hr.le hx hs).trans ?_
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg s)
      nlinarith only [this]
    · change |({s : ℝ | |h*s| ≤ Real.pi}.indicator _ s)| ≤ _
      rw [indicator_of_notMem hs, abs_zero]
      positivity
  -- Integrate the pointwise norm estimate over the entire real line.
  refine ⟨hf, hg, abs_integral_le_integral_abs.trans ?_⟩
  exact integral_mono hf.abs hg hb

open Set MeasureTheory in
/-- The actual circle integral has a uniform Gaussian angular bound, using
`hermiteCircle_outward_stirling` and `hermiteCircle_outward_integral_bound`. -/
theorem hermiteMode_outward_scaled_bound (n : ℕ) (b h α M u : ℝ)
    (hn : 0 < n) (hα : 0 < α) (hh : 0 < h) (hr : α * h ≤ 1 / 2)
    (hM : h * M ≤ α) (hu : -M ≤ u)
    (hlog : Real.log h = -(1 / 3) * Real.log (n : ℝ))
    (hscale : (n : ℝ) * h ^ 3 = 1) (hab : Real.sqrt (n : ℝ) * b * h = 1)
    (hb : b ^ 2 = h) :
    Integrable (fun s : ℝ => Real.exp (-(α/Real.pi^2)*s^2)) ∧
    (n : ℝ)^((1 : ℝ)/12) *
        |hermiteMode n (2*Real.sqrt (n : ℝ)+b*u)| ≤
      (Real.sqrt (Stirling.stirlingSeq n / Real.sqrt Real.pi) / (2*Real.pi)) *
        Real.exp (α^3/3 + α^4*h/2 - α*u - h*u^2/4) *
          ∫ s : ℝ, Real.exp (-(α/Real.pi^2)*s^2) := by
  let a := Real.sqrt (n : ℝ)
  let x := 2*a+b*u
  let r := a*(1-α*h)
  let c := x*r-r^2/2
  let k := α/Real.pi^2
  -- The radius is positive and the turning-point relations determine its phase.
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < a := Real.sqrt_pos.mpr hnR
  have ha₂ : a^2 = (n : ℝ) := Real.sq_sqrt hnR.le
  have hrpos : 0 < r := mul_pos ha (by linarith)
  have hgap : 0 ≤ 2*α+h*u := by
    have := mul_le_mul_of_nonneg_left hu hh.le
    linarith
  have hcoeffeq : r*(x-2*r)*h^2 = (1-α*h)*(2*α+h*u) := by
    have hs : a^2*h^3=1 := by rw [ha₂]; exact hscale
    calc
      _ = (1-α*h)*(2*α*(a^2*h^3)+h*u*(a*b*h)) := by dsimp [r, x]; ring
      _ = _ := by rw [hs, hab]; ring
  have hx : 2*r ≤ x := by
    have ht : 0 ≤ (x-2*r)*(r*h^2) := by
      have hp := mul_nonneg (show 0 ≤ 1-α*h by linarith) hgap
      nlinarith [hcoeffeq]
    have hp := nonneg_of_mul_nonneg_left ht (mul_pos hrpos (sq_pos_of_pos hh))
    linarith
  -- Compare the exact angular coefficient with the fixed Gaussian coefficient.
  have hcoef : k ≤ (2 / Real.pi^2 * r * (x - 2*r))*h^2 := by
    have hp := inwardRadius_angular_product_le α h M u hα hh hr hM hu
    dsimp [k]
    have hπ : 0 < Real.pi^2 := by positivity
    rw [show (2 / Real.pi^2 * r * (x - 2*r))*h^2 =
      (2 / Real.pi^2) * (r*(x-2*r)*h^2) by ring, hcoeffeq]
    rw [show (2 / Real.pi^2) * ((1-α*h)*(2*α+h*u)) =
      (2*((1-α*h)*(2*α+h*u))) / Real.pi^2 by ring]
    apply (div_le_div_iff_of_pos_right hπ).2
    nlinarith
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨integrable_exp_neg_mul_sq hk, ?_⟩
  -- Bound the scaled integral by the common Gaussian and insert the normalization.
  have hint := hermiteCircle_outward_integral_bound n x r h k hrpos hh hx hk hcoef
  have hm := (hermiteMode_scaled_circle n x r h c hrpos hh).2
  have hnorm := hermiteCircle_outward_stirling n b h α u hn hh (by linarith) hlog hab
  have hexp := inwardRadius_scaled_gaussian_exponent_le α h M u 0 hα hh hr hM hu
  have hsp : (b*u)^2 = h*u^2 := by rw [mul_pow, hb]
  have hrem : (n : ℝ) = 1/h^3 := (eq_div_iff (pow_ne_zero _ hh.ne')).2 hscale
  have he : Real.exp ((n : ℝ)*(-Real.log (1-α*h)-α*h-(α*h)^2/2) - α*u - (b*u)^2/4) ≤
      Real.exp (α^3/3+α^4*h/2-α*u-h*u^2/4) := by
    apply Real.exp_le_exp.mpr
    rw [hrem, hsp]
    simpa [one_div, inv_mul_eq_div] using hexp
  have hfac : 0 ≤ Real.sqrt (n.factorial : ℝ) * Real.sqrt (ProbabilityTheory.gaussianPDFReal 0 1 x)
    *
      (r^n)⁻¹ * Real.exp c * h / (2*Real.pi) := by positivity
  have hpref : 0 ≤ (n : ℝ)^((1 : ℝ)/12) := Real.rpow_nonneg hnR.le _
  have hspos : 0 ≤ Real.sqrt (Stirling.stirlingSeq n / Real.sqrt Real.pi) / (2*Real.pi) := by
    positivity
  have hgpos : 0 ≤ ∫ s : ℝ, Real.exp (-k*s^2) := integral_nonneg fun _ => (Real.exp_pos _).le
  change (n : ℝ)^((1 : ℝ)/12) * |hermiteMode n x| ≤ _
  rw [hm, abs_mul, abs_of_nonneg hfac]
  calc
    _ ≤ ((n : ℝ)^((1 : ℝ)/12) * (Real.sqrt (n.factorial : ℝ) *
      Real.sqrt (ProbabilityTheory.gaussianPDFReal 0 1 x) * (r^n)⁻¹ * Real.exp c * h / (2*Real.pi)))
        *
        (∫ s : ℝ, Real.exp (-k*s^2)) := by
          have ht := mul_le_mul_of_nonneg_left hint.2.2 (mul_nonneg hpref hfac)
          dsimp only [c] at *
          convert ht using 1; ring
    _ ≤ _ := by
      rw [hnorm]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hspos) hgpos
      dsimp [k] at *
      convert this using 1; ring

open Set Filter MeasureTheory in
/-- An auxiliary bound on the outward half-line in the Hermite edge scaling
of Adler–van Moerbeke, Lemma 7.2. The estimate retains the spatial quadratic. -/
theorem hermiteMode_outward_bound (α M : ℝ) (hα : 0 < α) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ u : ℝ, -M ≤ u →
      (n : ℝ)^((1 : ℝ)/12) *
        |hermiteMode n (2*Real.sqrt (n : ℝ)+(n : ℝ)^(-(1 : ℝ)/6)*u)| ≤
      C * Real.exp (-α*u-(n : ℝ)^(-(1 : ℝ)/3)*u^2/4) := by
  let h (n : ℕ) := (n : ℝ)^(-(1 : ℝ)/3)
  let b (n : ℕ) := (n : ℝ)^(-(1 : ℝ)/6)
  let G := ∫ s : ℝ, Real.exp (-(α/Real.pi^2)*s^2)
  let C := (2/(2*Real.pi))*Real.exp (α^3/3+α^4/2)*(G+1)
  have hG : 0 ≤ G := integral_nonneg fun _ => (Real.exp_pos _).le
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  -- The turning-point scale tends to zero and the Stirling factor tends to one.
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0
  have hh₀ : Tendsto h atTop (𝓝 0) := by
    simpa only [Function.comp_def, h, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 : ℝ)/3)).comp tendsto_natCast_atTop_atTop
  have hst : Tendsto (fun n : ℕ => Real.sqrt (Stirling.stirlingSeq n / Real.sqrt Real.pi))
      atTop (𝓝 1) := by
    have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
    simpa [hπ] using (Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi)).sqrt
  have ha_small : ∀ᶠ n in atTop, α*h n ≤ 1/2 := by
    have ht : Tendsto (fun n => α*h n) atTop (𝓝 0) := by simpa using hh₀.const_mul α
    exact (ht.eventually_lt_const (by norm_num)).mono fun _ hx => hx.le
  have hm_small : ∀ᶠ n in atTop, h n*M ≤ α := by
    have ht : Tendsto (fun n => h n*M) atTop (𝓝 0) := by simpa using hh₀.mul_const M
    exact (ht.eventually_lt_const hα).mono fun _ hx => hx.le
  have hh_small : ∀ᶠ n in atTop, h n ≤ 1 :=
    (hh₀.eventually_lt_const zero_lt_one).mono fun _ hx => hx.le
  have hs_small : ∀ᶠ n in atTop, Real.sqrt (Stirling.stirlingSeq n / Real.sqrt Real.pi) ≤ 2 :=
    (hst.eventually_lt_const (by norm_num)).mono fun _ hx => hx.le
  have hall : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < (n : ℝ) ∧ α*h n ≤ 1/2 ∧
      h n*M ≤ α ∧ h n ≤ 1 ∧ Real.sqrt (Stirling.stirlingSeq n / Real.sqrt Real.pi) ≤ 2 := by
    filter_upwards [hn, ha_small, hm_small, hh_small, hs_small] with n hn' ha' hm' hh' hs'
    exact ⟨by exact_mod_cast hn', hn', ha', hm', hh', hs'⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max N 1, by omega, ?_⟩
  intro n hn' u hu
  obtain ⟨hnpos, hnR, ha', hm', hh', hs'⟩ := hN n (le_trans (le_max_left _ _) hn')
  have hhpos : 0 < h n := Real.rpow_pos_of_pos hnR _
  have hscale : (n : ℝ)*(h n)^3 = 1 := by
    dsimp [h]
    calc
      _ = (n : ℝ)*(n : ℝ)^(-1 : ℝ) := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
        norm_num
      _ = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hnR.ne']
  have hab : Real.sqrt (n : ℝ)*b n*h n = 1 := by
    dsimp [b, h]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnR, ← Real.rpow_add hnR]
    norm_num
  have hb : (b n)^2 = h n := by
    dsimp [b, h]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
    norm_num
  have hlog : Real.log (h n) = -(1/3)*Real.log (n : ℝ) := by
    dsimp [h]
    rw [Real.log_rpow hnR]
    ring
  -- Apply the circle bound, then absorb its bounded factors into one constant.
  have ha_bound : α*h n ≤ 1/2 := by
    have := mul_nonneg hhpos.le hM
    linarith
  have hbound := hermiteMode_outward_scaled_bound n (b n) (h n) α M u hnpos hα hhpos
    ha_bound hm' hu hlog hscale hab hb
  have hfac : 0 ≤ Real.sqrt (Stirling.stirlingSeq n / Real.sqrt Real.pi) / (2*Real.pi) := by
    positivity
  have hfac' : Real.sqrt (Stirling.stirlingSeq n / Real.sqrt Real.pi) / (2*Real.pi) ≤
      2/(2*Real.pi) := div_le_div_of_nonneg_right hs' (by positivity)
  have he : Real.exp (α^3/3+α^4*h n/2-α*u-h n*u^2/4) ≤
      Real.exp (α^3/3+α^4/2)*Real.exp (-α*u-h n*u^2/4) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (pow_nonneg hα.le 4) (sub_nonneg.mpr hh')]
  have hepos := (Real.exp_pos (α^3/3+α^4/2)).le
  have hexppos := (Real.exp_pos (-α*u-h n*u^2/4)).le
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hfac' he (Real.exp_pos _).le (by positivity)) hG
  have h2 : G ≤ G+1 := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity : 0 ≤ 2/(2*Real.pi))
    (mul_nonneg hepos hexppos))
  change _ ≤ C * Real.exp (-α*u-h n*u^2/4)
  apply hbound.2.trans
  dsimp [C] at *
  nlinarith [h1, h3]

end PathLaws
