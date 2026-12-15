/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw

/-! C182, Appendix B, weighted oscillatory Laguerre kernel.
See DRE16 COMMON_CHANNELS.md, section 2. The generating function is evaluated as
an actual half-line Lebesgue integral; its two radii are quantitative. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Complex
namespace U22V.Laguerre

/-- Ordinary Laguerre generating function. -/
def gen (t : ℝ) (z : ℂ) : ℂ :=
  (1-z)⁻¹ * Complex.exp (-(t : ℂ) * (z/(1-z)))

/-- Denominator of the weighted oscillatory generating function. -/
def den (σ : ℝ) (z v : ℂ) : ℂ :=
  1 - z*v + Complex.I * σ * (1-z) * (1-v)

theorem frac_small {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    ‖z / (1-z)‖ ≤ 1/4 := by
  have h := norm_sub_norm_le (1 : ℂ) z
  rw [norm_one] at h
  rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖(1:ℂ)-z‖)]
  linarith

/-- Laplace transform of the product of the two ordinary Laguerre generating
functions with the physical modulation and exponential weight. -/
theorem integral_gen_mul_gen {z v : ℂ} (σ : ℝ) (hz : ‖z‖ ≤ 1 / 8) (hv : ‖v‖ ≤ 1 / 8) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-((1 : ℂ) + I*σ)*t) * gen t z * gen t v) =
      (den σ z v)⁻¹ := by
  let a : ℂ := -((1 : ℂ) + I*σ) - z/(1-z) - v/(1-v)
  have fac (y : ℂ) (hy : ‖y‖ ≤ 1/8) : -(1/4 : ℝ) ≤ (y/(1-y)).re := by
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans (frac_small hy))).1
    exact h
  have ha : a.re < 0 := by
    dsimp [a]
    simp only [mul_re, I_re, I_im, ofReal_im,
      ofReal_re, zero_mul, mul_zero, sub_zero, add_zero]
    linarith [fac z hz, fac v hv]
  have hzne : 1-z ≠ 0 := by
    intro h
    have := sub_eq_zero.mp h
    subst z
    norm_num at hz
  have hvne : 1-v ≠ 0 := by
    intro h
    have := sub_eq_zero.mp h
    subst v
    norm_num at hv
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hden : den σ z v = -(1-z)*(1-v)*a := by
    dsimp [a, den]
    field_simp
    ring
  have ident (t : ℝ) : Complex.exp (-((1 : ℂ) + I*σ)*t) * gen t z * gen t v =
      ((1-z)⁻¹*(1-v)⁻¹)*Complex.exp (a*t) := by
    simp only [gen]
    rw [show a*(t:ℂ) = -((1:ℂ)+I*σ)*t + (-(t:ℂ)*(z/(1-z))) +
        (-(t:ℂ)*(v/(1-v))) by dsimp [a]; ring, exp_add, exp_add]
    ring
  simp_rw [ident]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi ha]
  simp only [ofReal_zero, mul_zero, exp_zero, hden]
  field_simp

/-- Uniform control parameter. In the physical scaling it can be taken to be
`(1+P)/b` whenever `|p| ≤ P`, `0<b≤1` and `σ=p/(2b)`. -/
def radiusStep (K : ℝ) : ℝ := 1/(32*K^2)

/-- Constant and (negated) linear coefficients of the denominator in its
second variable, so that `den σ z v = base σ z - slope σ z * v`. -/
def base (σ : ℝ) (z : ℂ) : ℂ := 1 + I*σ - (I*σ)*z

/-- The coefficient of `v` subtracted from the base in the oscillatory denominator. -/
def slope (σ : ℝ) (z : ℂ) : ℂ := z + I*σ*(1-z)

theorem den_eq (σ : ℝ) (z v : ℂ) :
    den σ z v = base σ z - slope σ z*v := by
  dsimp [den, base, slope]
  ring

private theorem norm_phase (σ : ℝ) : ‖I*(σ : ℂ)‖ = |σ| := by simp

private theorem base_gap {σ K : ℝ} (hK : 1 + |σ| ≤ K) :
    1/(2*K) ≤ ‖(1:ℂ) + I*σ‖ - |σ| := by
  have hp : 0 < K := by linarith [abs_nonneg σ]
  have hsq : ‖(1:ℂ)+I*σ‖^2 = 1+σ^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im, sq]
  have hupper : ‖(1:ℂ)+I*σ‖ + |σ| ≤ 2*K := by
    have h := norm_add_le (1:ℂ) (I*σ)
    rw [norm_one,norm_phase] at h
    linarith
  have prod : (‖(1:ℂ)+I*σ‖-|σ|)*(‖(1:ℂ)+I*σ‖+|σ|) = 1 := by
    nlinarith [sq_abs σ]
  have hlt : 0 < ‖(1:ℂ)+I*σ‖-|σ| := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (add_nonneg (norm_nonneg ((1:ℂ)+I*σ)) (abs_nonneg σ))
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hupper hlt.le]

private theorem steps {K : ℝ} (hK : 1 ≤ K) :
    0 < radiusStep K ∧ radiusStep K ≤ 1 ∧ K * radiusStep K = 1/(32*K) := by
  have hp : 0 < K := by linarith
  unfold radiusStep
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (K-1)]
  · field_simp

private theorem coefficient_geometry {σ K : ℝ} (hK : 1 + |σ| ≤ K) {z : ℂ}
    (hz : ‖z‖ ≤ 1 + radiusStep K) :
    1/(2*K) - 1/(32*K) ≤ ‖base σ z‖ ∧ ‖slope σ z‖ ≤ 3*K := by
  have hK1 : 1 ≤ K := by linarith [abs_nonneg σ]
  obtain ⟨hd,hd1,hprod⟩ := steps hK1
  have hσ : |σ| ≤ K := by linarith
  have hmul : |σ| * radiusStep K ≤ 1/(32*K) := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_right hσ hd.le
  constructor
  · have h := norm_sub_norm_le ((1:ℂ)+I*σ) ((I*σ)*z)
    rw [norm_mul, norm_phase] at h
    have h2 := mul_le_mul_of_nonneg_left hz (abs_nonneg σ)
    dsimp [base]
    nlinarith [base_gap hK]
  · have h := norm_add_le z (I*(σ:ℂ)*(1-z))
    rw [norm_mul, norm_phase] at h
    have hs := norm_sub_le (1:ℂ) z
    rw [norm_one] at hs
    have h3 : ‖(1:ℂ)-z‖ ≤ 3 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h3 (abs_nonneg σ)
    dsimp [slope]
    linarith

/-- The explicit closed bidisk is pole-free and the reciprocal is uniformly
bounded. The first radius exceeds one by a quantity of order b². -/
theorem bidisk_estimate {σ K : ℝ} (hK : 1 + |σ| ≤ K) {z v : ℂ}
    (hz : ‖z‖ ≤ 1 + radiusStep K) (hv : ‖v‖ ≤ radiusStep K) :
    1/(4*K) ≤ ‖den σ z v‖ ∧ ‖(den σ z v)⁻¹‖ ≤ 4*K := by
  have hK1 : 1 ≤ K := by linarith [abs_nonneg σ]
  have hp : 0 < K := by linarith
  obtain ⟨hd,_,hprod⟩ := steps hK1
  obtain ⟨ha,hb⟩ := coefficient_geometry hK hz
  have h := norm_sub_norm_le (base σ z) (slope σ z * v)
  rw [norm_mul] at h
  have hmul := mul_le_mul hb hv (norm_nonneg _) (by positivity : 0 ≤ 3*K)
  have he : 3*K*radiusStep K = 3/(32*K) := by
    rw [mul_assoc, hprod]; ring
  rw [he] at hmul
  have hlow : 1/(4*K) ≤ ‖den σ z v‖ := by
    rw [den_eq]
    have hid : 1/(2*K) - 1/(32*K) - 3/(32*K) = 3/(8*K) := by field_simp; ring
    have hle : 1/(4*K) ≤ 3/(8*K) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  refine ⟨hlow, ?_⟩
  rw [norm_inv, inv_le_comm₀ (by exact lt_of_lt_of_le (by positivity) hlow) (by positivity)]
  simpa [one_div] using hlow

/-- Generating function in z for the j-th v coefficient, obtained by the
geometric expansion of the affine denominator. -/
def column (σ : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  (base σ z)⁻¹ * (slope σ z / base σ z)^j

/-- The Taylor coefficients of the explicitly integrated rational kernel. -/
def coeff (σ : ℝ) (l j : ℕ) : ℂ :=
  iteratedDeriv l (column σ j) 0 / (l.factorial : ℂ)

private theorem base_control {σ K : ℝ} (hK : 1 + |σ| ≤ K) {z : ℂ}
    (hz : ‖z‖ ≤ 1 + radiusStep K) :
    base σ z ≠ 0 ∧ ‖(base σ z)⁻¹‖ ≤ 4*K ∧ ‖slope σ z / base σ z‖ ≤ (radiusStep K)⁻¹ := by
  have hK1 : 1 ≤ K := by linarith [abs_nonneg σ]
  have hp : 0 < K := by linarith
  have h0 := bidisk_estimate hK hz (v := 0) (by simp [le_of_lt (steps hK1).1])
  simp only [den_eq, mul_zero, sub_zero] at h0
  refine ⟨norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h0.1),h0.2,?_⟩
  have h := mul_le_mul (coefficient_geometry hK hz).2 h0.2 (norm_nonneg _) (by positivity)
  rw [div_eq_mul_inv, norm_mul]
  exact h.trans (by unfold radiusStep; simp [sq]; nlinarith [sq_nonneg K])

/-- Convergent expansion in the second parameter. -/
theorem hasSum_column {σ K : ℝ} (hK : 1 + |σ| ≤ K) {z v : ℂ}
    (hz : ‖z‖ ≤ 1 + radiusStep K) (hv : ‖v‖ < radiusStep K) :
    HasSum (fun j : ℕ => column σ j z * v^j) (den σ z v)⁻¹ := by
  obtain ⟨ha,_,hquot⟩ := base_control hK hz
  have hK1 : 1 ≤ K := by linarith [abs_nonneg σ]
  have hd := (steps hK1).1
  have hratio : ‖(slope σ z/base σ z)*v‖ < 1 := by
    rw [norm_mul]
    calc
      _ ≤ (radiusStep K)⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_right hquot (norm_nonneg _)
      _ < (radiusStep K)⁻¹ * radiusStep K := mul_lt_mul_of_pos_left hv (by positivity)
      _ = 1 := inv_mul_cancel₀ hd.ne'
  have hs := (hasSum_geometric_of_norm_lt_one hratio).mul_left (base σ z)⁻¹
  convert hs using 1
  · ext j
    simp [column, mul_pow, mul_assoc]
  · rw [den_eq]
    have hne : (1:ℂ) - slope σ z / base σ z * v ≠ 0 := by
      intro hh
      rw [← sub_eq_zero.mp hh, norm_one] at hratio
      linarith
    have hid : base σ z - slope σ z*v = base σ z * (1-slope σ z/base σ z*v) := by
      field_simp
    rw [hid, mul_inv_rev, mul_comm]

theorem column_diff {σ K : ℝ} (j : ℕ) (hK : 1 + |σ| ≤ K) :
    DifferentiableOn ℂ (column σ j) (Metric.closedBall 0 (1+radiusStep K)) := by
  intro z hz
  have hzn : ‖z‖ ≤ 1+radiusStep K := by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  have h := (base_control hK hzn).1
  unfold column base slope at *
  fun_prop

/-- Cauchy's estimate for both coefficient indices, with uniform radii. -/
theorem coeff_bound {σ K : ℝ} (hK : 1 + |σ| ≤ K) (l j : ℕ) :
    ‖coeff σ l j‖ ≤ (4*K * (radiusStep K)⁻¹^j) / (1+radiusStep K)^l := by
  have hK1 : 1 ≤ K := by linarith [abs_nonneg σ]
  have hp : 0 < K := by linarith
  have hd := (steps hK1).1
  have hR : 0 < 1+radiusStep K := by linarith
  have hc := (column_diff j hK).mono Metric.closure_ball_subset_closedBall |>.diffContOnCl
  have hbound (z : ℂ) (hz : z ∈ Metric.sphere 0 (1+radiusStep K)) :
      ‖column σ j z‖ ≤ 4*K*(radiusStep K)⁻¹^j := by
    have hzn : ‖z‖ = 1+radiusStep K := by simpa [Metric.mem_sphere] using hz
    obtain ⟨_,h1,h2⟩ := base_control hK hzn.le
    simpa only [column, norm_mul, norm_pow] using
      (mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2 j) (pow_nonneg (norm_nonneg _) j)
        (by positivity))
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hR hc hbound
  rw [coeff, norm_div, show ‖(l.factorial:ℂ)‖ = (l.factorial:ℝ) by simp]
  rw [div_le_iff₀ (by exact_mod_cast l.factorial_pos)]
  convert h using 1
  ring

/-- The coefficients in the estimate are the Taylor series of each actual column. -/
theorem hasSum_coeff {σ K : ℝ} (hK : 1 + |σ| ≤ K) (j : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1 + radiusStep K) :
    HasSum (fun l : ℕ => coeff σ l j * z^l) (column σ j z) := by
  have h := Complex.hasSum_taylorSeries_on_ball
    ((column_diff j hK).mono Metric.ball_subset_closedBall)
    (show z ∈ Metric.ball (0:ℂ) (1+radiusStep K) by simpa [Metric.mem_ball] using hz)
  convert h using 1
  ext l
  simp [coeff, div_eq_mul_inv]
  ring

/-- Instantiation with the manuscript's physical scale for all pocket
centers in the fixed momentum range. -/
theorem momentum_budget {p P b : ℝ} (hp : |p| ≤ P) (hb : 0 < b) (hb1 : b ≤ 1) :
    1 + |p/(2*b)| ≤ (1+P)/b := by
  rw [abs_div, abs_of_pos (mul_pos (by norm_num) hb)]
  rw [le_div_iff₀ hb]
  have hid : (1 + |p| / (2*b))*b = b+|p|/2 := by field_simp
  rw [hid]
  linarith [abs_nonneg p]

end U22V.Laguerre
