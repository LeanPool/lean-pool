/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# The Gaussian Stein equation for Lipschitz test functions

For a `K`-Lipschitz test function `h : ℝ → ℝ`, the Stein equation of the standard Gaussian law is
`f' w - w f w = h w - E[h(Z)]`, `Z ∼ N(0, 1)`. The solution considered here is
`f_h w = φ(w)⁻¹ ∫_{-∞}^w (h z - E[h(Z)]) φ(z) dz`, where `φ` is the standard Gaussian density.
The function `f_h` is differentiable, and its derivative is bounded by `√(2/π) K` and is
`2K`-Lipschitz. These are the two bounds on the Stein solution needed
to bound the `1`-Wasserstein distance to the Gaussian law by Stein's method.

## Main results

* `ProbabilityTheory.hasDerivAt_steinSolution`: `f_h` solves the Stein equation
  `f_h' w = w f_h w + h w - E[h(Z)]`.
* `ProbabilityTheory.abs_deriv_steinSolution_le_sqrt_two_div_pi`: the sharp bound
  `|f_h'| ≤ √(2/π) K`.
* `ProbabilityTheory.abs_deriv_steinSolution_le`: the weaker bound `|f_h'| ≤ (1 + √(2/π)) K`.
* `ProbabilityTheory.lipschitzWith_deriv_steinSolution`: `f_h'` is `2K`-Lipschitz.
* `ProbabilityTheory.mul_integral_Ioi_gaussianPDFReal_le` and
  `ProbabilityTheory.mul_gaussianPDFReal_le_integral_Ioi`: the Mills ratio bound
  `w P(Z > w) ≤ φ(w)` and Gordon's bound `w φ(w) ≤ (1 + w²) P(Z > w)`.

## Implementation notes

No derivative of `h` is used. Writing `Φ(w) = ∫_{-∞}^w φ` and `T(w) = 1 - Φ(w)`, set
`P = ∫_{z ≤ w} (h w - h z) φ z dz` and `Q = ∫_{z > w} (h w - h z) φ z dz`. Then
`h w - E[h(Z)] = P + Q` and `φ(w) f_h(w) = -T P + Φ Q`, so `f_h'` and `(w f_h)'` are
combinations of `P` and `Q` whose coefficients are nonnegative by the Mills ratio bound
`w T(w) ≤ φ(w)` and Gordon's bound `w φ(w) ≤ (1 + w²) T(w)`. The Lipschitz bounds
`|P| ≤ K (w Φ + φ)` and `|Q| ≤ K (φ - w T)` then give `|(w f_h)'| ≤ K` exactly, hence the
Lipschitz bound `2K` on `f_h' = w f_h + h - E[h(Z)]`; this is the argument of Chen, Goldstein
and Shao (2011, Lemma 2.4) with the derivative of `h` integrated by parts away. The same
coefficients give `|f_h'(w)| ≤ 2 K a(w) b(w) / φ(w)` with `a = w Φ + φ` and `b = φ - w T`, and
the sharp constant `√(2/π) = 2 φ(0)` follows from `a b ≤ φ(0) φ`, proved by three monotonicity
arguments resting on Gordon's bound.

## References

* L. H. Y. Chen, L. Goldstein and Q.-M. Shao, *Normal Approximation by Stein's Method*,
  Springer (2011), Lemma 2.4, doi:10.1007/978-3-642-15007-4.
* N. Ross, *Fundamentals of Stein's method*, Probab. Surv. 8 (2011) 210–293, Lemma 2.5,
  doi:10.1214/11-PS182.
-/

@[expose] public section

open MeasureTheory Set Real Filter TauCeti.Probability
open scoped NNReal Topology

noncomputable section

namespace ProbabilityTheory

/-- The solution of the Stein equation `f' w - w f w = h w - E[h(Z)]` of the standard Gaussian
law: `f_h w = φ(w)⁻¹ ∫_{-∞}^w (h z - E[h(Z)]) φ(z) dz`. -/
def steinSolution (h : ℝ → ℝ) (w : ℝ) : ℝ :=
  (gaussianPDFReal 0 1 w)⁻¹ *
    ∫ z in Iic w, (h z - ∫ y, h y ∂gaussianReal 0 1) * gaussianPDFReal 0 1 z

section Gaussian

/-- A Lipschitz function times the standard Gaussian density is Lebesgue integrable. -/
theorem integrable_mul_gaussianPDFReal_of_lipschitzWith {K : ℝ≥0} {h : ℝ → ℝ}
    (hh : LipschitzWith K h) : Integrable fun z => h z * gaussianPDFReal 0 1 z := by
  have hid : Integrable id (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hi : Integrable h (gaussianReal 0 1) := by
    refine ((hid.norm.const_mul K).add (integrable_const |h 0|)).mono'
      hh.continuous.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h1 := hh.dist_le_mul z 0
    simp only [Real.dist_eq, sub_zero] at h1
    simp only [norm_eq_abs, Pi.add_apply, id_eq]
    linarith [abs_sub_abs_le_abs_sub (h z) (h 0)]
  have := (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).1 hi
  simpa only [smul_eq_mul, mul_comm] using this

theorem integrable_mul_gaussianPDFReal_zero_one :
    Integrable fun z => z * gaussianPDFReal 0 1 z :=
  integrable_mul_gaussianPDFReal_of_lipschitzWith LipschitzWith.id

theorem integral_gaussianReal_eq_integral_mul_gaussianPDFReal (h : ℝ → ℝ) :
    ∫ y, h y ∂gaussianReal 0 1 = ∫ y, h y * gaussianPDFReal 0 1 y := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, mul_comm]

theorem tendsto_gaussianPDFReal_zero_one_cocompact :
    Tendsto (gaussianPDFReal 0 1) (cocompact ℝ) (𝓝 0) := by
  have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1 / 2) one_half_pos 0).const_mul
    (√(2 * π))⁻¹
  rw [mul_zero] at h
  refine h.congr fun x => ?_
  simp only [gaussianPDFReal_zero_one, rpow_zero, one_mul]
  ring_nf

/-- The derivative of `-φ` is `z φ z`. -/
theorem hasDerivAt_neg_gaussianPDFReal_zero_one (z : ℝ) :
    HasDerivAt (fun z => -gaussianPDFReal 0 1 z) (z * gaussianPDFReal 0 1 z) z := by
  convert (hasDerivAt_gaussianPDFReal 0 1 z).neg using 1
  simp

theorem integral_Iic_mul_gaussianPDFReal (w : ℝ) :
    ∫ z in Iic w, z * gaussianPDFReal 0 1 z = -gaussianPDFReal 0 1 w := by
  have := integral_Iic_of_hasDerivAt_of_tendsto
    (hasDerivAt_neg_gaussianPDFReal_zero_one w).continuousAt.continuousWithinAt
    (fun z _ => hasDerivAt_neg_gaussianPDFReal_zero_one z)
    integrable_mul_gaussianPDFReal_zero_one.integrableOn
    (tendsto_gaussianPDFReal_zero_one_cocompact.mono_left atBot_le_cocompact).neg
  simpa using this

theorem integral_Ioi_mul_gaussianPDFReal (w : ℝ) :
    ∫ z in Ioi w, z * gaussianPDFReal 0 1 z = gaussianPDFReal 0 1 w := by
  have := integral_Ioi_of_hasDerivAt_of_tendsto
    (hasDerivAt_neg_gaussianPDFReal_zero_one w).continuousAt.continuousWithinAt
    (fun z _ => hasDerivAt_neg_gaussianPDFReal_zero_one z)
    integrable_mul_gaussianPDFReal_zero_one.integrableOn
    (tendsto_gaussianPDFReal_zero_one_cocompact.mono_left atTop_le_cocompact).neg
  simpa using this

/-- The **Mills ratio** bound `w P(Z > w) ≤ φ(w)`. -/
theorem mul_integral_Ioi_gaussianPDFReal_le (w : ℝ) :
    w * ∫ z in Ioi w, gaussianPDFReal 0 1 z ≤ gaussianPDFReal 0 1 w := by
  rw [← integral_Ioi_mul_gaussianPDFReal w, ← integral_const_mul]
  refine setIntegral_mono_on ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul w)
    integrable_mul_gaussianPDFReal_zero_one.integrableOn measurableSet_Ioi fun z hz => ?_
  exact mul_le_mul_of_nonneg_right (le_of_lt hz) (gaussianPDFReal_nonneg 0 1 z)

/-- **Gordon's bound** `w φ(w) ≤ (1 + w²) P(Z > w)`. -/
theorem mul_gaussianPDFReal_le_integral_Ioi (w : ℝ) :
    w * gaussianPDFReal 0 1 w ≤ (1 + w ^ 2) * ∫ z in Ioi w, gaussianPDFReal 0 1 z := by
  have hT : 0 ≤ ∫ z in Ioi w, gaussianPDFReal 0 1 z :=
    setIntegral_nonneg measurableSet_Ioi fun z _ => gaussianPDFReal_nonneg 0 1 z
  rcases le_or_gt w 0 with hw | hw
  · nlinarith [gaussianPDFReal_nonneg 0 1 w]
  -- `g z = -φ z / z` has derivative `(1 + z⁻²) φ z` on `(0, ∞)`
  have hg : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt (fun z => -gaussianPDFReal 0 1 z / z)
      ((1 + (z ^ 2)⁻¹) * gaussianPDFReal 0 1 z) z := by
    intro z hz
    have hz : z ≠ 0 := ne_of_gt hz
    convert (hasDerivAt_neg_gaussianPDFReal_zero_one z).div (hasDerivAt_id' z) hz using 1
    field_simp
    ring
  have hlim : Tendsto (fun z => -gaussianPDFReal 0 1 z / z) atTop (𝓝 0) := by
    have h1 := (tendsto_gaussianPDFReal_zero_one_cocompact.mono_left atTop_le_cocompact).neg.mul
      tendsto_inv_atTop_zero
    simpa [div_eq_mul_inv] using h1
  have hcont : ContinuousWithinAt (fun z => -gaussianPDFReal 0 1 z / z) (Ici w) w :=
    (hg w hw).continuousAt.continuousWithinAt
  have hnn : ∀ z ∈ Ioi w, 0 ≤ (1 + (z ^ 2)⁻¹) * gaussianPDFReal 0 1 z := fun z _ =>
    mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 z)
  have hderiv : ∀ z ∈ Ioi w, HasDerivAt (fun z => -gaussianPDFReal 0 1 z / z)
      ((1 + (z ^ 2)⁻¹) * gaussianPDFReal 0 1 z) z := fun z hz =>
    hg z (lt_trans hw hz)
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn hlim
  have hint' := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn hlim
  have hle : ∫ z in Ioi w, (1 + (z ^ 2)⁻¹) * gaussianPDFReal 0 1 z ≤
      ∫ z in Ioi w, (1 + (w ^ 2)⁻¹) * gaussianPDFReal 0 1 z := by
    refine setIntegral_mono_on hint'
      ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul _) measurableSet_Ioi
      fun z hz => mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg 0 1 z)
    have : w ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hw.le (le_of_lt hz) 2
    gcongr
  rw [hint, integral_const_mul] at hle
  have hw2 : 0 < w ^ 2 := by positivity
  have key : gaussianPDFReal 0 1 w / w ≤ (1 + (w ^ 2)⁻¹) * ∫ z in Ioi w, gaussianPDFReal 0 1 z := by
    simpa only [neg_div, neg_neg, sub_zero, zero_sub] using hle
  rw [div_le_iff₀ hw] at key
  have : (1 + (w ^ 2)⁻¹) * w ^ 2 = 1 + w ^ 2 := by field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left key (le_of_lt hw)]

/-- The symmetry `P(Z ≤ w) = P(Z > -w)`. -/
theorem integral_Iic_gaussianPDFReal_eq (w : ℝ) :
    ∫ z in Iic w, gaussianPDFReal 0 1 z = ∫ z in Ioi (-w), gaussianPDFReal 0 1 z := by
  have := integral_comp_neg_Ioi (-w) (gaussianPDFReal 0 1)
  simp only [neg_neg, gaussianPDFReal_zero_neg] at this
  exact this.symm

/-- The derivative of a left-tail integral `w ↦ ∫_{-∞}^w q` of a continuous integrable `q`. -/
theorem hasDerivAt_integral_Iic {q : ℝ → ℝ} (hc : Continuous q) (hi : Integrable q) (x : ℝ) :
    HasDerivAt (fun w => ∫ z in Iic w, q z) (q x) x := by
  have h : (fun w => ∫ z in Iic w, q z) =
      fun w => (∫ z in Iic 0, q z) + ∫ z in (0 : ℝ)..w, q z := by
    funext w
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
    ring
  rw [h]
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _

theorem hasDerivAt_inv_gaussianPDFReal_zero_one (w : ℝ) :
    HasDerivAt (fun w => (gaussianPDFReal 0 1 w)⁻¹) (w * (gaussianPDFReal 0 1 w)⁻¹) w := by
  have hpos := gaussianPDFReal_pos 0 1 w one_ne_zero
  convert (hasDerivAt_gaussianPDFReal 0 1 w).inv hpos.ne' using 1
  field_simp
  simp

end Gaussian

/-! ### The product bound behind the sharp constant

Write `a(w) = E[(w - Z)⁺] = w Φ(w) + φ(w)` and `b(w) = E[(Z - w)⁺] = φ(w) - w T(w)`. The bound
`|f_h'(w)| ≤ 2 K a(w) b(w) / φ(w)` reduces the sharp constant to `a b ≤ φ(0) φ`, that is, to
`a b / φ` being antitone on `[0, ∞)`. Its derivative is `n / φ` with `n = Φ b - T a + w a b`,
and `(n / b²)' = -a V / b³` with `V = 2 T² - 2 w T b - 3 b²`. Finally `V' = -2 w B` with
`B = T² + w φ T - φ²`, and `B' = φ (w φ - (1 + w²) T) ≤ 0` by Gordon's bound. Since `B` and `V`
tend to `0` at `∞` and `n(0) = 0`, this gives `B ≥ 0`, then `V ≥ 0` and `n ≤ 0` on `[0, ∞)`. -/

section ProductBound

/-- The standard Gaussian distribution function `Φ(w) = P(Z ≤ w)`. -/
private def stdCDF (w : ℝ) : ℝ := ∫ z in Iic w, gaussianPDFReal 0 1 z

private theorem hasDerivAt_stdCDF (w : ℝ) : HasDerivAt stdCDF (gaussianPDFReal 0 1 w) w :=
  hasDerivAt_integral_Iic
    (continuous_iff_continuousAt.2 fun z => (hasDerivAt_gaussianPDFReal 0 1 z).continuousAt)
    (integrable_gaussianPDFReal 0 1) w

private theorem hasDerivAt_gaussianPDFReal_zero_one (w : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(w * gaussianPDFReal 0 1 w)) w := by
  have := hasDerivAt_gaussianPDFReal 0 1 w
  simp only [sub_zero, NNReal.coe_one, div_one, neg_mul] at this
  exact this

private theorem integral_Ioi_eq_one_sub_stdCDF (w : ℝ) :
    ∫ z in Ioi w, gaussianPDFReal 0 1 z = 1 - stdCDF w := by
  have hφi := integrable_gaussianPDFReal 0 1
  have := intervalIntegral.integral_Iic_add_Ioi (b := w) hφi.integrableOn hφi.integrableOn
  rw [integral_gaussianPDFReal_eq_one 0 one_ne_zero] at this
  rw [stdCDF]
  linarith

private theorem stdCDF_neg (w : ℝ) : stdCDF (-w) = 1 - stdCDF w := by
  rw [← integral_Ioi_eq_one_sub_stdCDF, stdCDF, integral_Iic_gaussianPDFReal_eq, neg_neg]

private theorem stdCDF_zero : stdCDF 0 = 1 / 2 := by
  have := stdCDF_neg 0
  rw [neg_zero] at this
  linarith

private theorem one_sub_stdCDF_nonneg (w : ℝ) : 0 ≤ 1 - stdCDF w := by
  rw [← integral_Ioi_eq_one_sub_stdCDF]
  exact setIntegral_nonneg measurableSet_Ioi fun z _ => gaussianPDFReal_nonneg 0 1 z

private theorem mul_one_sub_stdCDF_le (w : ℝ) : w * (1 - stdCDF w) ≤ gaussianPDFReal 0 1 w := by
  rw [← integral_Ioi_eq_one_sub_stdCDF]
  exact mul_integral_Ioi_gaussianPDFReal_le w

private theorem mul_gaussianPDFReal_le_one_sub_stdCDF (w : ℝ) :
    w * gaussianPDFReal 0 1 w ≤ (1 + w ^ 2) * (1 - stdCDF w) := by
  rw [← integral_Ioi_eq_one_sub_stdCDF]
  exact mul_gaussianPDFReal_le_integral_Ioi w

private theorem tendsto_gaussianPDFReal_atTop : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) :=
  tendsto_gaussianPDFReal_zero_one_cocompact.mono_left atTop_le_cocompact

private theorem tendsto_mul_one_sub_stdCDF :
    Tendsto (fun w => w * (1 - stdCDF w)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_gaussianPDFReal_atTop
    ((eventually_ge_atTop 0).mono fun w hw => mul_nonneg hw (one_sub_stdCDF_nonneg w))
    (Eventually.of_forall mul_one_sub_stdCDF_le)

private theorem tendsto_one_sub_stdCDF : Tendsto (fun w => 1 - stdCDF w) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_mul_one_sub_stdCDF
    (Eventually.of_forall one_sub_stdCDF_nonneg)
    ((eventually_ge_atTop 1).mono fun w hw => le_mul_of_one_le_left (one_sub_stdCDF_nonneg w) hw)

/-- **Birnbaum's bound** `φ(w)² ≤ T(w)² + w φ(w) T(w)`. -/
private theorem sq_gaussianPDFReal_le (w : ℝ) :
    gaussianPDFReal 0 1 w ^ 2 ≤
      (1 - stdCDF w) ^ 2 + w * (1 - stdCDF w) * gaussianPDFReal 0 1 w := by
  let φ := gaussianPDFReal 0 1
  let B : ℝ → ℝ := fun x => (1 - stdCDF x) ^ 2 + x * (1 - stdCDF x) * φ x - φ x ^ 2
  have hB : ∀ x, HasDerivAt B (φ x * (x * φ x - (1 + x ^ 2) * (1 - stdCDF x))) x := by
    intro x
    have hT : HasDerivAt (fun x => 1 - stdCDF x) (-φ x) x := by
      simpa using (hasDerivAt_stdCDF x).const_sub 1
    have hφ := hasDerivAt_gaussianPDFReal_zero_one x
    convert ((hT.pow 2).add (((hasDerivAt_id' x).mul hT).mul hφ)).sub (hφ.pow 2) using 1
    simp only [Pi.mul_apply, Nat.cast_ofNat, φ]
    ring
  have hanti : Antitone B := antitone_of_hasDerivAt_nonpos hB fun x =>
    mul_nonpos_of_nonneg_of_nonpos (gaussianPDFReal_nonneg 0 1 x)
      (sub_nonpos.2 (mul_gaussianPDFReal_le_one_sub_stdCDF x))
  have hlim : Tendsto B atTop (𝓝 0) := by
    have h := ((tendsto_one_sub_stdCDF.pow 2).add
      (tendsto_mul_one_sub_stdCDF.mul tendsto_gaussianPDFReal_atTop)).sub
      (tendsto_gaussianPDFReal_atTop.pow 2)
    convert h using 2
    norm_num
  have := le_of_tendsto hlim (eventually_atTop.2 ⟨w, fun x hx => hanti hx⟩)
  simp only [B, φ] at this
  linarith

private theorem one_sub_stdCDF_pos (w : ℝ) : 0 < 1 - stdCDF w := by
  refine lt_of_le_of_ne (one_sub_stdCDF_nonneg w) fun h => ?_
  have := sq_gaussianPDFReal_le w
  rw [← h] at this
  have := gaussianPDFReal_pos 0 1 w one_ne_zero
  nlinarith

/-- `E[(Z - w)⁺] = φ(w) - w T(w)` is positive. -/
private theorem sub_mul_one_sub_stdCDF_pos (w : ℝ) :
    0 < gaussianPDFReal 0 1 w - w * (1 - stdCDF w) := by
  have hb : ∀ x, HasDerivAt (fun x => gaussianPDFReal 0 1 x - x * (1 - stdCDF x))
      (-(1 - stdCDF x)) x := by
    intro x
    have hT : HasDerivAt (fun x => 1 - stdCDF x) (-gaussianPDFReal 0 1 x) x := by
      simpa using (hasDerivAt_stdCDF x).const_sub 1
    convert (hasDerivAt_gaussianPDFReal_zero_one x).sub ((hasDerivAt_id' x).mul hT) using 1
    ring
  have hanti := strictAnti_of_hasDerivAt_neg hb fun x => neg_neg_of_pos (one_sub_stdCDF_pos x)
  have h1 := hanti (lt_add_one w)
  have h2 := mul_one_sub_stdCDF_le (w + 1)
  simp only at h1
  linarith

/-- For `w ≥ 0`, with `T = 1 - Φ(w)` and `b = φ(w) - w T`: `3 b² + 2 w T b ≤ 2 T²`. -/
private theorem three_mul_sq_add_le {w : ℝ} (hw : 0 ≤ w) :
    3 * (gaussianPDFReal 0 1 w - w * (1 - stdCDF w)) ^ 2 +
      2 * (w * (1 - stdCDF w)) * (gaussianPDFReal 0 1 w - w * (1 - stdCDF w)) ≤
      2 * (1 - stdCDF w) ^ 2 := by
  let φ := gaussianPDFReal 0 1
  let V : ℝ → ℝ := fun x => 2 * (1 - stdCDF x) ^ 2 -
    2 * (x * (1 - stdCDF x)) * (φ x - x * (1 - stdCDF x)) - 3 * (φ x - x * (1 - stdCDF x)) ^ 2
  have hV : ∀ x, HasDerivAt V
      (-(2 * x) * ((1 - stdCDF x) ^ 2 + x * (1 - stdCDF x) * φ x - φ x ^ 2)) x := by
    intro x
    have hT : HasDerivAt (fun x => 1 - stdCDF x) (-φ x) x := by
      simpa using (hasDerivAt_stdCDF x).const_sub 1
    have hxT := (hasDerivAt_id' x).mul hT
    have hb := (hasDerivAt_gaussianPDFReal_zero_one x).sub hxT
    convert (((hT.pow 2).const_mul 2).sub ((hxT.const_mul 2).mul hb)).sub
      ((hb.pow 2).const_mul 3) using 1
    simp only [Nat.cast_ofNat, Pi.mul_apply, Pi.sub_apply, φ]
    ring
  have hanti : AntitoneOn V (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun x _ => (hV x).continuousAt.continuousWithinAt) (fun x _ => (hV x).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    have := sq_gaussianPDFReal_le x
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [mem_Ioi.1 hx]) (by linarith)
  have hlim : Tendsto V atTop (𝓝 0) := by
    have hb := tendsto_gaussianPDFReal_atTop.sub tendsto_mul_one_sub_stdCDF
    have h := (((tendsto_one_sub_stdCDF.pow 2).const_mul 2).sub
      ((tendsto_mul_one_sub_stdCDF.const_mul 2).mul hb)).sub ((hb.pow 2).const_mul 3)
    convert h using 2
    norm_num
  have := le_of_tendsto hlim (eventually_atTop.2 ⟨w, fun x hx =>
    hanti (mem_Ici.2 hw) (mem_Ici.2 (hw.trans hx)) hx⟩)
  simp only [V, φ] at this
  linarith

/-- For `w ≥ 0`, with `a = w Φ + φ` and `b = φ - w T`: `Φ b - T a + w a b ≤ 0`; this is the
derivative of `a b / φ` times `φ`. -/
private theorem stdCDF_mul_sub_le {w : ℝ} (hw : 0 ≤ w) :
    stdCDF w * (gaussianPDFReal 0 1 w - w * (1 - stdCDF w)) -
      (1 - stdCDF w) * (w * stdCDF w + gaussianPDFReal 0 1 w) +
      w * ((w * stdCDF w + gaussianPDFReal 0 1 w) *
        (gaussianPDFReal 0 1 w - w * (1 - stdCDF w))) ≤ 0 := by
  let φ := gaussianPDFReal 0 1
  let a : ℝ → ℝ := fun x => x * stdCDF x + φ x
  let b : ℝ → ℝ := fun x => φ x - x * (1 - stdCDF x)
  let n : ℝ → ℝ := fun x => stdCDF x * b x - (1 - stdCDF x) * a x + x * (a x * b x)
  have hbpos : ∀ x, 0 < b x := sub_mul_one_sub_stdCDF_pos
  have hN : ∀ x, HasDerivAt (fun x => n x / b x ^ 2)
      (a x * (3 * b x ^ 2 + 2 * (x * (1 - stdCDF x)) * b x - 2 * (1 - stdCDF x) ^ 2) /
        b x ^ 3) x := by
    intro x
    have hC := hasDerivAt_stdCDF x
    have hT : HasDerivAt (fun x => 1 - stdCDF x) (-φ x) x := by simpa using hC.const_sub 1
    have hφ := hasDerivAt_gaussianPDFReal_zero_one x
    have ha := ((hasDerivAt_id' x).mul hC).add hφ
    have hb := hφ.sub ((hasDerivAt_id' x).mul hT)
    have hn := ((hC.mul hb).sub (hT.mul ha)).add ((hasDerivAt_id' x).mul (ha.mul hb))
    convert hn.div (hb.pow 2) (pow_ne_zero 2 (hbpos x).ne') using 1
    have := (hbpos x).ne'
    simp only [Nat.cast_ofNat, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, a, b,
      φ] at this ⊢
    field_simp
    ring
  have hanti : AntitoneOn (fun x => n x / b x ^ 2) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun x _ => (hN x).continuousAt.continuousWithinAt) (fun x _ => (hN x).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx := (mem_Ioi.1 hx).le
    have ha : 0 ≤ a x := add_nonneg (mul_nonneg hx (setIntegral_nonneg measurableSet_Iic
      fun z _ => gaussianPDFReal_nonneg 0 1 z)) (gaussianPDFReal_nonneg 0 1 x)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ha (by linarith [three_mul_sq_add_le hx]))
      (pow_pos (hbpos x) 3).le
  have h0 : n 0 / b 0 ^ 2 = 0 := by
    simp only [n, a, b, stdCDF_zero]
    ring
  have := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hw) hw
  simp only at this
  rw [h0] at this
  have := (div_le_iff₀ (pow_pos (hbpos w) 2)).1 this
  simp only [zero_mul, n, a, b, φ] at this
  exact this

/-- For `w ≥ 0`: `E[(w - Z)⁺] E[(Z - w)⁺] ≤ φ(0) φ(w)`. -/
private theorem mul_le_gaussianPDFReal_of_nonneg {w : ℝ} (hw : 0 ≤ w) :
    (w * stdCDF w + gaussianPDFReal 0 1 w) * (gaussianPDFReal 0 1 w - w * (1 - stdCDF w)) ≤
      gaussianPDFReal 0 1 0 * gaussianPDFReal 0 1 w := by
  let φ := gaussianPDFReal 0 1
  let R : ℝ → ℝ := fun x => (x * stdCDF x + φ x) * (φ x - x * (1 - stdCDF x)) / φ x
  have hφpos : ∀ x, 0 < φ x := fun x => gaussianPDFReal_pos 0 1 x one_ne_zero
  have hR : ∀ x, HasDerivAt R ((stdCDF x * (φ x - x * (1 - stdCDF x)) -
      (1 - stdCDF x) * (x * stdCDF x + φ x) +
      x * ((x * stdCDF x + φ x) * (φ x - x * (1 - stdCDF x)))) / φ x) x := by
    intro x
    have hC := hasDerivAt_stdCDF x
    have hT : HasDerivAt (fun x => 1 - stdCDF x) (-φ x) x := by simpa using hC.const_sub 1
    have hφ := hasDerivAt_gaussianPDFReal_zero_one x
    have ha := ((hasDerivAt_id' x).mul hC).add hφ
    have hb := hφ.sub ((hasDerivAt_id' x).mul hT)
    convert (ha.mul hb).div hφ (hφpos x).ne' using 1
    have := (hφpos x).ne'
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, φ] at this ⊢
    field_simp
    ring
  have hanti : AntitoneOn R (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun x _ => (hR x).continuousAt.continuousWithinAt) (fun x _ => (hR x).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    exact div_nonpos_of_nonpos_of_nonneg (stdCDF_mul_sub_le (mem_Ioi.1 hx).le) (hφpos x).le
  have := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hw) hw
  have h0 : R 0 = φ 0 := by
    have := (hφpos 0).ne'
    simp only [R, zero_mul, zero_add, sub_zero]
    field_simp
  rw [h0] at this
  exact (div_le_iff₀ (hφpos w)).1 this

/-- `E[(w - Z)⁺] E[(Z - w)⁺] ≤ φ(0) φ(w)` for every `w`. -/
private theorem mul_le_gaussianPDFReal (w : ℝ) :
    (w * stdCDF w + gaussianPDFReal 0 1 w) * (gaussianPDFReal 0 1 w - w * (1 - stdCDF w)) ≤
      gaussianPDFReal 0 1 0 * gaussianPDFReal 0 1 w := by
  rcases le_total 0 w with hw | hw
  · exact mul_le_gaussianPDFReal_of_nonneg hw
  · have := mul_le_gaussianPDFReal_of_nonneg (neg_nonneg.2 hw)
    rw [stdCDF_neg, gaussianPDFReal_zero_neg] at this
    convert this using 1
    ring

end ProductBound

/-! ### The Stein solution and its derivative -/

variable {K : ℝ≥0} {h : ℝ → ℝ}

/-- **The Stein equation**: `f_h' w = w f_h w + h w - E[h(Z)]`. -/
theorem hasDerivAt_steinSolution (hh : LipschitzWith K h) (w : ℝ) :
    HasDerivAt (steinSolution h)
      (w * steinSolution h w + (h w - ∫ y, h y ∂gaussianReal 0 1)) w := by
  set N := ∫ y, h y ∂gaussianReal 0 1
  have hc : Continuous fun z => (h z - N) * gaussianPDFReal 0 1 z :=
    (hh.continuous.sub continuous_const).mul
      (continuous_iff_continuousAt.2 fun z => (hasDerivAt_gaussianPDFReal 0 1 z).continuousAt)
  have hi : Integrable fun z => (h z - N) * gaussianPDFReal 0 1 z := by
    simp only [sub_mul]
    exact (integrable_mul_gaussianPDFReal_of_lipschitzWith hh).sub
      ((integrable_gaussianPDFReal 0 1).const_mul N)
  have hpos := gaussianPDFReal_pos 0 1 w one_ne_zero
  have hd := (hasDerivAt_inv_gaussianPDFReal_zero_one w).mul (hasDerivAt_integral_Iic hc hi w)
  have he : steinSolution h = fun w => (gaussianPDFReal 0 1 w)⁻¹ *
      ∫ z in Iic w, (h z - N) * gaussianPDFReal 0 1 z := rfl
  rw [he]
  convert hd using 1
  field_simp

theorem deriv_steinSolution (hh : LipschitzWith K h) (w : ℝ) :
    deriv (steinSolution h) w = w * steinSolution h w + (h w - ∫ y, h y ∂gaussianReal 0 1) :=
  (hasDerivAt_steinSolution hh w).deriv

/-! ### The bounds -/

/-- The decomposition behind the bounds: with `Φ = P(Z ≤ w)`, `T = P(Z > w)`,
`P = ∫_{z ≤ w} (h w - h z) φ z dz` and `Q = ∫_{z > w} (h w - h z) φ z dz`, one has
`h w - E[h(Z)] = P + Q` and `φ(w) f_h(w) = -T P + Φ Q`, together with the Lipschitz bounds on
`P`, `Q` and the Mills–Gordon bounds on `Φ`, `T`. -/
private theorem exists_steinSolution_decomp (hh : LipschitzWith K h) (w : ℝ) :
    ∃ P Q Φ T : ℝ, Φ + T = 1 ∧ 0 ≤ Φ ∧ 0 ≤ T ∧
      |P| ≤ K * (w * Φ + gaussianPDFReal 0 1 w) ∧ |Q| ≤ K * (gaussianPDFReal 0 1 w - w * T) ∧
      gaussianPDFReal 0 1 w * steinSolution h w = -T * P + Φ * Q ∧
      h w - ∫ y, h y ∂gaussianReal 0 1 = P + Q ∧
      w * gaussianPDFReal 0 1 w ≤ (1 + w ^ 2) * T ∧ -w * gaussianPDFReal 0 1 w ≤ (1 + w ^ 2) * Φ ∧
      w * T ≤ gaussianPDFReal 0 1 w ∧ -w * Φ ≤ gaussianPDFReal 0 1 w ∧
      Φ = ∫ z in Iic w, gaussianPDFReal 0 1 z := by
  set φ := gaussianPDFReal 0 1
  have hφi : Integrable φ := integrable_gaussianPDFReal 0 1
  have hhi : Integrable fun z => h z * φ z := integrable_mul_gaussianPDFReal_of_lipschitzWith hh
  have hzi : Integrable fun z => z * φ z := integrable_mul_gaussianPDFReal_zero_one
  set Φ := ∫ z in Iic w, φ z with hΦ
  set T := ∫ z in Ioi w, φ z with hT
  set A := ∫ z in Iic w, h z * φ z with hA
  set B := ∫ z in Ioi w, h z * φ z with hB
  set N := ∫ y, h y ∂gaussianReal 0 1 with hN
  have hΦT : Φ + T = 1 := by
    rw [hΦ, hT, intervalIntegral.integral_Iic_add_Ioi hφi.integrableOn hφi.integrableOn]
    exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hAB : A + B = N := by
    rw [hA, hB, intervalIntegral.integral_Iic_add_Ioi hhi.integrableOn hhi.integrableOn, hN,
      integral_gaussianReal_eq_integral_mul_gaussianPDFReal]
  have hΦ0 : 0 ≤ Φ := setIntegral_nonneg measurableSet_Iic fun z _ => gaussianPDFReal_nonneg 0 1 z
  have hT0 : 0 ≤ T := setIntegral_nonneg measurableSet_Ioi fun z _ => gaussianPDFReal_nonneg 0 1 z
  refine ⟨h w * Φ - A, h w * T - B, Φ, T, hΦT, hΦ0, hT0, ?_, ?_, ?_, ?_,
    mul_gaussianPDFReal_le_integral_Ioi w, ?_, mul_integral_Ioi_gaussianPDFReal_le w, ?_, hΦ⟩
  · -- `|P| ≤ K (w Φ + φ w)`
    have hP : h w * Φ - A = ∫ z in Iic w, (h w - h z) * φ z := by
      simp only [sub_mul]
      rw [integral_sub (hφi.integrableOn.const_mul _) hhi.integrableOn, integral_const_mul]
    have hbound : ∫ z in Iic w, (K : ℝ) * ((w - z) * φ z) = K * (w * Φ + φ w) := by
      simp only [sub_mul]
      rw [integral_const_mul, integral_sub (hφi.integrableOn.const_mul _) hzi.integrableOn,
        integral_const_mul, integral_Iic_mul_gaussianPDFReal]
      ring
    rw [hP, ← hbound, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      ((((hφi.const_mul w).sub hzi).integrableOn.const_mul (K : ℝ)).congr ?_)
      (ae_restrict_of_forall_mem measurableSet_Iic fun z hz => ?_)
    · exact ae_of_all _ fun z => by simp only [Pi.sub_apply]; ring
    · have h1 := hh.dist_le_mul w z
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hz)] at h1
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (gaussianPDFReal_nonneg 0 1 z)
  · -- `|Q| ≤ K (φ w - w T)`
    have hQ : h w * T - B = ∫ z in Ioi w, (h w - h z) * φ z := by
      simp only [sub_mul]
      rw [integral_sub (hφi.integrableOn.const_mul _) hhi.integrableOn, integral_const_mul]
    have hbound : ∫ z in Ioi w, (K : ℝ) * ((z - w) * φ z) = K * (φ w - w * T) := by
      simp only [sub_mul]
      rw [integral_const_mul, integral_sub hzi.integrableOn (hφi.integrableOn.const_mul _),
        integral_const_mul, integral_Ioi_mul_gaussianPDFReal]
    rw [hQ, ← hbound, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      (((hzi.sub (hφi.const_mul w)).integrableOn.const_mul (K : ℝ)).congr ?_)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz => ?_)
    · exact ae_of_all _ fun z => by simp only [Pi.sub_apply]; ring
    · have h1 := hh.dist_le_mul w z
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm w z,
        abs_of_nonneg (sub_nonneg.2 (le_of_lt (mem_Ioi.1 hz)))] at h1
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (gaussianPDFReal_nonneg 0 1 z)
  · -- `φ w f_h w = -T P + Φ Q`
    have hpos := gaussianPDFReal_pos 0 1 w one_ne_zero
    have hI : ∫ z in Iic w, (h z - N) * φ z = A - N * Φ := by
      simp only [sub_mul]
      rw [integral_sub hhi.integrableOn (hφi.integrableOn.const_mul _), integral_const_mul]
    simp only [steinSolution]
    rw [← hN, hI, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    linear_combination (-A) * hΦT + Φ * hAB
  · -- `h w - E[h(Z)] = P + Q`
    linear_combination (-h w) * hΦT + hAB
  · have := mul_gaussianPDFReal_le_integral_Ioi (-w)
    rw [gaussianPDFReal_zero_neg, ← integral_Iic_gaussianPDFReal_eq, neg_sq] at this
    exact this
  · have := mul_integral_Ioi_gaussianPDFReal_le (-w)
    rw [gaussianPDFReal_zero_neg, ← integral_Iic_gaussianPDFReal_eq] at this
    exact this

/-- The algebra behind the bound on `f_h'`: `w f + P + Q = (1 - w T / φ) P + (1 + w Φ / φ) Q`,
both coefficients are nonnegative by the Mills ratio bound, and the resulting bound
`2 φ + 2 w (Φ - T) - 2 w² Φ T / φ` is at most `1 + 2 φ` by Gordon's bound. -/
private theorem abs_mul_add_le_of_decomp {K w φ P Q Φ T f : ℝ} (hK : 0 ≤ K) (hφ : 0 < φ)
    (hsum : Φ + T = 1) (hΦ : 0 ≤ Φ) (hT : 0 ≤ T) (hP : |P| ≤ K * (w * Φ + φ))
    (hQ : |Q| ≤ K * (φ - w * T))
    (hf : φ * f = -T * P + Φ * Q) (g1 : w * φ ≤ (1 + w ^ 2) * T)
    (g2 : -w * φ ≤ (1 + w ^ 2) * Φ) (m1 : w * T ≤ φ) (m2 : -w * Φ ≤ φ) :
    |w * f + (P + Q)| ≤ K * (1 + 2 * φ) := by
  set M := φ⁻¹
  have hM : M * φ = 1 := inv_mul_cancel₀ hφ.ne'
  have hM0 : 0 < M := inv_pos.2 hφ
  have hf' : f = M * (-T * P + Φ * Q) := by rw [← hf, ← mul_assoc, hM, one_mul]
  have d1 : 0 ≤ 1 - w * M * T := by
    have := mul_le_mul_of_nonneg_left m1 hM0.le
    linear_combination this + hM
  have d2 : 0 ≤ 1 + w * M * Φ := by
    have := mul_le_mul_of_nonneg_left m2 hM0.le
    linear_combination this + hM
  have G1 : w ≤ (1 + w ^ 2) * M * T := by
    have := mul_le_mul_of_nonneg_left g1 hM0.le
    linear_combination this - w * hM
  have G2 : -w ≤ (1 + w ^ 2) * M * Φ := by
    have := mul_le_mul_of_nonneg_left g2 hM0.le
    linear_combination this + w * hM
  have heq : w * f + (P + Q) = (1 - w * M * T) * P + (1 + w * M * Φ) * Q := by
    rw [hf']
    ring
  have hid : (1 - w * M * T) * (w * Φ + φ) + (1 + w * M * Φ) * (φ - w * T) =
      2 * φ + 2 * (w * (Φ - T) - w ^ 2 * M * Φ * T) := by
    linear_combination w * (Φ - T) * hM
  have hw2 : 0 < 1 + w ^ 2 := by positivity
  have hkey : 2 * (w * (Φ - T) - w ^ 2 * M * Φ * T) ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ hw2
    rcases le_total 0 w with hw | hw
    · have h1 := mul_le_mul_of_nonneg_left G1 (by positivity : 0 ≤ w ^ 2 * Φ)
      nlinarith [sq_nonneg (w - 1), mul_nonneg (mul_nonneg hw hT) hw2.le]
    · have h1 := mul_le_mul_of_nonneg_left G2 (by positivity : 0 ≤ w ^ 2 * T)
      nlinarith [sq_nonneg (w + 1), mul_nonneg (mul_nonneg (neg_nonneg.2 hw) hΦ) hw2.le]
  rw [heq]
  calc |(1 - w * M * T) * P + (1 + w * M * Φ) * Q|
      ≤ (1 - w * M * T) * |P| + (1 + w * M * Φ) * |Q| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg d1, abs_of_nonneg d2]
    _ ≤ (1 - w * M * T) * (K * (w * Φ + φ)) + (1 + w * M * Φ) * (K * (φ - w * T)) := by
        gcongr
    _ = K * (2 * φ + 2 * (w * (Φ - T) - w ^ 2 * M * Φ * T)) := by
        rw [← hid]
        ring
    _ ≤ K * (1 + 2 * φ) := by nlinarith

/-- The algebra behind the Lipschitz bound: `(1 + w²) f + w (P + Q) = -c₁ P + c₂ Q` with
`c₁ = (1 + w²) T / φ - w ≥ 0` and `c₂ = (1 + w²) Φ / φ + w ≥ 0` (Gordon's bound), and
`c₁ (w Φ + φ) + c₂ (φ - w T) = 1`. -/
private theorem abs_one_add_sq_mul_add_le_of_decomp {K w φ P Q Φ T f : ℝ} (hφ : 0 < φ)
    (hsum : Φ + T = 1) (hP : |P| ≤ K * (w * Φ + φ)) (hQ : |Q| ≤ K * (φ - w * T))
    (hf : φ * f = -T * P + Φ * Q) (g1 : w * φ ≤ (1 + w ^ 2) * T)
    (g2 : -w * φ ≤ (1 + w ^ 2) * Φ) :
    |(1 + w ^ 2) * f + w * (P + Q)| ≤ K := by
  set M := φ⁻¹
  have hM : M * φ = 1 := inv_mul_cancel₀ hφ.ne'
  have hM0 : 0 < M := inv_pos.2 hφ
  have hf' : f = M * (-T * P + Φ * Q) := by rw [← hf, ← mul_assoc, hM, one_mul]
  have c1 : 0 ≤ (1 + w ^ 2) * M * T - w := by
    have := mul_le_mul_of_nonneg_left g1 hM0.le
    linear_combination this - w * hM
  have c2 : 0 ≤ (1 + w ^ 2) * M * Φ + w := by
    have := mul_le_mul_of_nonneg_left g2 hM0.le
    linear_combination this + w * hM
  have heq : (1 + w ^ 2) * f + w * (P + Q) =
      -(((1 + w ^ 2) * M * T - w) * P) + ((1 + w ^ 2) * M * Φ + w) * Q := by
    rw [hf']
    ring
  have hid : ((1 + w ^ 2) * M * T - w) * (w * Φ + φ) + ((1 + w ^ 2) * M * Φ + w) * (φ - w * T) =
      1 := by
    linear_combination (1 + w ^ 2) * (T + Φ) * hM + hsum
  rw [heq]
  calc |-(((1 + w ^ 2) * M * T - w) * P) + ((1 + w ^ 2) * M * Φ + w) * Q|
      ≤ ((1 + w ^ 2) * M * T - w) * |P| + ((1 + w ^ 2) * M * Φ + w) * |Q| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg c1, abs_of_nonneg c2]
    _ ≤ ((1 + w ^ 2) * M * T - w) * (K * (w * Φ + φ)) +
        ((1 + w ^ 2) * M * Φ + w) * (K * (φ - w * T)) := by
        gcongr
    _ = K * (((1 + w ^ 2) * M * T - w) * (w * Φ + φ) +
        ((1 + w ^ 2) * M * Φ + w) * (φ - w * T)) := by ring
    _ = K := by rw [hid, mul_one]

theorem two_mul_inv_sqrt_two_mul_pi : 2 * (√(2 * π))⁻¹ = √(2 / π) := by
  have hπ : 0 < π := pi_pos
  rw [show (2 : ℝ) / π = 2 ^ 2 / (2 * π) by field_simp, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq zero_le_two, div_eq_mul_inv]

/-- **Bound on the derivative of the Stein solution**: if `h` is `K`-Lipschitz, then
`|f_h'| ≤ (1 + √(2/π)) K`. -/
theorem abs_deriv_steinSolution_le (hh : LipschitzWith K h) (w : ℝ) :
    |deriv (steinSolution h) w| ≤ (1 + √(2 / π)) * K := by
  obtain ⟨P, Q, Φ, T, hsum, hΦ, hT, hP, hQ, hf, hPQ, g1, g2, m1, m2, -⟩ :=
    exists_steinSolution_decomp hh w
  rw [deriv_steinSolution hh, hPQ]
  refine (abs_mul_add_le_of_decomp K.2 (gaussianPDFReal_pos 0 1 w one_ne_zero) hsum hΦ hT hP hQ hf
    g1 g2 m1 m2).trans ?_
  have hle : 2 * gaussianPDFReal 0 1 w ≤ √(2 / π) := by
    rw [← two_mul_inv_sqrt_two_mul_pi]
    have := gaussianPDFReal_le 0 1 w
    rw [NNReal.coe_one, mul_one] at this
    linarith
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) K.2

/-- The algebra behind the sharp bound on `f_h'`: with `a = w Φ + φ` and `b = φ - w T`,
`w f + P + Q = (b P + a Q) / φ`, both coefficients are nonnegative by the Mills ratio bound, and
`b (w Φ + φ) + a (φ - w T) = 2 a b`; so `a b ≤ c φ` gives the bound `2 c K`. -/
private theorem abs_mul_add_le_of_decomp_of_mul_le {K w φ P Q Φ T f c : ℝ} (hφ : 0 < φ)
    (hP : |P| ≤ K * (w * Φ + φ)) (hQ : |Q| ≤ K * (φ - w * T))
    (hf : φ * f = -T * P + Φ * Q) (m1 : w * T ≤ φ) (m2 : -w * Φ ≤ φ)
    (hab : (w * Φ + φ) * (φ - w * T) ≤ c * φ) (hK : 0 ≤ K) :
    |w * f + (P + Q)| ≤ 2 * c * K := by
  set M := φ⁻¹
  have hM : M * φ = 1 := inv_mul_cancel₀ hφ.ne'
  have hM0 : 0 < M := inv_pos.2 hφ
  have hf' : f = M * (-T * P + Φ * Q) := by rw [← hf, ← mul_assoc, hM, one_mul]
  have d1 : 0 ≤ 1 - w * M * T := by
    have := mul_le_mul_of_nonneg_left m1 hM0.le
    linear_combination this + hM
  have d2 : 0 ≤ 1 + w * M * Φ := by
    have := mul_le_mul_of_nonneg_left m2 hM0.le
    linear_combination this + hM
  have heq : w * f + (P + Q) = (1 - w * M * T) * P + (1 + w * M * Φ) * Q := by
    rw [hf']
    ring
  have hid : (1 - w * M * T) * (w * Φ + φ) + (1 + w * M * Φ) * (φ - w * T) =
      2 * (M * ((w * Φ + φ) * (φ - w * T))) := by
    linear_combination (-(w * Φ - w * T + 2 * φ)) * hM
  have hc : M * ((w * Φ + φ) * (φ - w * T)) ≤ c := by
    have := mul_le_mul_of_nonneg_left hab hM0.le
    linear_combination this + c * hM
  rw [heq]
  calc |(1 - w * M * T) * P + (1 + w * M * Φ) * Q|
      ≤ (1 - w * M * T) * |P| + (1 + w * M * Φ) * |Q| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg d1, abs_of_nonneg d2]
    _ ≤ (1 - w * M * T) * (K * (w * Φ + φ)) + (1 + w * M * Φ) * (K * (φ - w * T)) := by
        gcongr
    _ = 2 * (M * ((w * Φ + φ) * (φ - w * T))) * K := by
        rw [← hid]
        ring
    _ ≤ 2 * c * K := by gcongr

/-- **Sharp bound on the derivative of the Stein solution**: if `h` is `K`-Lipschitz, then
`|f_h'| ≤ √(2/π) K`. -/
theorem abs_deriv_steinSolution_le_sqrt_two_div_pi (hh : LipschitzWith K h) (w : ℝ) :
    |deriv (steinSolution h) w| ≤ √(2 / π) * K := by
  obtain ⟨P, Q, Φ, T, hsum, -, -, hP, hQ, hf, hPQ, -, -, m1, m2, hΦ⟩ :=
    exists_steinSolution_decomp hh w
  have hab : (w * Φ + gaussianPDFReal 0 1 w) * (gaussianPDFReal 0 1 w - w * T) ≤
      gaussianPDFReal 0 1 0 * gaussianPDFReal 0 1 w := by
    have := mul_le_gaussianPDFReal w
    rw [show T = 1 - Φ by linarith, hΦ]
    exact this
  rw [deriv_steinSolution hh, hPQ]
  refine (abs_mul_add_le_of_decomp_of_mul_le (gaussianPDFReal_pos 0 1 w one_ne_zero) hP hQ hf
    m1 m2 hab K.2).trans (le_of_eq ?_)
  rw [gaussianPDFReal_zero_one, ← two_mul_inv_sqrt_two_mul_pi]
  simp

/-- **Lipschitz bound on the derivative of the Stein solution**: if `h` is `K`-Lipschitz, then
`f_h'` is `2K`-Lipschitz. -/
theorem lipschitzWith_deriv_steinSolution (hh : LipschitzWith K h) :
    LipschitzWith (2 * K) (deriv (steinSolution h)) := by
  set N := ∫ y, h y ∂gaussianReal 0 1
  have hg : ∀ w, HasDerivAt (fun w => w * steinSolution h w)
      ((1 + w ^ 2) * steinSolution h w + w * (h w - N)) w := fun w => by
    convert (hasDerivAt_id' w).mul (hasDerivAt_steinSolution hh w) using 1
    ring
  have hgK : LipschitzWith K fun w => w * steinSolution h w := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun w => (hg w).differentiableAt) fun w => ?_
    rw [(hg w).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    obtain ⟨P, Q, Φ, T, hsum, -, -, hP, hQ, hf, hPQ, g1, g2, -, -, -⟩ :=
      exists_steinSolution_decomp hh w
    rw [hPQ]
    exact abs_one_add_sq_mul_add_le_of_decomp (gaussianPDFReal_pos 0 1 w one_ne_zero) hsum hP hQ
      hf g1 g2
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := hgK.dist_le_mul x y
  have h2 := hh.dist_le_mul x y
  rw [deriv_steinSolution hh, deriv_steinSolution hh, Real.dist_eq]
  simp only [Real.dist_eq] at h1 h2
  calc |x * steinSolution h x + (h x - N) - (y * steinSolution h y + (h y - N))|
      = |(x * steinSolution h x - y * steinSolution h y) + (h x - h y)| := by ring_nf
    _ ≤ |x * steinSolution h x - y * steinSolution h y| + |h x - h y| := abs_add_le _ _
    _ ≤ (2 * K : ℝ≥0) * |x - y| := by push_cast; linarith

end ProbabilityTheory
