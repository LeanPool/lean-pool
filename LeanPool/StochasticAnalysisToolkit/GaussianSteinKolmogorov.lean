/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.GaussianSteinLipschitz
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Convex.Deriv

/-!
# The Gaussian Stein solution for Kolmogorov test functions

For `z ∈ ℝ` and the test function `h_z = 1_{(-∞, z]}`, the Stein equation
`f'(w) - w f(w) = h_z(w) - Φ(z)` of the standard Gaussian law has the solution
`f_z(w) = (Φ(min w z) - Φ(w) Φ(z)) / φ(w)`, where `Φ` and `φ` are the standard Gaussian distribution
function and density. It is `ProbabilityTheory.steinSolution` for `h_z`, but `h_z` is
not Lipschitz, so the bounds of `LeanPool.StochasticAnalysisToolkit.GaussianSteinLipschitz` do not
apply: `f_z` is only piecewise `C¹`, and its derivative jumps by `-1` at `z`. Here `f_z'` is the
function given by the Stein equation, `w f_z(w) + 1_{w ≤ z} - Φ(z)`, which is the derivative of
`f_z` off `z` and its left derivative at `z`.

## Main results

* `steinSolution_indicator_Iic`: `steinSolution (1_{(-∞, z]}) = steinKol z` (existence and the
  explicit formula).
* `hasDerivAt_steinKol`, `hasDerivWithinAt_steinKol_Iic`, `hasDerivWithinAt_steinKol_Ici`: the
  Stein equation off `z`, and the left and right derivatives at `z`.
* `abs_steinKol_le`, `abs_steinKolDeriv_le`: `‖f_z‖_∞ ≤ √(2π)/4` and `‖f_z'‖_∞ ≤ 1`
  (Chen–Goldstein–Shao 2011, Lemma 2.3). The first rests on `four_mul_Phi_mul_one_sub_le`,
  `4 Φ(x)(1 - Φ(x)) ≤ e^{-x²/2}`.
* `abs_steinKol_sub_le`: `f_z` is `1`-Lipschitz.

## Implementation notes

`4 Φ(x)(1 - Φ(x)) ≤ e^{-x²/2}` is proved for `x ≥ 0` by studying
`E(x) = e^{-x²/2} - 4 Φ(x)(1 - Φ(x))`: `E(0) = 0`, `E(x) → 0` as `x → ∞`, and
`E' = φ k` with `k(x) = 4(2Φ(x) - 1) - √(2π) x` concave and `k(0) = 0`, so `E` increases while
`k ≥ 0` and decreases afterwards. The fundamental theorem of calculus for `f_z` is
`MeasureTheory.integral_eq_of_hasDerivAt_off_countable`, with the exceptional set `{z}`.

## References

* L. H. Y. Chen, L. Goldstein, Q.-M. Shao, *Normal approximation by Stein's method*, Springer,
  2011, Lemma 2.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology TauCeti.Probability
open scoped NNReal Interval

noncomputable section

namespace ProbabilityTheory.SteinKolmogorov

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

theorem phi_pos (x : ℝ) : 0 < φ x := gaussianPDFReal_pos 0 1 x one_ne_zero

theorem continuous_phi : Continuous φ :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_gaussianPDFReal 0 1 x).continuousAt

theorem continuous_Phi : Continuous Φ :=
  continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

theorem integral_Iic_phi (x : ℝ) : ∫ t in Iic x, φ t = Φ x := by
  rw [integral_Iic_gaussianPDFReal 0 one_ne_zero, cdf_gaussianReal_zero_one]
  simp

/-- The Mills ratio bound `x (1 - Φ(x)) ≤ φ(x)`. -/
theorem mul_one_sub_Phi_le (x : ℝ) : x * (1 - Φ x) ≤ φ x := by
  have h := mul_integral_Ioi_gaussianPDFReal_le x
  rwa [integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero, NNReal.coe_one, Real.sqrt_one,
    div_one, zero_sub, cdf_gaussianReal_zero_one_neg] at h

/-- The Mills ratio bound `-x Φ(x) ≤ φ(x)`. -/
theorem neg_mul_Phi_le (x : ℝ) : -x * Φ x ≤ φ x := by
  have h := mul_one_sub_Phi_le (-x)
  rwa [cdf_gaussianReal_zero_one_neg, sub_sub_cancel, gaussianPDFReal_zero_neg] at h

theorem sqrt_two_pi_mul_phi (x : ℝ) : √(2 * Real.pi) * φ x = Real.exp (-(x ^ 2 / 2)) := by
  rw [gaussianPDFReal_zero_one, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]


theorem hasDerivAt_phi (x : ℝ) : HasDerivAt φ (-(x * φ x)) x := by
  convert hasDerivAt_gaussianPDFReal 0 1 x using 1
  simp

theorem hasDerivAt_Phi (x : ℝ) : HasDerivAt Φ (φ x) x :=
  hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

theorem Phi_zero : Φ 0 = 1 / 2 := cdf_gaussianReal_self 0 one_ne_zero

theorem Phi_pos (x : ℝ) : 0 < Φ x := cdf_gaussianReal_pos 0 one_ne_zero x

theorem Phi_lt_one (x : ℝ) : Φ x < 1 := cdf_gaussianReal_lt_one 0 one_ne_zero x

theorem tendsto_phi_atTop : Tendsto φ atTop (𝓝 0) :=
  tendsto_gaussianPDFReal_zero_one_cocompact.mono_left atTop_le_cocompact

private theorem four_mul_Phi_mul_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    4 * (Φ x * (1 - Φ x)) ≤ √(2 * Real.pi) * φ x := by
  set c := √(2 * Real.pi) with hc
  let k : ℝ → ℝ := fun t => 4 * (2 * Φ t - 1) - c * t
  let E : ℝ → ℝ := fun t => c * φ t - 4 * (Φ t * (1 - Φ t))
  have hk (t : ℝ) : HasDerivAt k (8 * φ t - c) t := by
    exact (((((hasDerivAt_Phi t).const_mul 2).sub_const 1).const_mul 4).sub
      ((hasDerivAt_id' t).const_mul c)).congr_deriv (by ring)
  have hE (t : ℝ) : HasDerivAt E (φ t * k t) t := by
    have := ((hasDerivAt_phi t).const_mul c).sub
      (((hasDerivAt_Phi t).mul ((hasDerivAt_Phi t).const_sub 1)).const_mul 4)
    convert this using 1
    simp only [k]
    ring
  have hk0 : k 0 = 0 := by simp [k]
  have hE0 : E 0 = 0 := by
    simp only [E, hc, sqrt_two_pi_mul_phi, Phi_zero]
    norm_num
  have hkc : ConcaveOn ℝ (Ici 0) k := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
      (fun t _ => (hk t).continuousAt.continuousWithinAt)
      (fun t _ => (hk t).differentiableAt.differentiableWithinAt) ?_
    have hd : deriv k = fun t => 8 * φ t - c := funext fun t => (hk t).deriv
    rw [hd, interior_Ici]
    intro s hs t _ hst
    have hs' : 0 < s := hs
    have h2 : s ^ 2 ≤ t ^ 2 := by nlinarith
    have : φ t ≤ φ s := by
      rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
      gcongr
    simp only
    linarith
  rcases le_or_gt 0 (k x) with hkx | hkx
  · have hpos : ∀ t ∈ Icc 0 x, 0 ≤ k t := by
      intro t ht
      rcases eq_or_lt_of_le hx with rfl | hx'
      · rw [le_antisymm ht.2 ht.1, hk0]
      have := hkc.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hx) 
        (sub_nonneg.2 ((div_le_one hx').2 ht.2)) (div_nonneg ht.1 hx)
        (by ring : 1 - t / x + t / x = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, hk0] at this
      rw [div_mul_cancel₀ t hx'.ne'] at this
      exact le_trans (mul_nonneg (div_nonneg ht.1 hx) hkx) this
    have hmono : MonotoneOn E (Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t _ => (hE t).continuousAt.continuousWithinAt)
        (fun t _ => (hE t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hE t).deriv]
      exact mul_nonneg (phi_pos t).le (hpos t (Ioo_subset_Icc_self ht))
    have := hmono (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) hx
    simp only [E] at this hE0
    linarith
  · have hx' : 0 < x := lt_of_le_of_ne hx (by rintro rfl; linarith)
    have hneg : ∀ y ∈ Ici x, k y ≤ 0 := by
      intro y hy
      have hy' : 0 < y := lt_of_lt_of_le hx' hy
      have := hkc.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hy'.le) 
        (sub_nonneg.2 ((div_le_one hy').2 hy)) (div_nonneg hx hy'.le)
        (by ring : 1 - x / y + x / y = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, hk0] at this
      rw [div_mul_cancel₀ x hy'.ne'] at this
      exact (neg_of_mul_neg_right (lt_of_le_of_lt this hkx) (div_nonneg hx hy'.le)).le
    have hanti : AntitoneOn E (Ici x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici x)
        (fun t _ => (hE t).continuousAt.continuousWithinAt)
        (fun t _ => (hE t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Ici] at ht
      rw [(hE t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (phi_pos t).le (hneg t (Ioi_subset_Ici_self ht))
    have hlim : Tendsto E atTop (𝓝 0) := by
      have := (tendsto_phi_atTop.const_mul c).sub
        (((tendsto_cdf_atTop (μ := gaussianReal 0 1)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_cdf_atTop (μ := gaussianReal 0 1)))).const_mul 4)
      simpa using this
    have := le_of_tendsto hlim (eventually_atTop.2 ⟨x, fun y hy =>
      hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy⟩)
    simp only [E] at this
    linarith

/-- `4 Φ(x) (1 - Φ(x)) ≤ e^{-x²/2}`: equivalently `P(|N| ≤ |x|)² ≥ 1 - e^{-x²/2}`. -/
theorem four_mul_Phi_mul_one_sub_le (x : ℝ) :
    4 * (Φ x * (1 - Φ x)) ≤ √(2 * Real.pi) * φ x := by
  rcases le_total 0 x with hx | hx
  · exact four_mul_Phi_mul_le_of_nonneg hx
  · have := four_mul_Phi_mul_le_of_nonneg (neg_nonneg.2 hx)
    rwa [cdf_gaussianReal_zero_one_neg, gaussianPDFReal_zero_neg, sub_sub_cancel,
      mul_comm (1 - Φ x)] at this


/-! ### The Stein solution for `1_{(-∞, z]}` -/

/-- The solution of the Gaussian Stein equation `f' w - w f w = 1_{w ≤ z} - Φ(z)`:
`f_z(w) = (Φ(min w z) - Φ(w) Φ(z)) / φ(w)`, that is `√(2π) e^{w²/2} Φ(w) (1 - Φ(z))` for
`w ≤ z` and `√(2π) e^{w²/2} Φ(z) (1 - Φ(w))` for `w > z`. -/
def steinKol (z w : ℝ) : ℝ := (Φ (min w z) - Φ w * Φ z) / φ w

/-- The derivative of `steinKol z`, given by the Stein equation
`f_z'(w) = w f_z(w) + 1_{w ≤ z} - Φ(z)`. At the jump `w = z` it is the left derivative. -/
def steinKolDeriv (z w : ℝ) : ℝ := w * steinKol z w + ((Iic z).indicator 1 w - Φ z)

variable {z w : ℝ}

theorem steinKol_of_le (h : w ≤ z) : steinKol z w = Φ w * (1 - Φ z) / φ w := by
  rw [steinKol, min_eq_left h]
  ring

theorem steinKol_of_ge (h : z ≤ w) : steinKol z w = Φ z * (1 - Φ w) / φ w := by
  rw [steinKol, min_eq_right h]
  ring

/-- **Existence and explicit formula**: `steinKol z` is the Gaussian Stein solution
`φ(w)⁻¹ ∫_{-∞}^w (h(t) - E[h(N)]) φ(t) dt` for the test function `h = 1_{(-∞, z]}`. -/
theorem steinSolution_indicator_Iic (z : ℝ) :
    steinSolution ((Iic z).indicator 1) = steinKol z := by
  funext w
  have hN : ∫ y, (Iic z).indicator (1 : ℝ → ℝ) y ∂gaussianReal 0 1 = Φ z := by
    rw [integral_indicator_one measurableSet_Iic, cdf_eq_real]
  have h1 : (fun t => ((Iic z).indicator (1 : ℝ → ℝ) t - Φ z) * φ t) =
      fun t => (Iic z).indicator φ t - Φ z * φ t := by
    funext t
    by_cases ht : t ∈ Iic z <;> simp [ht]
    ring
  have hint : ∫ t in Iic w, ((Iic z).indicator (1 : ℝ → ℝ) t - Φ z) * φ t =
      Φ (min w z) - Φ w * Φ z := by
    rw [h1, integral_sub ((integrable_gaussianPDFReal 0 1).indicator measurableSet_Iic).integrableOn
      ((integrable_gaussianPDFReal 0 1).const_mul _).integrableOn,
      setIntegral_indicator measurableSet_Iic, Iic_inter_Iic, integral_const_mul,
      integral_Iic_phi, integral_Iic_phi]
    ring_nf
  rw [steinSolution, hN, hint, steinKol, div_eq_inv_mul]

theorem continuous_steinKol (z : ℝ) : Continuous (steinKol z) :=
  ((continuous_Phi.comp (continuous_id.min continuous_const)).sub
    (continuous_Phi.mul continuous_const)).div continuous_phi fun w => (phi_pos w).ne'

private theorem hasDerivAt_aux (c d w : ℝ) :
    HasDerivAt (fun t => (c + d * Φ t) / φ t) (d + w * ((c + d * Φ w) / φ w)) w := by
  have := (((hasDerivAt_Phi w).const_mul d).const_add c).div (hasDerivAt_phi w) (phi_pos w).ne'
  convert this using 1
  have := (phi_pos w).ne'
  field_simp
  ring

/-- **The Stein equation** off the jump: `f_z'(w) = w f_z(w) + 1_{w ≤ z} - Φ(z)` for `w ≠ z`. -/
theorem hasDerivAt_steinKol (hw : w ≠ z) : HasDerivAt (steinKol z) (steinKolDeriv z w) w := by
  rcases hw.lt_or_gt with h | h
  · have hev : steinKol z =ᶠ[𝓝 w] fun t => (0 + (1 - Φ z) * Φ t) / φ t := by
      filter_upwards [Iio_mem_nhds h] with t ht
      rw [steinKol_of_le (le_of_lt ht)]
      ring
    convert (hasDerivAt_aux 0 (1 - Φ z) w).congr_of_eventuallyEq hev using 1
    rw [steinKolDeriv, indicator_of_mem (mem_Iic.2 h.le), steinKol_of_le h.le]
    simp only [Pi.one_apply]
    ring
  · have hev : steinKol z =ᶠ[𝓝 w] fun t => (Φ z + -Φ z * Φ t) / φ t := by
      filter_upwards [Ioi_mem_nhds h] with t ht
      rw [steinKol_of_ge (le_of_lt ht)]
      ring
    convert (hasDerivAt_aux (Φ z) (-Φ z) w).congr_of_eventuallyEq hev using 1
    rw [steinKolDeriv, indicator_of_notMem (notMem_Iic.2 h), steinKol_of_ge h.le]
    ring

/-- At the jump, `steinKolDeriv z z` is the **left** derivative of `steinKol z`. -/
theorem hasDerivWithinAt_steinKol_Iic (z : ℝ) :
    HasDerivWithinAt (steinKol z) (steinKolDeriv z z) (Iic z) z := by
  have h := (hasDerivAt_aux 0 (1 - Φ z) z).hasDerivWithinAt (s := Iic z)
  refine (h.congr (fun t ht => ?_) ?_).congr_deriv ?_
  · rw [steinKol_of_le ht]
    ring
  · rw [steinKol_of_le le_rfl]
    ring
  · rw [steinKolDeriv, indicator_of_mem (mem_Iic.2 le_rfl), steinKol_of_le le_rfl]
    simp only [Pi.one_apply]
    ring

/-- At the jump, the **right** derivative of `steinKol z` is `steinKolDeriv z z - 1`. -/
theorem hasDerivWithinAt_steinKol_Ici (z : ℝ) :
    HasDerivWithinAt (steinKol z) (steinKolDeriv z z - 1) (Ici z) z := by
  have h := (hasDerivAt_aux (Φ z) (-Φ z) z).hasDerivWithinAt (s := Ici z)
  refine (h.congr (fun t ht => ?_) ?_).congr_deriv ?_
  · rw [steinKol_of_ge ht]
    ring
  · rw [steinKol_of_ge le_rfl]
    ring
  · rw [steinKolDeriv, indicator_of_mem (mem_Iic.2 le_rfl), steinKol_of_ge le_rfl]
    simp only [Pi.one_apply]
    ring

theorem intervalIntegrable_steinKolDeriv (z a b : ℝ) :
    IntervalIntegrable (steinKolDeriv z) volume a b := by
  have hind : IntervalIntegrable ((Iic z).indicator (1 : ℝ → ℝ)) volume a b :=
    (intervalIntegrable_iff.2 ((intervalIntegrable_const (c := (1 : ℝ))).def'.indicator
      measurableSet_Iic))
  exact ((continuous_id.mul (continuous_steinKol z)).intervalIntegrable a b).add
    (hind.sub intervalIntegrable_const)

/-- The fundamental theorem of calculus for the piecewise `C¹` function `steinKol z`. -/
theorem steinKol_sub_eq_integral (z a b : ℝ) :
    steinKol z b - steinKol z a = ∫ t in a..b, steinKolDeriv z t :=
  (integral_eq_of_hasDerivAt_off_countable (steinKol z) (steinKolDeriv z) (countable_singleton z)
    (continuous_steinKol z).continuousOn (fun _ ht => hasDerivAt_steinKol ht.2)
    (intervalIntegrable_steinKolDeriv z a b)).symm


/-! ### The bounds of Chen–Goldstein–Shao (2011), Lemma 2.3 -/

theorem steinKol_pos (z w : ℝ) : 0 < steinKol z w := by
  rcases le_total w z with h | h
  · rw [steinKol_of_le h]
    exact div_pos (mul_pos (Phi_pos w) (sub_pos.2 (Phi_lt_one z))) (phi_pos w)
  · rw [steinKol_of_ge h]
    exact div_pos (mul_pos (Phi_pos z) (sub_pos.2 (Phi_lt_one w))) (phi_pos w)

/-- `f_z ≤ √(2π) / 4`. -/
theorem steinKol_le (z w : ℝ) : steinKol z w ≤ √(2 * Real.pi) / 4 := by
  have key := four_mul_Phi_mul_one_sub_le w
  have hφ := phi_pos w
  have hP := Phi_pos w
  have hP1 := Phi_lt_one w
  rcases le_total w z with h | h
  · have hm : Φ w ≤ Φ z := (cdf (gaussianReal 0 1)).mono h
    rw [steinKol_of_le h, div_le_iff₀ hφ]
    nlinarith
  · have hm : Φ z ≤ Φ w := (cdf (gaussianReal 0 1)).mono h
    rw [steinKol_of_ge h, div_le_iff₀ hφ]
    nlinarith

/-- Chen–Goldstein–Shao (2011), Lemma 2.3, first bound: `‖f_z‖_∞ ≤ √(2π) / 4`. -/
theorem abs_steinKol_le (z w : ℝ) : |steinKol z w| ≤ √(2 * Real.pi) / 4 := by
  rw [abs_of_pos (steinKol_pos z w)]
  exact steinKol_le z w

/-- Chen–Goldstein–Shao (2011), Lemma 2.3, second bound: `‖f_z'‖_∞ ≤ 1`. -/
theorem abs_steinKolDeriv_le (z w : ℝ) : |steinKolDeriv z w| ≤ 1 := by
  have hφ := phi_pos w
  have hP := Phi_pos w
  have hP1 := Phi_lt_one w
  have hQ := Phi_pos z
  have hQ1 := Phi_lt_one z
  have m1 := mul_one_sub_Phi_le w
  have m2 := neg_mul_Phi_le w
  rcases le_or_gt w z with h | h
  · have hm : Φ w ≤ Φ z := (cdf (gaussianReal 0 1)).mono h
    rw [steinKolDeriv, steinKol_of_le h, indicator_of_mem (mem_Iic.2 h), Pi.one_apply]
    set u := w * (Φ w * (1 - Φ z) / φ w)
    have hu : u * φ w = w * Φ w * (1 - Φ z) := by
      simp only [u]
      field_simp
    rw [abs_le]
    constructor
    · nlinarith
    · rcases le_or_gt w 0 with hw | hw
      · nlinarith
      · nlinarith
  · have hm : Φ z ≤ Φ w := (cdf (gaussianReal 0 1)).mono h.le
    rw [steinKolDeriv, steinKol_of_ge h.le, indicator_of_notMem (notMem_Iic.2 h)]
    set u := w * (Φ z * (1 - Φ w) / φ w)
    have hu : u * φ w = w * Φ z * (1 - Φ w) := by
      simp only [u]
      field_simp
    rw [abs_le]
    constructor
    · rcases le_or_gt 0 w with hw | hw
      · nlinarith
      · nlinarith
    · nlinarith

/-- `f_z` is `1`-Lipschitz. -/
theorem abs_steinKol_sub_le (z a b : ℝ) : |steinKol z b - steinKol z a| ≤ |b - a| := by
  rw [steinKol_sub_eq_integral]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (f := steinKolDeriv z) (a := a) (b := b) fun t _ => by simpa using abs_steinKolDeriv_le z t

end ProbabilityTheory.SteinKolmogorov
