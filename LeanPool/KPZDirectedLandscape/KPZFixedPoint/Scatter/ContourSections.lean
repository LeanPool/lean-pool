/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Scatter.AnchorIntegral
public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Quadratic Gaussian growth and cubic decay on the scattering contours. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open Classical in
local instance (J : Finset ℝ) : IsProbabilityMeasure (gridGaussian J) := by
  unfold gridGaussian
  infer_instance

open Classical in
theorem scatterContour_re (a : ℝ) : ((scatterContour a : ℂ)).re = Real.sqrt (1 + a ^ 2) := by
  simp [scatterContour, Complex.add_re, Complex.mul_re]

open Classical in
theorem scatterContour_im (a : ℝ) : ((scatterContour a : ℂ)).im = a := by
  simp [scatterContour, Complex.add_im, Complex.mul_im]

open Classical in
private theorem scatter_sqrt_sq (a : ℝ) : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 :=
  Real.sq_sqrt (by positivity)

open Classical in
theorem scatterContour_re_ge_one (a : ℝ) : 1 ≤ ((scatterContour a : ℂ)).re := by
  rw [scatterContour_re]
  calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + a ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg a])

open Classical in
private theorem abs_le_scatterContour_re (a : ℝ) : |a| ≤ ((scatterContour a : ℂ)).re := by
  rw [scatterContour_re, ← Real.sqrt_sq_eq_abs a]
  exact Real.sqrt_le_sqrt (by linarith)

open Classical in
theorem scatterContour_re_le (a : ℝ) : ((scatterContour a : ℂ)).re ≤ 1 + |a| := by
  rw [scatterContour_re, Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [sq_abs a, abs_nonneg a]⟩

open Classical in
theorem scatterContour_sq_re (a : ℝ) : ((scatterContour a : ℂ) ^ 2).re = 1 := by
  rw [pow_two, Complex.mul_re, scatterContour_re, scatterContour_im, ← pow_two, scatter_sqrt_sq]
  ring

open Classical in
theorem scatterContour_cube_re_le (a : ℝ) :
    ((scatterContour a : ℂ) ^ 3).re ≤ 1 + |a| - 2 * |a| ^ 3 := by
  let s := Real.sqrt (1 + a ^ 2)
  have he : ((scatterContour a : ℂ) ^ 3).re = s - 2 * s * a ^ 2 := by
    rw [pow_succ, Complex.mul_re, scatterContour_sq_re, pow_two, Complex.mul_im,
      scatterContour_re, scatterContour_im]
    dsimp [s]
    ring
  rw [he]
  have h₁ : s ≤ 1 + |a| := by simpa only [s, scatterContour_re] using scatterContour_re_le a
  have h₂ : |a| ≤ s := by simpa only [s, scatterContour_re] using abs_le_scatterContour_re a
  have hp := mul_le_mul_of_nonneg_right h₂ (sq_nonneg a)
  have heq : |a| ^ 3 = |a| * a ^ 2 := by rw [pow_succ, sq_abs]; ring
  rw [heq]
  linarith

open Classical in
theorem continuous_scatterContour_complex : Continuous (fun a : ℝ => (scatterContour a : ℂ)) := by
  change Continuous (fun a : ℝ => (Real.sqrt (1 + a ^ 2) : ℂ) + Complex.I * (a : ℂ))
  fun_prop

open Classical in
theorem continuous_scatterTangent : Continuous scatterTangent := by
  unfold scatterTangent
  refine (Complex.continuous_ofReal.comp ?_).add continuous_const
  exact continuous_id.div (by fun_prop) (fun a => (Real.sqrt_pos.2 (by positivity)).ne')

open Classical in
theorem norm_scatterTangent_le (a : ℝ) : ‖scatterTangent a‖ ≤ 2 := by
  have h := abs_le_scatterContour_re a
  rw [scatterContour_re] at h
  have hs : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hd : |a| / Real.sqrt (1 + a ^ 2) ≤ 1 := (div_le_one hs).2 h
  unfold scatterTangent
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, abs_div, abs_of_pos hs]
  linarith

open Classical in
/-- A common quadratic bound for the real Gaussian moments after the anchor integral. -/
noncomputable def scatterGaussianScale (h : FiniteWedge) : ℝ :=
  ∑ j : wedgeGrid h, (gridIncrementVariance (wedgeGrid h) j : ℝ) / 2

open Classical in
/-- A height bound used only on the finite wedge. -/
noncomputable def scatterHeightScale (h : FiniteWedge) : ℝ := ∑ i : h.sites, |h.height i|

open Classical in
theorem scatterGaussianScale_nonneg (h : FiniteWedge) : 0 ≤ scatterGaussianScale h := by
  unfold scatterGaussianScale
  positivity

open Classical in
theorem scatterHeightScale_nonneg (h : FiniteWedge) : 0 ≤ scatterHeightScale h := by
  unfold scatterHeightScale
  positivity

open Classical in
private theorem abs_height_le_scatterHeightScale (h : FiniteWedge) (i : h.sites) :
    |h.height i| ≤ scatterHeightScale h :=
  Finset.single_le_sum (fun j _ => abs_nonneg (h.height j)) (Finset.mem_univ i)

open Classical in
/-- The normalized terminal coefficients lie in the interval from zero to the anchor rate. -/
theorem scatterTerminalCoeff_bounds (h : FiniteWedge) (lam mu : RightHalfPlane) (j : wedgeGrid h) :
    0 ≤ scatterTerminalCoeff h lam mu j ∧
      scatterTerminalCoeff h lam mu j ≤ scatterAnchorRate lam mu := by
  unfold scatterTerminalCoeff scatterAnchorRate
  exact ⟨add_nonneg (mul_nonneg lam.property.le (scatterCell_nonneg _ _))
      (mul_nonneg mu.property.le (scatterCell_nonneg _ _)),
    add_le_add (mul_le_of_le_one_right lam.property.le (scatterCell_le_one _ _))
      (mul_le_of_le_one_right mu.property.le (scatterCell_le_one _ _))⟩

open Classical in
private theorem abs_scatterHitCoeff_le (h : FiniteWedge) (lam mu : RightHalfPlane)
    (i : h.sites) (j : wedgeGrid h) :
    |scatterHitCoeff h lam mu i j| ≤ scatterAnchorRate lam mu + 1 := by
  have hk : 0 ≤ scatterAnchorRate lam mu + 1 := by
    have hl : 0 < (lam : ℂ).re := lam.property
    have hm : 0 < (mu : ℂ).re := mu.property
    unfold scatterAnchorRate
    linarith
  obtain ⟨h₀, h₁⟩ := scatterTerminalCoeff_bounds h lam mu j
  have h₂ := mul_nonneg hk (scatterCell_nonneg (scatterSite h i) j)
  have h₃ := mul_le_of_le_one_right hk (scatterCell_le_one (scatterSite h i) j)
  rw [abs_le]
  unfold scatterHitCoeff
  constructor <;> linarith

open Classical in
private theorem integral_scatterGaussianExp_le (h : FiniteWedge) (c : wedgeGrid h → ℝ)
    (B : ℝ) (hc : ∀ j, |c j| ≤ B) :
    (∫ w, scatterGaussianExp c w ∂gridGaussian (wedgeGrid h)) ≤
      Real.exp (scatterGaussianScale h * B ^ 2) := by
  rw [integral_scatterGaussianExp, Real.exp_le_exp, scatterGaussianScale, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have h₀ : 0 ≤ B := (abs_nonneg _).trans (hc j)
  have hp : c j ^ 2 ≤ B ^ 2 := by
    have ha := hc j
    nlinarith [sq_abs (c j), mul_nonneg (sub_nonneg.mpr ha) (add_nonneg h₀ (abs_nonneg (c j)))]
  have hv : 0 ≤ (gridIncrementVariance (wedgeGrid h) j : ℝ) := NNReal.coe_nonneg _
  calc
    _ = ((gridIncrementVariance (wedgeGrid h) j : ℝ) / 2) * c j ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

open Classical in
private theorem scatterAnchorRate_contour_ge (a b : ℝ) :
    2 ≤ scatterAnchorRate (scatterContour a) (scatterContour b) := by
  unfold scatterAnchorRate
  linarith [scatterContour_re_ge_one a, scatterContour_re_ge_one b]

open Classical in
private theorem scatterAnchorRate_contour_sq_le (a b : ℝ) :
    (scatterAnchorRate (scatterContour a) (scatterContour b) + 1) ^ 2 ≤ 27 * (1 + a ^ 2 + b ^ 2)
      := by
  let k := scatterAnchorRate (scatterContour a) (scatterContour b)
  have hg : 2 ≤ k := scatterAnchorRate_contour_ge a b
  have h₀ : k + 1 ≤ 3 + |a| + |b| := by
    unfold k scatterAnchorRate
    linarith [scatterContour_re_le a, scatterContour_re_le b]
  have h₁ : (k + 1) ^ 2 ≤ (3 + |a| + |b|) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₀)
      (show 0 ≤ (3 + |a| + |b|) + (k + 1) by linarith)]
  refine h₁.trans ?_
  nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|), sq_nonneg (|a| - 3),
    sq_nonneg (|b| - 3)]

open Classical in
/-- The integrated absolute envelope grows at most quadratically in the contour parameters. -/
theorem integral_scatterAnchorEnvelope_contour_le (h : FiniteWedge) (a b : ℝ) :
    (∫ p, scatterAnchorEnvelope h (scatterContour a) (scatterContour b) p
      ∂volume.prod (gridGaussian (wedgeGrid h))) ≤
      (1 + h.sites.card : ℝ) * Real.exp
        (|2 * wedgeRadius h| + 27 * (scatterHeightScale h + scatterGaussianScale h) *
          (1 + a ^ 2 + b ^ 2)) := by
  let lam := scatterContour a
  let mu := scatterContour b
  let k := scatterAnchorRate lam mu
  let c := scatterTerminalCoeff h lam mu
  let g := gridGaussian (wedgeGrid h)
  let A := scatterGaussianScale h
  let H := scatterHeightScale h
  have hk : 2 ≤ k := scatterAnchorRate_contour_ge a b
  have hk' : 0 < k := by linarith
  have hc (j : wedgeGrid h) : |c j| ≤ k + 1 := by
    obtain ⟨h₀, h₁⟩ := scatterTerminalCoeff_bounds h lam mu j
    rw [abs_of_nonneg h₀]
    exact h₁.trans (le_add_of_nonneg_right zero_le_one)
  have hneg : Integrable (fun p : ℝ × (wedgeGrid h → ℝ) =>
      scatterAnchorNeg k p.1 * scatterGaussianExp c p.2) (volume.prod g) :=
    (integrable_scatterAnchorNeg hk').mul_prod (integrable_scatterGaussianExp c)
  have hpos (i : h.sites) : Integrable (fun p : ℝ × (wedgeGrid h → ℝ) =>
      Real.exp ((k + 1) * h.height i) *
        (scatterAnchorPos p.1 * scatterGaussianExp (scatterHitCoeff h lam mu i) p.2))
      (volume.prod g) :=
    (integrable_scatterAnchorPos.mul_prod (integrable_scatterGaussianExp _)).const_mul _
  have hA : 0 ≤ A := scatterGaussianScale_nonneg h
  have hH : 0 ≤ H := scatterHeightScale_nonneg h
  have hshift : scatterAnchorShift h lam mu ≤ |2 * wedgeRadius h| := by
    dsimp [scatterAnchorShift, lam, mu]
    rw [scatterContour_sq_re, scatterContour_sq_re]
    linarith [neg_le_abs (2 * wedgeRadius h)]
  have hcut (i : h.sites) : (k + 1) * h.height i ≤ H * (k + 1) ^ 2 := by
    have hs : 0 ≤ k + 1 := by linarith
    have h₀ : h.height i ≤ H := (le_abs_self _).trans (abs_height_le_scatterHeightScale h i)
    have h₁ : k + 1 ≤ (k + 1) ^ 2 := by nlinarith [sq_nonneg k]
    calc
      _ ≤ H * (k + 1) := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left h₀ hs
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hH
  let E := Real.exp ((H + A) * (k + 1) ^ 2)
  change (∫ p, Real.exp (scatterAnchorShift h lam mu) *
    (scatterAnchorNeg k p.1 * scatterGaussianExp c p.2 +
     ∑ i : h.sites, Real.exp ((k + 1) * h.height i) *
        (scatterAnchorPos p.1 * scatterGaussianExp (scatterHitCoeff h lam mu i) p.2))
    ∂volume.prod g) ≤ _
  rw [integral_const_mul, integral_add hneg (integrable_finsetSum _ fun i _ => hpos i),
    integral_finsetSum _ (fun i _ => hpos i), integral_prod_mul, integral_scatterAnchorNeg hk']
  have hfirst : 1 / k * (∫ w, scatterGaussianExp c w ∂g) ≤ E := by
    refine (mul_le_mul (div_le_one hk' |>.2 (by linarith)) (integral_scatterGaussianExp_le h c _ hc)
      (integral_nonneg (fun _ => (Real.exp_pos _).le)) zero_le_one).trans ?_
    rw [one_mul]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hH) (sq_nonneg _)
  have hrest (i : h.sites) :
      (∫ p, Real.exp ((k + 1) * h.height i) *
        (scatterAnchorPos p.1 * scatterGaussianExp (scatterHitCoeff h lam mu i) p.2)
          ∂volume.prod g) ≤ E := by
    rw [integral_const_mul, integral_prod_mul, integral_scatterAnchorPos, one_mul]
    refine (mul_le_mul_of_nonneg_left (integral_scatterGaussianExp_le h _ _
      (abs_scatterHitCoeff_le h lam mu i)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change _ + A * (k + 1) ^ 2 ≤ (H + A) * (k + 1) ^ 2
    calc
      _ ≤ H * (k + 1) ^ 2 + A * (k + 1) ^ 2 := add_le_add (hcut i) le_rfl
      _ = _ := by ring
  have hin : (1 / k * (∫ w, scatterGaussianExp c w ∂g)) +
      (∑ i : h.sites, ∫ p, Real.exp ((k + 1) * h.height i) *
        (scatterAnchorPos p.1 * scatterGaussianExp (scatterHitCoeff h lam mu i) p.2)
          ∂volume.prod g) ≤ (1 + h.sites.card : ℝ) * E := by
    have he : (∑ _i : h.sites, E) = (h.sites.card : ℝ) * E := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [add_mul, one_mul, ← he]
    exact add_le_add hfirst (Finset.sum_le_sum fun i _ => hrest i)
  refine (mul_le_mul_of_nonneg_left hin (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  have hq := mul_le_mul_of_nonneg_left (scatterAnchorRate_contour_sq_le a b) (add_nonneg hH hA)
  dsimp only [A, H] at hq
  linarith only [hshift, hq]

end KPZDirectedLandscape.KPZFixedPoint
