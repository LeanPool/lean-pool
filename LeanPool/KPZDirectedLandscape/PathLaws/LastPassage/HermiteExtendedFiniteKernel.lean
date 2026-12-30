/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteGaussianTransition
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteChamberHistoryDensity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteEdgeCircle
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Hermite extended finite kernel -/

@[expose] public section

open MeasureTheory Polynomial ProbabilityTheory
open scoped NNReal

namespace PathLaws

/-- The Gaussian transition conjugated by the stationary density; see
`gaussian_transition_detailed_balance`. -/
noncomputable def symmetricGaussianTransition (r x y : ℝ) (hr : r ^ 2 < 1) : ℝ :=
  Real.exp ((y ^ 2 - x ^ 2) / 4) *
    gaussianPDFReal (r * x) ⟨1 - r ^ 2, sub_nonneg.mpr hr.le⟩ y

/-- The symmetric transition factorization, by `gaussianPDFReal_def`. -/
theorem symmetricGaussianTransition_apply (r x y : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) :
    symmetricGaussianTransition r x y (by nlinarith) =
      (Real.sqrt (2 * Real.pi * (1 - r ^ 2)))⁻¹ *
        Real.exp (-(1 + r) / (8 * (1 - r)) * (x - y) ^ 2 -
          (1 - r) / (8 * (1 + r)) * (x + y) ^ 2) := by
  -- Complete the Gaussian square in the two spatial variables.
  have hsub : 1 - r ≠ 0 := ne_of_gt (sub_pos.mpr hr₁)
  have hadd : 1 + r ≠ 0 := by positivity
  have hsq : 1 - r ^ 2 ≠ 0 := by nlinarith
  have h : (y ^ 2 - x ^ 2) / 4 - (y - r * x) ^ 2 / (2 * (1 - r ^ 2)) =
      -(1 + r) / (8 * (1 - r)) * (x - y) ^ 2 -
        (1 - r) / (8 * (1 + r)) * (x + y) ^ 2 := by
    field_simp
    ring
  -- Combine the conjugating exponential with the transition density.
  unfold symmetricGaussianTransition
  change Real.exp ((y ^ 2 - x ^ 2) / 4) *
    ((Real.sqrt (2 * Real.pi * (1 - r ^ 2)))⁻¹ *
      Real.exp (-(y - r * x) ^ 2 / (2 * (1 - r ^ 2)))) = _
  rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  change (Real.sqrt (2 * Real.pi * (1 - r ^ 2)))⁻¹ * Real.exp _ = _
  congr 2
  rw [← h]
  ring

/-- The edge exponent expansion for `symmetricGaussianTransition_apply`. -/
theorem gaussian_edge_compensated_exponent (h d k u v : ℝ) (hh : 0 < h) (hk : 0 < k) :
    let x := Real.sqrt h * (2 / h ^ 2 + u)
    let y := Real.sqrt h * (2 / h ^ 2 + v)
    d / h ^ 2 - (x - y) ^ 2 / (8 * k) - k * (x + y) ^ 2 / 8 =
      - (h / k) * (u - v) ^ 2 / 8 -
        (k / h) * (u + v) - k * h * (u + v) ^ 2 / 8 -
        2 * ((k - d * h / 2) / h ^ 3) := by
  -- Substitute the edge coordinates and expand the quadratic terms.
  intro x y
  have hx : x - y = Real.sqrt h * (u - v) := by dsimp [x,y]; ring
  have hy : x + y = Real.sqrt h * (4 / h ^ 2 + (u + v)) := by dsimp [x,y]; ring
  rw [hx, hy, mul_pow, mul_pow, Real.sq_sqrt hh.le]
  field_simp
  ring


/-- The occupied finite-rank term of the extended Hermite kernel, in the
normalization of `hermiteMode` (Adler–van Moerbeke §7.1). -/
noncomputable def hermiteOccupied (N : ℕ) (d x y : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, Real.exp (-(m : ℝ) * d) * hermiteMode m x * hermiteMode m y

/-- The finite-rank extended Hermite kernel, with the Gaussian transition
subtracted at strictly positive clock separation (Adler–van Moerbeke §7.1). -/
noncomputable def hermiteExtendedFiniteKernel (N : ℕ) (d x y : ℝ) : ℝ :=
  if hd : 0 < d then
    hermiteOccupied N d x y - symmetricGaussianTransition (Real.exp (-d)) x y
      (by have h : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
          have hp := Real.exp_pos (-d)
          nlinarith)
  else hermiteOccupied N d x y

/-- The positive-clock branch of `hermiteExtendedFiniteKernel`. -/
theorem hermiteExtendedFiniteKernel_pos (N : ℕ) (d x y : ℝ) (hd : 0 < d) :
    hermiteExtendedFiniteKernel N d x y =
      hermiteOccupied N d x y - symmetricGaussianTransition (Real.exp (-d)) x y
        (by have h : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
            have hp := Real.exp_pos (-d)
            nlinarith) := by
  -- Select the positive-clock branch.
  simp only [hermiteExtendedFiniteKernel, dite_eq_left hd]

/-- The nonpositive-clock branch of `hermiteExtendedFiniteKernel`. -/
theorem hermiteExtendedFiniteKernel_nonpos (N : ℕ) (d x y : ℝ) (hd : d ≤ 0) :
    hermiteExtendedFiniteKernel N d x y = hermiteOccupied N d x y := by
  -- Select the occupied branch.
  simp only [hermiteExtendedFiniteKernel, dite_eq_right (not_lt.mpr hd)]

/-- At fixed clock separation, the occupied term is continuous in both spatial
coordinates, by the definition of `hermiteMode`. -/
theorem continuous_hermiteOccupied (N : ℕ) (d : ℝ) :
    Continuous (fun p : ℝ × ℝ => hermiteOccupied N d p.1 p.2) := by
  -- Each summand is a product of continuous Hermite modes.
  unfold hermiteOccupied hermiteMode gaussianPDFReal
  fun_prop

/-- At fixed clock separation, `hermiteExtendedFiniteKernel` is continuous in
both spatial coordinates. -/
theorem continuous_hermiteExtendedFiniteKernel (N : ℕ) (d : ℝ) :
    Continuous (fun p : ℝ × ℝ => hermiteExtendedFiniteKernel N d p.1 p.2) := by
  -- The clock branch is fixed, and the Gaussian density is continuous.
  by_cases hd : 0 < d
  · simp only [hermiteExtendedFiniteKernel_pos N d _ _ hd]
    apply (continuous_hermiteOccupied N d).sub
    unfold symmetricGaussianTransition gaussianPDFReal
    fun_prop
  · simp only [hermiteExtendedFiniteKernel_nonpos N d _ _ (le_of_not_gt hd)]
    exact continuous_hermiteOccupied N d

/-- The normalized Brownian correlation is the exponential of minus the
clock difference, by `brownian_normalized_correlation_clock`. -/
theorem normalizedBrownian_clock (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    Real.sqrt (s / t) = Real.exp (-(Real.log t - Real.log s) / 2) := by
  -- Apply the accepted clock identity at positive nonnegative-real times.
  have h := brownian_normalized_correlation_clock
    (a := ⟨s, hs.le⟩) (b := ⟨t, ht.le⟩) (by exact hs) (by exact ht)
  change Real.sqrt s / Real.sqrt t =
    Real.exp (-(Real.log t / 2 - Real.log s / 2)) at h
  -- Rewrite the square-root quotient and combine the half-log terms.
  rw [Real.sqrt_div hs.le]
  convert h using 1; congr 1; ring

/-- By `ProbabilityTheory.gaussianPDFReal_def`, conjugating the square-root
stationary Gaussian density at `y` by `exp ((y ^ 2 - x ^ 2) / 4)` transforms
it into the square-root density at `x`. -/
theorem stationary_sqrt_conjugation (x y : ℝ) :
    Real.exp ((y ^ 2 - x ^ 2) / 4) * Real.sqrt (gaussianPDFReal 0 1 y) =
      Real.sqrt (gaussianPDFReal 0 1 x) := by
  -- Expand the strictly positive stationary Gaussian density and its square root.
  have h (z : ℝ) : Real.sqrt (gaussianPDFReal 0 1 z) =
      (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ * Real.exp (-(z ^ 2 / 4)) := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, ← Real.exp_half]
    congr 1
    ring_nf
  rw [h x, h y]
  rw [show Real.exp ((y ^ 2 - x ^ 2) / 4) *
      ((Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ * Real.exp (-(y ^ 2 / 4))) =
      (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ *
        (Real.exp ((y ^ 2 - x ^ 2) / 4) * Real.exp (-(y ^ 2 / 4))) by ring,
    ← Real.exp_add]
  -- The conjugating exponent cancels the `y` contribution and leaves `x`'s.
  congr 2
  ring

/-- The symmetric Gaussian transition acts on the normalized Hermite modes,
with an absolutely integrable scalar convolution, by
`integral_hermite_gaussian_transition` (Adler–van Moerbeke §7.1). -/
theorem integral_symmetricGaussianTransition_hermiteMode
    (r x : ℝ) (hr : r ^ 2 < 1) (n : ℕ) :
    Integrable (fun y : ℝ => symmetricGaussianTransition r x y hr * hermiteMode n y) ∧
    (∫ y : ℝ, symmetricGaussianTransition r x y hr * hermiteMode n y) =
      r ^ n * hermiteMode n x := by
  -- Transfer the accepted polynomial integrability through the Gaussian density.
  let v : ℝ≥0 := ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩
  have hv : v ≠ 0 := by
    intro h
    have hh := congrArg (fun z : ℝ≥0 => (z : ℝ)) h
    change 1 - r ^ 2 = 0 at hh
    linarith
  have heig := integral_hermite_gaussian_transition r x hr.le n
  have hint : Integrable (fun y : ℝ => gaussianPDFReal (r * x) v y *
      aeval y (hermite n)) := by
    have h := heig.1
    rw [gaussianReal_of_var_ne_zero _ hv,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
    simpa only [toReal_gaussianPDF, smul_eq_mul] using h
  -- Cancel the positive stationary square-root factors pointwise.
  let c : ℝ := Real.sqrt (gaussianPDFReal 0 1 x) / Real.sqrt (n.factorial : ℝ)
  have hpoint (y : ℝ) : symmetricGaussianTransition r x y hr * hermiteMode n y =
      c * (gaussianPDFReal (r * x) v y * aeval y (hermite n)) := by
    dsimp [symmetricGaussianTransition, hermiteMode, c, v]
    rw [show Real.exp ((y ^ 2 - x ^ 2) / 4) *
        gaussianPDFReal (r * x) ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩ y *
          (aeval y (hermite n) * Real.sqrt (gaussianPDFReal 0 1 y) /
            Real.sqrt (n.factorial : ℝ)) =
        (Real.exp ((y ^ 2 - x ^ 2) / 4) * Real.sqrt (gaussianPDFReal 0 1 y)) /
          Real.sqrt (n.factorial : ℝ) *
          (gaussianPDFReal (r * x) ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩ y *
            aeval y (hermite n)) by ring]
    rw [stationary_sqrt_conjugation]
  simp_rw [hpoint]
  refine ⟨hint.const_mul c, ?_⟩
  -- Apply the polynomial eigenvalue and restore the normalized mode.
  rw [integral_const_mul]
  have hval := integral_gaussianReal_eq_integral_smul (μ := r * x)
    (f := fun y : ℝ => aeval y (hermite n)) hv
  simp only [smul_eq_mul] at hval
  rw [← hval, heig.2]
  dsimp [c, hermiteMode]
  ring

/-- Positive Brownian clock separation gives the eigenvalue `exp (-n * d)`
for the actual Hermite mode, by `integral_symmetricGaussianTransition_hermiteMode`. -/
theorem integral_symmetricGaussianTransition_hermiteMode_clock
    (d x : ℝ) (hd : 0 < d) (n : ℕ) :
    Integrable (fun y : ℝ => symmetricGaussianTransition (Real.exp (-d)) x y
      (by have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
          have hp := Real.exp_pos (-d)
          nlinarith) * hermiteMode n y) ∧
    (∫ y : ℝ, symmetricGaussianTransition (Real.exp (-d)) x y
      (by have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
          have hp := Real.exp_pos (-d)
          nlinarith) * hermiteMode n y) =
      Real.exp (-(n : ℝ) * d) * hermiteMode n x := by
  -- Positive clock increments make the correlation strictly smaller than one.
  have hlt : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  have hp := Real.exp_pos (-d)
  have hr : Real.exp (-d) ^ 2 < 1 := by nlinarith
  have h := integral_symmetricGaussianTransition_hermiteMode (Real.exp (-d)) x hr n
  -- Rewrite the power of the correlation as the exponential clock factor.
  have hexp : Real.exp (-d) ^ n = Real.exp (-(n : ℝ) * d) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  simpa only [hexp] using h

/-- An affine image of one Gaussian plus an independent Gaussian has the
combined Gaussian law, by `gaussianReal_map_const_mul` and
`gaussianReal_add_gaussianReal_of_indepFun`. -/
theorem gaussianReal_affine_mixture (u s : ℝ) (a b : ℝ≥0) :
    ((gaussianReal u a).prod (gaussianReal 0 b)).map
        (fun p : ℝ × ℝ => s * p.1 + p.2) =
      gaussianReal (s * u) (b + ⟨s ^ 2, sq_nonneg s⟩ * a) := by
  -- Scale the first coordinate and retain the independent second coordinate.
  have hi := indepFun_prod (μ := gaussianReal u a) (ν := gaussianReal 0 b)
    (X := fun x : ℝ => s * x) (Y := id) (by fun_prop) measurable_id
  have hx : HasLaw (fun p : ℝ × ℝ => s * p.1)
      (gaussianReal (s * u) (⟨s ^ 2, sq_nonneg s⟩ * a))
      ((gaussianReal u a).prod (gaussianReal 0 b)) := by
    have h := (measurePreserving_fst (μ := gaussianReal u a)
      (ν := gaussianReal 0 b)).hasLaw
    exact gaussianReal_const_mul h s
  have hy : HasLaw (fun p : ℝ × ℝ => p.2) (gaussianReal 0 b)
      ((gaussianReal u a).prod (gaussianReal 0 b)) :=
    (measurePreserving_snd (μ := gaussianReal u a) (ν := gaussianReal 0 b)).hasLaw
  -- Add the independent Gaussian coordinates.
  have h := gaussianReal_add_gaussianReal_of_indepFun hi hx hy
  have hf : (fun p : ℝ × ℝ => s * p.1) + (fun p : ℝ × ℝ => id p.2) =
      (fun p => s * p.1 + p.2) := by
    funext p
    rfl
  rw [hf] at h
  simpa only [add_zero, add_comm (⟨s ^ 2, sq_nonneg s⟩ * a) b] using h

/-- Compose two positive-variance affine Gaussian transitions with
absolute integrability of the product of the two actual densities, using
`gaussianReal_affine_mixture`. -/
theorem gaussianPDFReal_affine_convolution (u z s : ℝ) (a b : ℝ≥0)
    (ha : 0 < a) (hb : 0 < b) :
    let c : ℝ≥0 := b + ⟨s^2, sq_nonneg s⟩ * a
    Integrable (fun y => gaussianPDFReal u a y * gaussianPDFReal (s * y) b z) ∧
    (∫ y, gaussianPDFReal u a y * gaussianPDFReal (s * y) b z) =
      gaussianPDFReal (s * u) c z := by
  intro c
  let K : ℝ → ℝ → ℝ := fun z y => gaussianPDFReal u a y * gaussianPDFReal (s * y) b z
  let F : ℝ → ℝ := fun z => ∫ y, K z y
  let B : ℝ := (Real.sqrt (2 * Real.pi * (b : ℝ)))⁻¹
  have hK (z y : ℝ) : 0 ≤ K z y := mul_nonneg
    (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  -- Dominate every middle-variable integrand by the first density times a constant.
  have hmeas (z : ℝ) : AEStronglyMeasurable (K z) volume := by
    apply Continuous.aestronglyMeasurable
    unfold K gaussianPDFReal
    fun_prop
  have hbound (z : ℝ) : ∀ᵐ y : ℝ ∂volume, ‖K z y‖ ≤ gaussianPDFReal u a y * B := by
    filter_upwards with y
    rw [Real.norm_of_nonneg (hK z y)]
    apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg _ _ _)
    rw [gaussianPDFReal_def]
    apply mul_le_of_le_one_right (by positivity)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by
      positivity))
  have hdom : Integrable (fun y => gaussianPDFReal u a y * B) :=
    (integrable_gaussianPDFReal _ _).mul_const _
  have hint (z : ℝ) : Integrable (K z) := hdom.mono' (hmeas z) (hbound z)
  have hF : Continuous F :=
    continuous_of_dominated hmeas hbound hdom (ae_of_all _ fun y => by
      unfold K gaussianPDFReal
      fun_prop)
  -- Test the affine mixture law and translate the second Gaussian inside the integral.
  have hc : 0 < c := by dsimp [c]; positivity
  have hmeasure : gaussianReal (s * u) c = volume.withDensity (fun z => ENNReal.ofReal (F z)) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [← gaussianReal_affine_mixture u s a b,
      lintegral_map hf (by fun_prop : Measurable fun p : ℝ × ℝ => s * p.1 + p.2),
      lintegral_prod (fun p : ℝ × ℝ => f (s * p.1 + p.2)) (by fun_prop)]
    have htranslate (y : ℝ) :
        (∫⁻ w, f (s * y + w) ∂gaussianReal 0 b) =
          ∫⁻ w, f w ∂gaussianReal (s * y) b := by
      rw [← lintegral_map hf (by fun_prop : Measurable fun w => s * y + w),
        gaussianReal_map_const_add, zero_add]
    simp_rw [htranslate, gaussianReal_of_var_ne_zero _ hb.ne',
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf]
    -- Expand the first Gaussian density and swap the two Lebesgue integrations.
    have hinner : Measurable (fun y : ℝ => ∫⁻ w, gaussianPDF (s * y) b w * f w) := by
      apply Measurable.lintegral_prod_right
      unfold Function.uncurry gaussianPDF gaussianPDFReal
      fun_prop
    simp only [Pi.mul_apply]
    rw [gaussianReal_of_var_ne_zero _ ha.ne',
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hinner,
      lintegral_withDensity_eq_lintegral_mul _ (hF.measurable.ennreal_ofReal) hf]
    change (∫⁻ y, gaussianPDF u a y * ∫⁻ w, gaussianPDF (s * y) b w * f w) =
      ∫⁻ w, ENNReal.ofReal (F w) * f w
    have hfactor (y : ℝ) :
        gaussianPDF u a y * (∫⁻ w, gaussianPDF (s * y) b w * f w) =
          ∫⁻ w, gaussianPDF u a y * (gaussianPDF (s * y) b w * f w) :=
      (lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul hf)).symm
    simp_rw [hfactor]
    rw [lintegral_lintegral_swap (f := fun y w => gaussianPDF u a y *
      (gaussianPDF (s * y) b w * f w)) (μ := volume) (ν := volume) (by
        apply Measurable.aemeasurable
        unfold Function.uncurry gaussianPDF gaussianPDFReal
        fun_prop)]
    apply lintegral_congr
    intro w
    simp_rw [← mul_assoc, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    rw [lintegral_mul_const'' _ (hmeas w).aemeasurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal (hint w) (ae_of_all _ (hK w))]
  -- Uniqueness of densities gives equality almost everywhere, and continuity gives it everywhere.
  rw [gaussianReal_of_var_ne_zero _ hc.ne'] at hmeasure
  have hae := (withDensity_eq_iff_of_sigmaFinite (measurable_gaussianPDF _ _).aemeasurable
    hF.measurable.ennreal_ofReal.aemeasurable).mp hmeasure
  have hreal : gaussianPDFReal (s * u) c =ᵐ[volume] F := by
    filter_upwards [hae] with w hw
    exact (toReal_gaussianPDF w).symm.trans
      ((congrArg ENNReal.toReal hw).trans (ENNReal.toReal_ofReal (integral_nonneg (hK w))))
  have hcont : Continuous (gaussianPDFReal (s * u) c) := by
    unfold gaussianPDFReal
    fun_prop
  exact ⟨hint z, (congrFun (Measure.eq_of_ae_eq hreal hcont hF) z).symm⟩


/-- The symmetric Gaussian propagator composes, because its two conjugations
cancel the intermediate spatial variable before Gaussian convolution, by
`gaussianPDFReal_affine_convolution`. -/
theorem symmetricGaussianTransition_comp (r s x z : ℝ) (hr : r ^ 2 < 1) (hs : s ^ 2 < 1) :
    let hrs : (r*s)^2 < 1 := by
      rw [mul_pow]
      nlinarith [sq_nonneg r, sq_nonneg s, mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hs.le)]
    Integrable (fun y => symmetricGaussianTransition r x y hr *
      symmetricGaussianTransition s y z hs) ∧
    (∫ y, symmetricGaussianTransition r x y hr * symmetricGaussianTransition s y z hs) =
      symmetricGaussianTransition (r*s) x z hrs := by
  -- The Gaussian variances combine to the variance for the product correlation.
  intro hrs
  let a : ℝ≥0 := ⟨1-r^2, sub_nonneg.mpr hr.le⟩
  let b : ℝ≥0 := ⟨1-s^2, sub_nonneg.mpr hs.le⟩
  let c : ℝ≥0 := ⟨1-(r*s)^2, sub_nonneg.mpr hrs.le⟩
  have ha : 0 < a := by exact sub_pos.mpr hr
  have hb : 0 < b := by exact sub_pos.mpr hs
  have hc : b + ⟨s^2, sq_nonneg s⟩ * a = c := by
    apply NNReal.eq
    change (1-s^2) + s^2*(1-r^2) = 1-(r*s)^2
    ring
  have hconv := gaussianPDFReal_affine_convolution (r*x) z s a b ha hb
  dsimp only at hconv
  rw [hc, show s*(r*x) = (r*s)*x by ring] at hconv
  -- Cancel the conjugating factors at the intermediate point.
  have hprod : (fun y => symmetricGaussianTransition r x y hr *
      symmetricGaussianTransition s y z hs) =
    (fun y => Real.exp ((z^2-x^2)/4) * (gaussianPDFReal (r*x) a y *
      gaussianPDFReal (s*y) b z)) := by
    funext y
    unfold symmetricGaussianTransition
    change (Real.exp ((y^2-x^2)/4) * gaussianPDFReal (r*x) a y) *
      (Real.exp ((z^2-y^2)/4) * gaussianPDFReal (s*y) b z) = _
    rw [show (z^2-x^2)/4 = (y^2-x^2)/4 + (z^2-y^2)/4 by ring, Real.exp_add]
    ring
  -- Transfer integrability and the value of the Gaussian convolution.
  rw [hprod]
  refine ⟨hconv.1.const_mul _, ?_⟩
  rw [integral_const_mul, hconv.2]
  rfl


/-- The symmetric Gaussian transition composes over positive clock increments,
with absolute integrability, by `symmetricGaussianTransition_comp`. -/
theorem symmetricGaussianTransition_clock_comp (d e x z : ℝ) (hd : 0 < d) (he : 0 < e) :
    let hr : Real.exp (-d) ^ 2 < 1 := by
      have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
      have hp := Real.exp_pos (-d)
      nlinarith
    let hs : Real.exp (-e) ^ 2 < 1 := by
      have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos he)
      have hp := Real.exp_pos (-e)
      nlinarith
    let hde : Real.exp (-(d + e)) ^ 2 < 1 := by
      have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (add_pos hd he))
      have hp := Real.exp_pos (-(d + e))
      nlinarith
    Integrable (fun y : ℝ => symmetricGaussianTransition (Real.exp (-d)) x y hr *
      symmetricGaussianTransition (Real.exp (-e)) y z hs) ∧
    (∫ y : ℝ, symmetricGaussianTransition (Real.exp (-d)) x y hr *
      symmetricGaussianTransition (Real.exp (-e)) y z hs) =
      symmetricGaussianTransition (Real.exp (-(d + e))) x z hde := by
  -- Each positive increment gives a correlation strictly between zero and one.
  intro hr hs hde
  have hdr : Real.exp (-d) ^ 2 < 1 := by
    have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
    have hp := Real.exp_pos (-d)
    nlinarith
  have her : Real.exp (-e) ^ 2 < 1 := by
    have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos he)
    have hp := Real.exp_pos (-e)
    nlinarith
  -- Products of correlations add their clock increments.
  have h := symmetricGaussianTransition_comp (Real.exp (-d)) (Real.exp (-e)) x z hdr her
  have hc : Real.exp (-d) * Real.exp (-e) = Real.exp (-(d + e)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simpa only [hc] using h

/-- With clock separation `d = tⱼ - tᵢ`, the gauge factor in
Adler–van Moerbeke (7.1) changes the occupied mode coefficient to the
paper's `N - m` indexing. -/
theorem hermite_clock_gauge (N m : ℕ) (tᵢ tⱼ : ℝ) :
    Real.exp ((N : ℝ) * (tⱼ - tᵢ)) *
        Real.exp (-(m : ℝ) * (tⱼ - tᵢ)) =
      Real.exp (-((N : ℝ) - (m : ℝ)) * (tᵢ - tⱼ)) := by
  -- Combine the two exponentials and reverse the time difference.
  rw [← Real.exp_add]
  congr 1
  ring

/-- Gauge the occupied sum in Adler–van Moerbeke (7.1), with
`d = tⱼ - tᵢ`. -/
theorem hermiteOccupied_clock_gauge (N : ℕ) (tᵢ tⱼ x y : ℝ) :
    Real.exp ((N : ℝ) * (tⱼ - tᵢ)) * hermiteOccupied N (tⱼ - tᵢ) x y =
      ∑ m ∈ Finset.range N,
        Real.exp (-((N : ℝ) - (m : ℝ)) * (tᵢ - tⱼ)) *
          hermiteMode m x * hermiteMode m y := by
  -- Distribute the gauge and change the coefficient of each occupied mode.
  unfold hermiteOccupied
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← mul_assoc, ← mul_assoc, hermite_clock_gauge]

/-- Physicists' Hermite polynomial in Rodrigues' convention. -/
noncomputable def physicistsHermite (n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ)^n * iteratedDeriv n (fun y => Real.exp (-y^2)) x * Real.exp (x^2)

/-- Scaling Rodrigues' formula by the square root of two converts the
probabilists' polynomial into the physicists' polynomial in Adler–van Moerbeke (7.2),
using Mathlib's `hermite_eq_deriv_gaussian'`. -/
theorem physicistsHermite_eq_scaled (n : ℕ) (x : ℝ) :
    physicistsHermite n x = (Real.sqrt 2)^n * aeval (Real.sqrt 2 * x) (hermite n) := by
  -- Scale the Gaussian argument in Rodrigues’ formula.
  let f : ℝ → ℝ := fun y => Real.exp (-(y^2/2))
  have hs : (Real.sqrt 2)^2 = 2 := by norm_num
  have hpoint (y : ℝ) : (Real.sqrt 2 * y)^2 / 2 = y^2 := by rw [mul_pow, hs]; ring
  have hfun : (fun y : ℝ => Real.exp (-y^2)) = fun y => f (Real.sqrt 2 * y) := by
    funext y
    simp only [f, hpoint]
  have hf : ContDiff ℝ n f := by unfold f; fun_prop
  -- Apply the derivative scaling and the probabilists’ Rodrigues identity.
  unfold physicistsHermite
  rw [hfun, iteratedDeriv_comp_const_mul hf, iteratedDeriv_eq_iterate,
    hermite_eq_deriv_gaussian']
  dsimp only [f]
  rw [hpoint]
  ring

/-- The spatial mode of Adler–van Moerbeke (7.2). Its Gaussian weight is
the physicists' convention `exp(-x²/2)`. -/
noncomputable def physicistsHermiteMode (n : ℕ) (x : ℝ) : ℝ :=
  physicistsHermite n x * Real.exp (-(x^2/2)) /
    ((Real.sqrt 2)^n * Real.sqrt (n.factorial : ℝ) * Real.sqrt (Real.sqrt Real.pi))

/-- In the unit-variance spatial coordinate, the normalized mode (7.2)
is multiplied by the fourth root of two when its argument is scaled down
by the square root of two. -/
theorem physicistsHermiteMode_eq_scaled (n : ℕ) (x : ℝ) :
    physicistsHermiteMode n x =
      Real.sqrt (Real.sqrt 2) * hermiteMode n (Real.sqrt 2 * x) := by
  -- Scale the Gaussian exponent and split the nested normalization root.
  have hs : (Real.sqrt 2)^2 = 2 := by norm_num
  have hpoint : (Real.sqrt 2 * x)^2 / 4 = x^2 / 2 := by rw [mul_pow, hs]; ring
  have hroot : Real.sqrt (Real.sqrt (2 * Real.pi)) =
      Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt Real.pi) := by
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_mul (Real.sqrt_nonneg 2)]
  rw [physicistsHermiteMode, physicistsHermite_eq_scaled, hermiteMode_normalization, hpoint, hroot]
  -- Cancel the common, strictly positive normalization factors.
  have h₂ : Real.sqrt (Real.sqrt 2) ≠ 0 := by positivity
  have hπ : Real.sqrt (Real.sqrt Real.pi) ≠ 0 := by positivity
  have hn : Real.sqrt (n.factorial : ℝ) ≠ 0 := by positivity
  have hr : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

/-- Adler–van Moerbeke (7.1)–(7.2): the gauged occupied kernel in physical
coordinates uses two physicists' modes, with the common spatial Jacobian `√2`. -/
theorem hermiteOccupied_physicists (N : ℕ) (tᵢ tⱼ x y : ℝ) :
    Real.sqrt 2 * (Real.exp ((N : ℝ) * (tⱼ - tᵢ)) *
      hermiteOccupied N (tⱼ - tᵢ) (Real.sqrt 2 * x) (Real.sqrt 2 * y)) =
    ∑ m ∈ Finset.range N,
      Real.exp (-((N : ℝ) - (m : ℝ)) * (tᵢ - tⱼ)) *
        physicistsHermiteMode m x * physicistsHermiteMode m y := by
  -- Apply the time gauge and distribute the spatial Jacobian through the sum.
  rw [hermiteOccupied_clock_gauge, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  -- Each mode contributes one square root of the Jacobian.
  rw [physicistsHermiteMode_eq_scaled, physicistsHermiteMode_eq_scaled]
  have h : Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt 2) = Real.sqrt 2 :=
    Real.mul_self_sqrt (Real.sqrt_nonneg 2)
  nth_rewrite 1 [← h]
  ring

end PathLaws
