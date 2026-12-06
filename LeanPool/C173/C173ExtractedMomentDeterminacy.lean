/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173GibbsSmallBall
public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Moment determinacy of C173's extracted scalar

The quartic Gibbs potential absorbs each real exponential tilt by the shifted
quadratic in Eq. (10). Equality of all its moments then implies equality of the
analytic moment-generating functions and hence equality of the scalar laws.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace C173.SmallBall

private theorem continuous_extractedQuadratic {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    Continuous (fun x => c + diagonalQuadratic a x) := by
  unfold diagonalQuadratic
  fun_prop

private theorem diagonalQuadratic_nonneg {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (x : Fin n → ℝ) : 0 ≤ diagonalQuadratic a x := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)

private theorem diagonalQuadratic_le_radiusSq {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (x : Fin n → ℝ) :
    diagonalQuadratic a x ≤ (∑ i, a i) * C173.radiusSq x := by
  unfold diagonalQuadratic
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ha i)
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

/-- Every real exponential tilt of a shifted diagonal quadratic is integrable under the
normalized Gibbs measure. This includes the exact Eq. (10) shift and coefficients. -/
theorem integrable_exp_shiftedQuadratic {n : ℕ} (g h a : Fin n → ℝ)
    (K : Fin n → Fin n → ℝ) (hg : ∀ i, 0 < g i) (ha : ∀ i, 0 ≤ a i)
    {T : ℝ} (hT : 0 < T) (c t : ℝ) :
    Integrable (fun x => Real.exp (t * (c + diagonalQuadratic a x)))
      (C173.gibbsMeasure g h K T) := by
  let D := |t| * ∑ i, a i
  let Z := C173.gibbsNormalizer g h K T
  have hZ : 0 < Z := C173.gibbsNormalizer_pos g h K hg hT
  obtain ⟨C, hC⟩ := C173.gibbsWeight_le_gaussian g h K hg hT (D + 1)
  have hρ : Continuous (fun x => C173.gibbsWeight g h K T x / Z) :=
    (C173.continuous_gibbsWeight g h K T).div_const Z
  have hρ0 (x : Fin n → ℝ) : 0 ≤ C173.gibbsWeight g h K T x / Z :=
    div_nonneg (Real.exp_pos _).le hZ.le
  have hgDominates : Integrable (fun x : Fin n → ℝ => Real.exp (-1 * C173.radiusSq x)) := by
    rw [volume_pi]
    simpa only [C173.radiusSq, Finset.mul_sum, Real.exp_sum] using
      (Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
        (fun _ => integrable_exp_neg_mul_sq zero_lt_one))
  have hbound (x : Fin n → ℝ) :
      t * (c + diagonalQuadratic a x) ≤ t * c + D * C173.radiusSq x := by
    have ht : t * diagonalQuadratic a x ≤ |t| * diagonalQuadratic a x :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (diagonalQuadratic_nonneg ha x)
    have hq := mul_le_mul_of_nonneg_left (diagonalQuadratic_le_radiusSq ha x) (abs_nonneg t)
    unfold D
    rw [mul_add, mul_assoc]
    linarith only [ht, hq]
  change Integrable _ (volume.withDensity
    (fun x => ENNReal.ofReal (C173.gibbsWeight g h K T x / Z)))
  rw [integrable_withDensity_iff_integrable_smul' hρ.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply (hgDominates.const_mul (Real.exp (C / T) / Z * Real.exp (t * c))).mono'
  · simp_rw [ENNReal.toReal_ofReal (hρ0 _), smul_eq_mul]
    have hTilt : Continuous (fun x => Real.exp (t * (c + diagonalQuadratic a x))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_extractedQuadratic a c))
    exact (hρ.mul hTilt).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [ENNReal.toReal_ofReal (hρ0 x), smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hρ0 x) (Real.exp_pos _).le)]
    have hCancel : Real.exp (-(D + 1) * C173.radiusSq x) *
        Real.exp (D * C173.radiusSq x) = Real.exp (-1 * C173.radiusSq x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ (Real.exp (C / T) * Real.exp (-(D + 1) * C173.radiusSq x) / Z) *
          Real.exp (t * c + D * C173.radiusSq x) :=
        mul_le_mul (div_le_div_of_nonneg_right (hC x) hZ.le)
          (Real.exp_le_exp.mpr (hbound x)) (Real.exp_pos _).le (by positivity)
      _ = (Real.exp (C / T) / Z * Real.exp (t * c)) *
          (Real.exp (-(D + 1) * C173.radiusSq x) * Real.exp (D * C173.radiusSq x)) := by
        rw [Real.exp_add]
        ring
      _ = _ := by rw [hCancel]

private theorem map_eq_of_exponentialMoments {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hExpX : ∀ t : ℝ, Integrable (fun x => Real.exp (t * X x)) μ)
    (hExpY : ∀ t : ℝ, Integrable (fun y => Real.exp (t * Y y)) ν)
    (hMom : ∀ k : ℕ, (∫ x, X x ^ k ∂μ) = ∫ y, Y y ^ k ∂ν) :
    μ.map X = ν.map Y := by
  have hSetX : integrableExpSet X μ = univ := eq_univ_of_forall hExpX
  have hSetY : integrableExpSet Y ν = univ := eq_univ_of_forall hExpY
  have hAnalX : AnalyticOnNhd ℝ (mgf X μ) univ := by
    simpa only [hSetX, interior_univ] using (analyticOnNhd_mgf (X := X) (μ := μ))
  have hAnalY : AnalyticOnNhd ℝ (mgf Y ν) univ := by
    simpa only [hSetY, interior_univ] using (analyticOnNhd_mgf (X := Y) (μ := ν))
  have hZeroX : 0 ∈ interior (integrableExpSet X μ) := by simp [hSetX]
  have hZeroY : 0 ∈ interior (integrableExpSet Y ν) := by simp [hSetY]
  have hDeriv (k : ℕ) : iteratedDeriv k (mgf X μ) 0 = iteratedDeriv k (mgf Y ν) 0 := by
    rw [iteratedDeriv_mgf_zero hZeroX, iteratedDeriv_mgf_zero hZeroY]
    exact hMom k
  have hCoeffs : (fun k : ℕ => iteratedDeriv k (mgf X μ) 0 / k.factorial) =
      (fun k : ℕ => iteratedDeriv k (mgf Y ν) 0 / k.factorial) := by
    funext k
    rw [hDeriv k]
  have hpX := (hAnalX 0 (mem_univ 0)).hasFPowerSeriesAt
  have hpY := (hAnalY 0 (mem_univ 0)).hasFPowerSeriesAt
  rw [hCoeffs] at hpX
  have hNear : mgf X μ =ᶠ[𝓝 0] mgf Y ν := by
    filter_upwards [hpX.eventually_hasSum, hpY.eventually_hasSum] with t htX htY
    simpa only [zero_add] using htX.unique htY
  have hMGF := hAnalX.eq_of_eventuallyEq hAnalY hNear
  apply Measure.ext_of_complexMGF_eq hX.aemeasurable hY.aemeasurable
  funext z
  exact (eqOn_complexMGF_of_mgf hMGF) (by simp [hSetX])

/-- For the physical quadratic in Eq. (10), matching all Gibbs power moments implies
equality of the exact extracted laws. -/
theorem gibbsExtractedLaw_eq_of_moments {n m : ℕ}
    (g h : Fin n → ℝ) (g' h' : Fin m → ℝ)
    (K : Fin n → Fin n → ℝ) (K' : Fin m → Fin m → ℝ)
    (hg : ∀ i, 0 < g i) (hg' : ∀ i, 0 < g' i) {T T' : ℝ}
    (hT : 0 < T) (hT' : 0 < T')
    (hMom : ∀ k : ℕ,
      (∫ x, (extractedShift g K T + diagonalQuadratic (fun i => T ^ 3 * g i ^ 2) x) ^ k
        ∂C173.gibbsMeasure g h K T) =
      ∫ x, (extractedShift g' K' T' + diagonalQuadratic (fun i => T' ^ 3 * g' i ^ 2) x) ^ k
        ∂C173.gibbsMeasure g' h' K' T') :
    gibbsExtractedLaw g h K T = gibbsExtractedLaw g' h' K' T' := by
  let : IsProbabilityMeasure (C173.gibbsMeasure g h K T) :=
    C173.isProbabilityMeasure_gibbsMeasure g h K hg hT
  let : IsProbabilityMeasure (C173.gibbsMeasure g' h' K' T') :=
    C173.isProbabilityMeasure_gibbsMeasure g' h' K' hg' hT'
  exact map_eq_of_exponentialMoments
    (continuous_extractedQuadratic (fun i => T ^ 3 * g i ^ 2) _).measurable
    (continuous_extractedQuadratic (fun i => T' ^ 3 * g' i ^ 2) _).measurable
    (integrable_exp_shiftedQuadratic g h (fun i => T ^ 3 * g i ^ 2) K hg
      (fun i => mul_nonneg (pow_nonneg hT.le _) (sq_nonneg (g i))) hT (extractedShift g K T))
    (integrable_exp_shiftedQuadratic g' h' (fun i => T' ^ 3 * g' i ^ 2) K' hg'
      (fun i => mul_nonneg (pow_nonneg hT'.le _) (sq_nonneg (g' i))) hT' (extractedShift g' K' T'))
    hMom

end C173.SmallBall
