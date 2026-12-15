/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187FreeHeatDensity
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.Fourier.FourierTransform

/-!
# C187 Pass B: the multiplier of the physical free heat law

The centered configuration Gaussian gives the multiplier
`exp (-2 * π^2 * t * ‖ξ‖^2)` in Mathlib's Fourier convention.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal BigOperators RealInnerProductSpace FourierTransform

namespace C187.PassB

/-- The Euclidean configuration space indexed by the two scalar coordinate axes. -/
abbrev KatoEuclideanConfiguration (L : ℕ) := EuclideanSpace ℝ (Fin L ⊕ Fin L)

private def axesEquiv (L : ℕ) :=
  MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin L)

private def sumAxisEquiv (L : ℕ) :=
  MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin L ⊕ Fin L => ℝ)

/-- The Euclidean coordinates of the full labeled configuration. -/
noncomputable def katoEuclideanEquiv (L : ℕ) :
    KatoConfiguration L ≃ᵐ KatoEuclideanConfiguration L :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin L)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin L ⊕ Fin L => ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin L ⊕ Fin L → ℝ)))

theorem volume_preserving_katoEuclideanEquiv (L : ℕ) :
    MeasurePreserving (katoEuclideanEquiv L) := by
  exact (PiLp.volume_preserving_toLp (ι := Fin L ⊕ Fin L)).comp
    ((volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin L ⊕ Fin L => ℝ)).comp
      (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin L)))

private lemma configFreeLaw_zero_map_euclidean (L : ℕ) (s : ℝ≥0) :
    (configFreeLaw (0 : KatoConfiguration L) s).map (katoEuclideanEquiv L) =
      (Measure.pi (fun _ : Fin L ⊕ Fin L => gaussianReal 0 s)).map (toLp 2) := by
  let axes := (axisFreeLaw (0 : Fin L → ℝ) s).prod (axisFreeLaw (0 : Fin L → ℝ) s)
  have haxis : (configFreeLaw (0 : KatoConfiguration L) s).map (axesEquiv L) = axes := by
    change (axes.map (axesEquiv L).symm).map (axesEquiv L) = axes
    exact MeasurableEquiv.map_map_symm (axesEquiv L)
  have hsum : axes.map (sumAxisEquiv L).symm =
      Measure.pi (fun _ : Fin L ⊕ Fin L => gaussianReal 0 s) :=
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin L ⊕ Fin L =>
      gaussianReal 0 s)).map_eq
  change (configFreeLaw (0 : KatoConfiguration L) s).map
    (((MeasurableEquiv.toLp 2 (Fin L ⊕ Fin L → ℝ)) ∘ (sumAxisEquiv L).symm) ∘ axesEquiv L) = _
  rw [← Measure.map_map ((MeasurableEquiv.toLp 2 (Fin L ⊕ Fin L → ℝ)).measurable.comp
      (sumAxisEquiv L).symm.measurable) (axesEquiv L).measurable,
    haxis, ← Measure.map_map (MeasurableEquiv.toLp 2 (Fin L ⊕ Fin L → ℝ)).measurable
      (sumAxisEquiv L).symm.measurable, hsum]
  rfl

theorem charFun_configFreeLaw_zero {L : ℕ} (s : ℝ≥0) (ξ : KatoEuclideanConfiguration L) :
    charFun ((configFreeLaw (0 : KatoConfiguration L) s).map (katoEuclideanEquiv L)) ξ =
      Complex.exp (-(s : ℝ) * ‖ξ‖ ^ 2 / 2) := by
  rw [configFreeLaw_zero_map_euclidean, charFun_pi]
  simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    ← Complex.exp_sum]
  apply congrArg Complex.exp
  have hnorm : (∑ i : Fin L ⊕ Fin L, (Complex.ofReal (ξ i)) ^ 2) =
      (Complex.ofReal ‖ξ‖) ^ 2 := by
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum, hnorm]
  ring


theorem fourier_configFreeLaw_zero {L : ℕ} (s : ℝ≥0) (ξ : KatoEuclideanConfiguration L) :
    (∫ z, Complex.exp (↑(-2 * Real.pi * ⟪z, ξ⟫) * Complex.I)
      ∂(configFreeLaw (0 : KatoConfiguration L) s).map (katoEuclideanEquiv L)) =
      Complex.exp (Complex.ofReal (-2 * Real.pi ^ 2 * (s : ℝ) * ‖ξ‖ ^ 2)) := by
  have h := charFun_configFreeLaw_zero s ((-2 * Real.pi) • ξ)
  have hnorm : ‖(-2 * Real.pi : ℝ) • ξ‖ ^ 2 = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hexp :
      -Complex.ofReal (s : ℝ) * Complex.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) / 2 =
        Complex.ofReal (-2 * Real.pi ^ 2 * (s : ℝ) * ‖ξ‖ ^ 2) := by
    push_cast
    ring
  have hnormCast := congrArg Complex.ofReal hnorm
  simp only [Complex.ofReal_pow] at hnormCast
  rw [charFun, hnormCast, hexp] at h
  simpa only [real_inner_smul_right] using h

/-- The centered free heat density on Euclidean labeled coordinates. -/
noncomputable def centeredFreeDensity (L : ℕ) (s : ℝ) :
    KatoEuclideanConfiguration L → ℂ := fun z =>
  Complex.ofReal (configFreeDensity s (0 : KatoConfiguration L)
    ((katoEuclideanEquiv L).symm z)).toReal

private lemma centeredFreeDensity_apply {L : ℕ} (s : ℝ) (z : KatoEuclideanConfiguration L) :
    centeredFreeDensity L s z = Complex.ofReal
      (configFreeDensity s (0 : KatoConfiguration L) ((katoEuclideanEquiv L).symm z)).toReal :=
  rfl

theorem configFreeDensity_lt_top {L : ℕ} (s : ℝ) (a x : KatoConfiguration L) :
    configFreeDensity s a x < ∞ :=
  ENNReal.ofReal_lt_top

attribute [local irreducible] configFreeDensity centeredFreeDensity

private theorem integral_mul_centeredFreeDensity {L : ℕ} {s : ℝ} (hs : 0 < s)
    (f : KatoEuclideanConfiguration L → ℂ) :
    (∫ z : KatoEuclideanConfiguration L, f z * centeredFreeDensity L s z) =
      ∫ z : KatoEuclideanConfiguration L, f z
        ∂(configFreeLaw (0 : KatoConfiguration L) s.toNNReal).map (katoEuclideanEquiv L) := by
  let e := katoEuclideanEquiv L
  let μ : Measure (KatoConfiguration L) := volume
  let ν : Measure (KatoEuclideanConfiguration L) := volume
  let d := configFreeDensity s (0 : KatoConfiguration L)
  let g : KatoEuclideanConfiguration L → ℂ := fun z => f z * Complex.ofReal ((d (e.symm z)).toReal)
  have hparams : Measurable (fun x : KatoConfiguration L =>
      (s, (0 : KatoConfiguration L), x)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hd : Measurable d := (measurable_configFreeDensity L).comp hparams
  have hfin : ∀ᵐ x ∂μ, d x < ∞ :=
    ae_of_all _ (configFreeDensity_lt_top s (0 : KatoConfiguration L))
  have hg (x : KatoConfiguration L) : g (e x) = (d x).toReal • f (e x) := by
    simp only [g, MeasurableEquiv.symm_apply_apply, Complex.real_smul]
    exact mul_comm _ _
  have hden : configFreeLaw (0 : KatoConfiguration L) s.toNNReal = μ.withDensity d :=
    configFreeLaw_eq_density _ hs
  have he : MeasurePreserving e μ ν := volume_preserving_katoEuclideanEquiv L
  calc
    _ = ∫ z, g z ∂ν := by
      apply integral_congr_ae
      exact ae_of_all _ fun z =>
        congrArg (fun q : ℂ => f z * q) (centeredFreeDensity_apply s z)
    _ = ∫ x, g (e x) ∂μ := (he.integral_comp' g).symm
    _ = ∫ x, (d x).toReal • f (e x) ∂μ := integral_congr_ae (ae_of_all _ hg)
    _ = ∫ x, f (e x) ∂μ.withDensity d :=
      (integral_withDensity_eq_integral_toReal_smul hd hfin (fun x => f (e x))).symm
    _ = _ := by rw [integral_map_equiv e f, hden]

private noncomputable def heatFourierPhase {L : ℕ} (ξ z : KatoEuclideanConfiguration L) : ℂ :=
  Complex.exp (Complex.ofReal (-2 * Real.pi * (inner ℝ z ξ)) * Complex.I)

/-- Fourier transform of the Lebesgue density of the same physical transition law. -/
theorem fourier_configFreeDensity_zero {L : ℕ} {s : ℝ} (hs : 0 < s)
    (ξ : KatoEuclideanConfiguration L) :
    @FourierTransform.fourier (KatoEuclideanConfiguration L → ℂ)
      (KatoEuclideanConfiguration L → ℂ) Real.instFourierTransform (centeredFreeDensity L s) ξ =
      Complex.exp (Complex.ofReal (-2 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2)) := by
  rw [Real.fourier_eq']
  change (∫ z, heatFourierPhase ξ z * centeredFreeDensity L s z) = _
  rw [integral_mul_centeredFreeDensity hs]
  simpa only [heatFourierPhase, Real.coe_toNNReal _ hs.le] using
    fourier_configFreeLaw_zero s.toNNReal ξ

end C187.PassB
