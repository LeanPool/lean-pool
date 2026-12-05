/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187FreeHeatSemigroup
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# C187 Pass B: symmetric configuration heat density

Density of the same free heat transition law against product Lebesgue measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace C187.PassB

private lemma pi_volume_withDensity_ofReal {ι E : Type*} [Fintype ι] [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] {f : ι → E → ℝ}
    (hf : ∀ i, Integrable (f i)) (hf₀ : ∀ i x, 0 ≤ f i x) :
    Measure.pi (fun i => (volume : Measure E).withDensity (fun x => ENNReal.ofReal (f i x))) =
      volume.withDensity (fun x : ι → E => ENNReal.ofReal (∏ i, f i (x i))) := by
  have (i : ι) : IsFiniteMeasure
      ((volume : Measure E).withDensity (fun x => ENNReal.ofReal (f i x))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hf i) (ae_of_all _ (hf₀ i))]
    exact ENNReal.ofReal_lt_top
  apply Measure.pi_eq
  intro u hu
  rw [withDensity_apply _ (.univ_pi hu), volume_pi, Measure.restrict_pi_pi]
  have hI := Integrable.fintype_prod
    (μ := fun i => (volume : Measure E).restrict (u i))
    (fun i => (hf i).restrict)
  have hp₀ : ∀ x : ι → E, 0 ≤ ∏ i, f i (x i) :=
    fun x => Finset.prod_nonneg fun i _ => hf₀ i (x i)
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hp₀),
    integral_fintype_prod_eq_prod f,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hf₀ i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_apply _ (hu i),
    ← ofReal_integral_eq_lintegral_ofReal (hf i).restrict (ae_of_all _ (hf₀ i))]

/-- Product of the two scalar Gaussian densities for one particle. -/
noncomputable def planarFreeDensityReal (a : KatoPlane) (s : ℝ≥0)
    (x : KatoPlane) : ℝ :=
  gaussianPDFReal a.1 s x.1 * gaussianPDFReal a.2 s x.2

private lemma planarFreeDensityReal_nonneg (a : KatoPlane) (s : ℝ≥0) (x : KatoPlane) :
    0 ≤ planarFreeDensityReal a s x :=
  mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)

private lemma integrable_planarFreeDensityReal (a : KatoPlane) (s : ℝ≥0) :
    Integrable (planarFreeDensityReal a s) :=
  (integrable_gaussianPDFReal a.1 s).mul_prod (integrable_gaussianPDFReal a.2 s)

private lemma planeGaussian_eq_density (a : KatoPlane) {s : ℝ≥0} (hs : s ≠ 0) :
    planeGaussian a s = volume.withDensity
      (fun y => ENNReal.ofReal (planarFreeDensityReal a s y)) := by
  rw [planeGaussian, gaussianReal_of_var_ne_zero _ hs, gaussianReal_of_var_ne_zero _ hs,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    ← Measure.volume_eq_prod]
  apply congrArg (Measure.withDensity (volume : Measure KatoPlane))
  funext y
  simp only [gaussianPDF, planarFreeDensityReal, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

/-- Product of the normalized scalar densities with variance `s`. -/
noncomputable def configFreeDensity {L : ℕ} (s : ℝ) (a x : KatoConfiguration L) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, planarFreeDensityReal (a i) s.toNNReal (x i))

theorem configFreeLaw_eq_density {L : ℕ} (a : KatoConfiguration L) {s : ℝ} (hs : 0 < s) :
    configFreeLaw a s.toNNReal = volume.withDensity (configFreeDensity s a) := by
  have hv : s.toNNReal ≠ 0 := by
    intro h
    have h' : (s.toNNReal : ℝ) = 0 := by exact_mod_cast h
    rw [Real.coe_toNNReal _ hs.le] at h'
    exact hs.ne' h'
  have hsplit := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin L)
    (fun i => gaussianReal (a i).1 s.toNNReal)
    (fun i => gaussianReal (a i).2 s.toNNReal)).symm.map_eq
  calc
    configFreeLaw a s.toNNReal = Measure.pi (fun i => planeGaussian (a i) s.toNNReal) :=
      hsplit
    _ = _ := by
      simp_rw [planeGaussian_eq_density _ hv]
      exact pi_volume_withDensity_ofReal
        (fun i => integrable_planarFreeDensityReal (a i) s.toNNReal)
        (fun i => planarFreeDensityReal_nonneg (a i) s.toNNReal)

theorem configFreeDensity_symmetric {L : ℕ} (s : ℝ) (a x : KatoConfiguration L) :
    configFreeDensity s a x = configFreeDensity s x a := by
  have hscalar (m z : ℝ) (v : ℝ≥0) : gaussianPDFReal m v z = gaussianPDFReal z v m := by
    unfold gaussianPDFReal
    rw [show (z - m) ^ 2 = (m - z) ^ 2 by ring]
  simp only [configFreeDensity]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold planarFreeDensityReal
  rw [hscalar (a i).1 (x i).1, hscalar (a i).2 (x i).2]

theorem measurable_configFreeDensity (L : ℕ) :
    Measurable (fun p : ℝ × (KatoConfiguration L × KatoConfiguration L) =>
      configFreeDensity p.1 p.2.1 p.2.2) := by
  unfold configFreeDensity
  apply ENNReal.measurable_ofReal.comp
  apply Finset.measurable_prod
  intro i _
  unfold planarFreeDensityReal
  let E := ℝ × (KatoConfiguration L × KatoConfiguration L)
  have ht : Measurable (fun p : E => p.1.toNNReal) := measurable_fst.real_toNNReal
  have hleft : Measurable (fun p : E => p.2.1 i) :=
    (measurable_pi_apply i).comp measurable_snd.fst
  have hright : Measurable (fun p : E => p.2.2 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd
  have hx : Measurable (fun p : E => ((p.2.1 i).1, p.1.toNNReal, (p.2.2 i).1)) :=
    hleft.fst.prodMk (ht.prodMk hright.fst)
  have hy : Measurable (fun p : E => ((p.2.1 i).2, p.1.toNNReal, (p.2.2 i).2)) :=
    hleft.snd.prodMk (ht.prodMk hright.snd)
  apply Measurable.mul
  · simpa only [Function.comp_def] using measurable_uncurry_gaussianPDFReal.comp hx
  · simpa only [Function.comp_def] using measurable_uncurry_gaussianPDFReal.comp hy

end C187.PassB
