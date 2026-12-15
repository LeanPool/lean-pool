/-
Copyright (c) 2025 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
module
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Physical autocorrelation of the band coefficient

The autocorrelation proof uses Moritz Doll’s classical convolution theorem from Mathlib. -/

@[expose] public section
noncomputable section
namespace C181Broader
open MeasureTheory ContinuousLinearMap Filter
open scoped ENNReal InnerProductSpace FourierTransform Convolution ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]

/-- The literal autocorrelation on the same global frequency space: reflect the
input in the first factor and conjugate it in the second. The plus-sign inverse
in the manuscript is forced by this choice. -/
def eq10CoeffCorrelation (f : V → ℂ) : V → ℂ :=
  (fun q => f (-q)) ⋆[mul ℂ ℂ] (fun q => conj (f q))

private theorem conj_fourier (f : V → ℂ) (w : V) :
    𝓕 (fun p => conj (f p)) w = conj (𝓕⁻ f w) := by
  rw [Real.fourier_eq', Real.fourierInv_eq', ← integral_conj]
  apply integral_congr_ae
  filter_upwards with p
  simp [smul_eq_mul, ← Complex.exp_conj, map_ofNat]

private theorem coeff_neg_int {f : V → ℂ} (hf : Integrable f) :
    Integrable (fun x => f (-x)) := by
  exact ((Measure.measurePreserving_neg (volume : Measure V)).integrable_comp
    hf.aestronglyMeasurable).mpr hf

private theorem coeff_conj_int {f : V → ℂ} (hf : Integrable f) :
    Integrable (fun x => conj (f x)) :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp hf

theorem eq10CoeffCorrelation_integrable {f : V → ℂ} (hf : Integrable f) :
    Integrable (eq10CoeffCorrelation f) :=
  (coeff_neg_int hf).integrable_convolution (mul ℂ ℂ) (coeff_conj_int hf)

/-- Exact autocorrelation spectrum is the positive squared amplitude of the
ordinary inverse Fourier integral, not an L²-isometry hypothesis. -/
theorem eq10CoeffCorrelation_fourier {f : V → ℂ} (hf : Integrable f) (w : V) :
    𝓕 (eq10CoeffCorrelation f) w = ((‖𝓕⁻ f w‖ ^ 2 : ℝ) : ℂ) := by
  rw [eq10CoeffCorrelation, Real.fourier_mul_convolution_eq
    (coeff_neg_int hf) (coeff_conj_int hf), ← Real.fourierInv_eq_fourier_comp_neg,
    conj_fourier, Complex.mul_conj', Complex.ofReal_pow]

/-- Translation of the frequency variable, as a continuous family of continuous maps. -/
def coeffTranslateMap : C(V, C(V, V)) :=
  ContinuousMap.curry ⟨fun p : V × V => p.2 + p.1, continuous_snd.add continuous_fst⟩

theorem coeffTranslate_measure (z : V) : MeasurePreserving (coeffTranslateMap z) volume volume :=
  measurePreserving_add_right (volume : Measure V) z

/-- The global physical autocorrelation is literally a translation matrix coefficient
of the actual square-integrable density, giving continuity for arbitrary rough inputs. -/
theorem eq10CoeffCorrelation_inner (f : Lp ℂ 2 (volume : Measure V)) (z : V) :
    eq10CoeffCorrelation (⇑f) z =
      inner ℂ (Lp.compMeasurePreserving (coeffTranslateMap z) (coeffTranslate_measure z) f) f := by
  rw [L2.inner_def, eq10CoeffCorrelation, convolution_def]
  calc
    _ = ∫ q, f q * conj (f (q + z)) := by
      rw [← integral_neg_eq_self]
      apply integral_congr_ae
      filter_upwards with x
      simp [sub_eq_add_neg, add_comm]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving f (coeffTranslate_measure z)] with x hx
      rw [hx]
      change _ = inner ℂ (f (x + z)) (f x)
      simp [RCLike.inner_apply]

theorem eq10CoeffCorrelation_continuous (f : Lp ℂ 2 (volume : Measure V)) :
    Continuous (eq10CoeffCorrelation (⇑f)) := by
  have tr : Continuous (fun z : V =>
      Lp.compMeasurePreserving (coeffTranslateMap z) (coeffTranslate_measure z) f) :=
    continuous_const.compMeasurePreservingLp coeffTranslateMap.continuous coeffTranslate_measure
      (by decide)
  exact (tr.inner continuous_const).congr (fun z => (eq10CoeffCorrelation_inner f z).symm)

theorem eq10CoeffCorrelation_zero (f : Lp ℂ 2 (volume : Measure V)) :
    eq10CoeffCorrelation (⇑f) 0 = ((‖f‖^2 : ℝ) : ℂ) := by
  rw [eq10CoeffCorrelation_inner]
  have e : Lp.compMeasurePreserving (coeffTranslateMap (0 : V)) (coeffTranslate_measure 0) f = f
    := by
    apply Lp.ext
    apply (Lp.coeFn_compMeasurePreserving f (coeffTranslate_measure 0)).trans
    apply Eventually.of_forall
    intro q
    change f (q + 0) = _
    rw [add_zero]
  rw [e, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

end C181Broader
