/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoMollifierLocalLimit
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! The canonical even normalized bump approximation supplies smooth
potentials, common Kato control, and local and Gaussian L¹ convergence. -/

@[expose] public section

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped Convolution ENNReal Topology

namespace C187.PassB

/-- The smooth radial bump at the reciprocal approximation scale. -/
noncomputable def katoBump (n : ℕ) : ContDiffBump (0 : KatoPlane) where
  rIn := ((n : ℝ)+1)⁻¹ / 2
  rOut := ((n : ℝ)+1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : 0 < ((n : ℝ)+1)⁻¹ := by positivity
    linarith

/-- The measure with density given by the normalized approximation bump. -/
noncomputable def katoBumpMeasure (n : ℕ) : Measure KatoPlane :=
  volume.withDensity (fun x => ENNReal.ofReal ((katoBump n).normed volume x))

instance (n : ℕ) : IsProbabilityMeasure (katoBumpMeasure n) := by
  let b := katoBump n
  refine ⟨?_⟩
  change (volume.withDensity (fun x => ENNReal.ofReal (b.normed volume x))) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal b.integrable_normed (ae_of_all _ (b.nonneg_normed
      (μ := volume))),
    b.integral_normed, ENNReal.ofReal_one]

/-- The potential smoothed by the normalized bump at the given scale. -/
noncomputable def katoMollification (w : KatoPlane → ℝ) (n : ℕ) : KatoPlane → ℝ :=
  probabilityTranslateAverage (katoBumpMeasure n) w

theorem katoMollification_eq_convolution (w : KatoPlane → ℝ) (n : ℕ) :
    katoMollification w n = ((katoBump n).normed volume) ⋆[lsmul ℝ ℝ, volume] w := by
  let b := katoBump n
  let f (x : KatoPlane) := (Real.toNNReal (b.normed volume x))
  have hf : Measurable f := b.continuous_normed.measurable.real_toNNReal
  have hν : katoBumpMeasure n = volume.withDensity (fun x => (f x : ℝ≥0∞)) := by
    rfl
  ext x
  simp only [katoMollification, probabilityTranslateAverage, hν, convolution_lsmul]
  rw [integral_withDensity_eq_integral_smul hf]
  apply integral_congr_ae
  exact ae_of_all _ fun a => by simp only [f, NNReal.smul_def, Real.coe_toNNReal _
      (b.nonneg_normed _), smul_eq_mul, b]

private theorem integrable_katoBump_translate (n : ℕ) {w : KatoPlane → ℝ}
    (hLocal : LocallyIntegrable w volume) (x : KatoPlane) :
    Integrable (fun a => w (x-a)) (katoBumpMeasure n) := by
  let b := katoBump n
  let f (x : KatoPlane) := (Real.toNNReal (b.normed volume x))
  have hf : Measurable f := b.continuous_normed.measurable.real_toNNReal
  change Integrable (fun a => w (x-a)) (volume.withDensity (fun y => (f y : ℝ≥0∞)))
  rw [integrable_withDensity_iff_integrable_smul hf]
  have h := ((b.hasCompactSupport_normed (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
      b.continuous_normed hLocal x).integrable
  simpa only [lsmul_apply, f, NNReal.smul_def, Real.coe_toNNReal _ (b.nonneg_normed
      (μ := volume) _)] using h

private theorem katoBumpMeasure_concentrates (r : ℝ) (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ᵐ a ∂katoBumpMeasure n, a ∈ ball (0 : KatoPlane) r := by
  have hR : Tendsto (fun n => (katoBump n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0)
    exact tendsto_inv_atTop_zero.comp (atTop.tendsto_atTop_add_const_right
        1 tendsto_natCast_atTop_atTop)
  filter_upwards [hR.eventually (Iio_mem_nhds hr)] with n hn
  rw [katoBumpMeasure,
    ae_withDensity_iff ((katoBump n).continuous_normed.measurable.ennreal_ofReal)]
  refine ae_of_all _ fun a ha => ?_
  have hmem : a ∈ Function.support ((katoBump n).normed (volume : Measure KatoPlane)) :=
    fun he => ha (by rw [he, ENNReal.ofReal_zero])
  rw [ContDiffBump.support_normed_eq] at hmem
  exact ball_subset_ball hn.le hmem

theorem smooth_katoMollification {w : KatoPlane → ℝ} (hLocal : LocallyIntegrable w volume)
    (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (katoMollification w n) := by
  rw [katoMollification_eq_convolution]
  exact ((katoBump n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left (lsmul ℝ ℝ)
    (katoBump n).contDiff_normed hLocal

theorem katoMollification_kato_bound {w : KatoPlane → ℝ} (hw : Measurable w)
    (n : ℕ) (T : ℝ) : planarKato (katoMollification w n) T ≤ planarKato w T :=
  planarKato_probabilityTranslateAverage_le (katoBumpMeasure n) hw T

theorem katoMollification_local_L1 {w : KatoPlane → ℝ} (hw : Measurable w)
    (hLocal : LocallyIntegrable w volume) (R : ℝ) :
    Tendsto (fun n => ∫⁻ x in closedBall (0 : KatoPlane) R,
      ENNReal.ofReal |katoMollification w n x - w x|) atTop (𝓝 0) :=
  tendsto_local_L1_probabilityTranslateAverage katoBumpMeasure hw hLocal
    (fun n => integrable_katoBump_translate n hLocal) katoBumpMeasure_concentrates R

theorem katoMollification_gaussian_L1 {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) {S : ℝ} (hS : 0 < S) :
    Tendsto (fun n => pairHeatAverage (fun x => katoMollification w n x - w x) S 0) atTop (𝓝 0) :=
  tendsto_pairHeatAverage_probabilityTranslate_diff katoBumpMeasure hw hKato
    (fun n => integrable_katoBump_translate n
      (locallyIntegrable_and_uniformUnitMass_of_planarKato hw hKato).1)
    katoBumpMeasure_concentrates hS

end C187.PassB
