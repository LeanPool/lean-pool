/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.HilbertFeatureExhaustion
public import LeanPool.C182DirectionalRank.U22V.SpinApertureDuality

/-! The archive's actual Fourier-spin plane waves supply the observation and
occupied-side evaluation features. Each feature is exhausted using the corresponding
ONB without any spectral eigenvector or invariant-block premise. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology ComplexConjugate InnerProductSpace
namespace C182Rank
open U22V

theorem literal_spinAmplitude_measurable {d : ℕ} {S : Finset (Fin 3)} (R θ : ℝ) :
    Measurable (Function.uncurry (spinApertureAmplitude (d := d) (S := S) R θ)) := by
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have labels : Continuous (fun v : ProbePoint d S × ApertureSite d => (v.1.1.val, v.2.1)) := by
    fun_prop
  have htag := (continuous_of_discreteTopology (f := fun ij : Fin 3 × Fin 3 =>
    unitPhaseTag z ij.1 ij.2)).comp labels
  apply Continuous.measurable
  change Continuous (fun v : ProbePoint d S × ApertureSite d => _ * unitPhaseTag z v.1.1.val v.2.1 *
    Complex.exp (((R * ⟪v.2.2, v.1.2⟫_ℝ : ℝ) : ℂ) * Complex.I))
  exact (continuous_const.mul htag).mul (by fun_prop)

theorem literal_spinAmplitude_bound {d : ℕ} {S : Finset (Fin 3)} (R θ : ℝ)
    (p : ProbePoint d S) (y : ApertureSite d) :
    ‖spinApertureAmplitude R θ p y‖ ≤ Real.sqrt ((R / (2 * Real.pi)) ^ d) := by
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hu : ‖unitPhaseTag z p.1.val y.1‖ ≤ 1 :=
    (PiLp.norm_apply_le _ _).trans_eq (norm_unitPhaseTag (Complex.norm_exp_ofReal_mul_I θ) _)
  unfold spinApertureAmplitude
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hu

theorem literal_spinAmplitude_continuous_observation {d : ℕ} {S : Finset (Fin 3)} (R θ : ℝ)
    (p : ProbePoint d S) : Continuous (spinApertureAmplitude R θ p) := by
  unfold spinApertureAmplitude
  exact (continuous_const.mul ((continuous_of_discreteTopology
    (f := fun s : Fin 3 => unitPhaseTag (Complex.exp ((θ : ℂ) * Complex.I)) p.1.val s)).comp
      continuous_fst)).mul (by fun_prop)

section Observe
variable {d : ℕ} (S : Finset (Fin 3))
variable (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d)))
variable (hΩ : ∀ i, Bornology.IsBounded (Ω i)) (R θ : ℝ)

include hΩ in
theorem literal_spinObservation_memLp :
    ∀ y, MemLp (fun p => conj (spinApertureAmplitude R θ p y)) 2 (probeMeasure S Ω) := by
  let := finite_probeMeasure_of_bounded S Ω hΩ
  exact observationFeature_memLp_of_bound _ _ (literal_spinAmplitude_measurable R θ)
    (literal_spinAmplitude_bound R θ)

/-- The conjugated spin aperture amplitude at `y`, as an L² feature on the probes. -/
def literalSpinObservationFeature (y : ApertureSite d) : Lp ℂ 2 (probeMeasure S Ω) :=
  observationFeature (probeMeasure S Ω) (spinApertureAmplitude R θ)
    (literal_spinObservation_memLp S Ω hΩ R θ) y

theorem literal_spinObservation_inner (a c : ApertureSite d) :
    ⟪literalSpinObservationFeature S Ω hΩ R θ a, literalSpinObservationFeature S Ω hΩ R θ c⟫_ℂ =
      observationGram (probeMeasure S Ω) (spinApertureAmplitude R θ) a c :=
  observationFeature_inner _ _ _ a c

theorem literal_spinObservation_det_tendsto {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (probeMeasure S Ω))) {n : ℕ} (v : Fin n → ApertureSite d) :
    Tendsto (fun J : Finset ι =>
      sampleDet (projectedObservation b (literalSpinObservationFeature S Ω hΩ R θ) J) v)
      atTop (𝓝 (sampleDet (observationGram (probeMeasure S Ω) (spinApertureAmplitude R θ)) v)) := by
  simpa only [sampleDet, literal_spinObservation_inner] using
    projectedObservation_det_tendsto b (literalSpinObservationFeature S Ω hΩ R θ) v

end Observe

section Modes
variable {d : ℕ} {S : Finset (Fin 3)}
variable (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤) (R θ : ℝ)

include hA in
theorem literal_spinMode_memLp (p : ProbePoint d S) :
    MemLp (spinApertureAmplitude R θ p) 2 (spinApertureMeasure A) := by
  let : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA
  let : IsFiniteMeasure (spinApertureMeasure A) := inferInstanceAs
    (IsFiniteMeasure ((Measure.count : Measure (Fin 3)).prod (volume.restrict A)))
  have hmeas : Measurable (spinApertureAmplitude R θ p) :=
    (literal_spinAmplitude_continuous_observation R θ p).measurable
  exact MemLp.of_bound hmeas.aestronglyMeasurable _
    (Eventually.of_forall (literal_spinAmplitude_bound R θ p))

/-- The spin aperture amplitude at probe `p`, as an L² feature on the aperture. -/
def literalSpinModeFeature (p : ProbePoint d S) : Lp ℂ 2 (spinApertureMeasure A) :=
  (literal_spinMode_memLp A hA R θ p).toLp _

theorem literal_spinMode_inner (p q : ProbePoint d S) :
    ⟪literalSpinModeFeature A hA R θ p, literalSpinModeFeature A hA R θ q⟫_ℂ =
      modeGram (spinApertureMeasure A) (spinApertureAmplitude R θ) p q := by
  rw [L2.inner_def, modeGram]
  apply integral_congr_ae
  filter_upwards [(literal_spinMode_memLp A hA R θ p).coeFn_toLp,
    (literal_spinMode_memLp A hA R θ q).coeFn_toLp] with y hp hq
  change ⟪(literal_spinMode_memLp A hA R θ p).toLp _ y,
    (literal_spinMode_memLp A hA R θ q).toLp _ y⟫_ℂ = _
  rw [hp, hq, RCLike.inner_apply']

theorem literal_taggedCorrelation_det_tendsto (hR : 0 ≤ R) {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (spinApertureMeasure A))) {n : ℕ} (v : Fin n → ProbePoint d S) :
    Tendsto (fun J : Finset ι =>
      sampleDet (projectedObservation b (literalSpinModeFeature A hA R θ) J) v)
      atTop (𝓝 (taggedCorrelation (Complex.exp ((θ : ℂ) * Complex.I))
        (fun t => t.1.val) (fun t u => apertureBandKernel A R t.2 u.2) v)) := by
  simpa only [sampleDet, taggedCorrelation, literal_spinMode_inner,
      spinAmplitude_modeGram A R hR θ] using
    projectedObservation_det_tendsto b (literalSpinModeFeature A hA R θ) v

end Modes

end C182Rank
