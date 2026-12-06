/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagModel
public import LeanPool.C182DirectionalRank.U22V.FourierSpinKernel
public import LeanPool.C182DirectionalRank.U22V.ProperPhaseKernel
public import Mathlib.Analysis.SpecificLimits.Normed

/-! DRE16 TRIAD and DUALITY. Explicit three-component unit analyzers for every
phase, and general Fourier-kernel and finite-measure support. -/

@[expose] public section


noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace ComplexOrder ComplexConjugate
namespace U22V

theorem unitPhaseTag_inner {z : ℂ} (hz : ‖z‖ = 1) (i j : Fin 3) :
    ⟪unitPhaseTag z i, unitPhaseTag z j⟫_ℂ = phaseGram z i j := by
  have hscale : (((Real.sqrt 2 / 2 : ℝ) : ℂ)) * (Real.sqrt 2 / 2 : ℝ) = 1/2 := by
    have h : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Complex.ofReal_mul, h]
    norm_num
  have hzne : z ≠ 0 := by intro e; simp [e] at hz
  simp only [unitPhaseTag, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, hscale]
  simp only [rawThreePhaseTag, EuclideanSpace.inner_toLp_toLp]
  fin_cases i <;> fin_cases j <;>
    norm_num [rawThreePhaseTag,
        EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ,
      phaseGram, triadPencil, Complex.star_def, ← Complex.inv_eq_conj hz, hzne] <;> ring

theorem norm_unitPhaseTag {z : ℂ} (hz : ‖z‖ = 1) (i : Fin 3) : ‖unitPhaseTag z i‖ = 1 := by
  have hi : phaseGram z i i = 1 := by fin_cases i <;> rfl
  have eqn : ‖unitPhaseTag z i‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), unitPhaseTag_inner hz, hi]
    rfl
  nlinarith [norm_nonneg (unitPhaseTag z i)]

/-- The actual phase-tagged kernel in the factorial coefficient has a real
nonnegative determinant bounded uniformly over every ordered probe array. -/
theorem apertureCorrelation_bounds {d n : ℕ} {S : Finset (Fin 3)}
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) (p : Fin n → ProbePoint d S) :
    let f := taggedCorrelation (Complex.exp ((θ : ℂ) * Complex.I))
      (fun t : ProbePoint d S ↦ t.1.val)
      (fun t u ↦ apertureBandKernel A R t.2 u.2) p
    0 ≤ f ∧ ‖f‖ ≤ ((R / (2 * Real.pi)) ^ d * volume.real A) ^ n := by
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  let c := (R / (2 * Real.pi)) ^ d
  have hc : 0 ≤ c := pow_nonneg (div_nonneg hR (by positivity)) d
  let _ : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA
  have h := spinBandMatrix_det_bounds (volume.restrict A) R c hc
    (fun a ↦ (p a).2) (fun a ↦ unitPhaseTag z (p a).1.val)
    (fun i ↦ norm_unitPhaseTag hz _)
  simpa only [taggedCorrelation, spinBandMatrix, unitPhaseTag_inner hz, apertureBandKernel,
    bandKernel, Measure.real, Measure.restrict_apply_univ, z, c] using h

/-- The tagged integrand is continuous on the ordered array of labeled points.
The label space is discrete, and the phase kernel is jointly continuous. -/
theorem continuous_apertureCorrelation {d n : ℕ} {S : Finset (Fin 3)}
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤) (R θ : ℝ) :
    Continuous fun p : Fin n → ProbePoint d S ↦
      taggedCorrelation (Complex.exp ((θ : ℂ) * Complex.I)) (fun t ↦ t.1.val)
        (fun t u ↦ apertureBandKernel A R t.2 u.2) p := by
  let _ : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA
  unfold taggedCorrelation
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous fun p : Fin n → ProbePoint d S ↦
    phaseGram _ (p i).1.val (p j).1.val *
      ((((R / (2 * Real.pi)) ^ d : ℝ) : ℂ) * bandKernel (volume.restrict A) R (p i).2 (p j).2)
  apply Continuous.mul
  · have hl : Continuous (fun p : Fin n → ProbePoint d S ↦ ((p i).1.val, (p j).1.val)) := by
      fun_prop
    exact (continuous_of_discreteTopology (f := fun l : Fin 3 × Fin 3 ↦
      phaseGram (Complex.exp ((θ : ℂ) * Complex.I)) l.1 l.2)).comp hl
  · have hp : Continuous (fun p : Fin n → ProbePoint d S ↦ ((p i).2, (p j).2)) := by fun_prop
    have hk := continuous_bandKernel (D := EuclideanSpace ℝ (Fin d)) (volume.restrict A) R
    apply continuous_const.mul
    simpa only [Function.comp_def] using hk.comp hp

/-- The physical Fourier correlation determinant is integrable at every order,
including in the empty observation and for n=0. -/
theorem integrable_apertureCorrelation {d n : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure (probeMeasure S Ω)]
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) :
    Integrable (fun p : Fin n → ProbePoint d S ↦
      taggedCorrelation (Complex.exp ((θ : ℂ) * Complex.I)) (fun t ↦ t.1.val)
        (fun t u ↦ apertureBandKernel A R t.2 u.2) p)
      (Measure.pi fun _ : Fin n ↦ probeMeasure S Ω) := by
  apply Integrable.of_bound (continuous_apertureCorrelation A hA R θ).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun p ↦ (apertureCorrelation_bounds A hA R hR θ p).2

/-- The selected probes have finite total measure whenever the three physical
pockets are bounded. No regularity of the pocket boundaries is used. -/
theorem finite_probeMeasure_of_bounded {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i)) :
    IsFiniteMeasure (probeMeasure S Ω) := by
  unfold probeMeasure
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  let U := ⋃ i, Ω i
  have hU : Bornology.IsBounded U := Bornology.isBounded_iUnion.mpr hΩ
  have sub : {p : ProbePoint d S | p.2 ∈ Ω p.1.val} ⊆ Set.univ ×ˢ U :=
    fun p hp ↦ ⟨Set.mem_univ _, Set.mem_iUnion.mpr ⟨p.1.val, hp⟩⟩
  calc
    _ ≤ ((Measure.count : Measure S).prod volume) (Set.univ ×ˢ U) := measure_mono sub
    _ ≤ _ := (Measure.prod_prod _ _).le
    _ < ⊤ := ENNReal.mul_lt_top (measure_lt_top _ _) hU.measure_lt_top


end U22V
