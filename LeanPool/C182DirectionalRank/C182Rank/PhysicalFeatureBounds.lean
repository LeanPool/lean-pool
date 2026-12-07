/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.PhysicalFeatureExhaustion
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Coefficient bounds for passing from the pointwise physical determinant
exhaustion to integrals. The Gram determinant passage is a separate module. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology ComplexConjugate InnerProductSpace
namespace C182Rank
open U22V

theorem frameCoefficient_bessel {E ι Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (e : Y → E) (s : Finset ι) (y : Y) :
    (∑ j ∈ s, ‖frameCoefficient b e j y‖ ^ 2) ≤ ‖e y‖ ^ 2 :=
  b.orthonormal.sum_inner_products_le (e y)

theorem observationFeature_sq_norm_le {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (T : X → Y → ℂ)
    (h : ∀ y, MemLp (fun p => conj (T p y)) 2 μ) {C : ℝ}
    (hb : ∀ p y, ‖T p y‖ ≤ C) (y : Y) :
    ‖observationFeature μ T h y‖ ^ 2 ≤ C ^ 2 * μ.real Set.univ := by
  have q := observationFeature_inner μ T h y y
  rw [inner_self_eq_norm_sq_to_K] at q
  change (Complex.ofReal ‖observationFeature μ T h y‖) ^ 2 = _ at q
  rw [← Complex.ofReal_pow] at q
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal] at q
  have eq := Complex.ofReal_injective q
  rw [eq]
  calc
    _ ≤ ∫ _p, C^2 ∂μ := integral_mono_of_nonneg
      (Eventually.of_forall fun p => sq_nonneg ‖T p y‖) (integrable_const _)
      (Eventually.of_forall fun p => pow_le_pow_left₀ (norm_nonneg _) (hb p y) 2)
    _ = _ := by simp [smul_eq_mul, mul_comm]

theorem observationFeature_frameCoefficient_continuous
    {X Y ι : Type*} [MeasurableSpace X] [TopologicalSpace Y] [FirstCountableTopology Y]
    (μ : Measure X) [IsFiniteMeasure μ] (T : X → Y → ℂ)
    (h : ∀ y, MemLp (fun p => conj (T p y)) 2 μ) {C : ℝ}
    (hb : ∀ p y, ‖T p y‖ ≤ C)
    (ht : ∀ p, Continuous (T p)) (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (j : ι) :
    Continuous (frameCoefficient b (observationFeature μ T h) j) := by
  simp only [show frameCoefficient b (observationFeature μ T h) j =
      (fun y => conj (∫ p, T p y * b j p ∂μ)) from funext
        (observationFeature_frameCoefficient μ T b h j)]
  apply Complex.continuous_conj.comp
  apply continuous_of_dominated (bound := fun p => C * ‖b j p‖)
  · intro y
    have hm : AEStronglyMeasurable (fun p => T p y) μ := by
      simpa only [Function.comp_def, Complex.conj_conj] using
        Complex.continuous_conj.comp_aestronglyMeasurable (h y).aestronglyMeasurable
    exact hm.mul (Lp.aestronglyMeasurable (b j))
  · intro y
    exact Eventually.of_forall fun p => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb p y) (norm_nonneg _)
  · exact ((Lp.memLp (b j)).integrable (by norm_num)).norm.const_mul C
  · exact Eventually.of_forall fun p => (ht p).mul continuous_const

section Physics
variable {d : ℕ} {ι : Type*} (S : Finset (Fin 3))
variable (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d)))
variable (hΩ : ∀ i, Bornology.IsBounded (Ω i)) (R θ : ℝ)
variable (b : HilbertBasis ι ℂ (Lp ℂ 2 (probeMeasure S Ω)))

theorem literal_spinCoefficient_sq_norm_sum_le (s : Finset ι) (y : ApertureSite d) :
    (∑ j ∈ s, ‖frameCoefficient b (literalSpinObservationFeature S Ω hΩ R θ) j y‖ ^ 2) ≤
      (Real.sqrt ((R / (2 * Real.pi)) ^ d))^2 * (probeMeasure S Ω).real Set.univ := by
  let := finite_probeMeasure_of_bounded S Ω hΩ
  exact (frameCoefficient_bessel b _ s y).trans
    (observationFeature_sq_norm_le _ _ _ (literal_spinAmplitude_bound R θ) y)

theorem literal_spinCoefficient_continuous (j : ι) :
    Continuous (frameCoefficient b (literalSpinObservationFeature S Ω hΩ R θ) j) := by
  let := finite_probeMeasure_of_bounded S Ω hΩ
  exact observationFeature_frameCoefficient_continuous _ _ _ (literal_spinAmplitude_bound R θ)
    (literal_spinAmplitude_continuous_observation R θ) b j

theorem literal_spinCoefficient_cross_integrable (A : Set (EuclideanSpace ℝ (Fin d)))
    (hA : volume A ≠ ⊤) (i j : ι) :
    Integrable
      (fun y => frameCoefficient b (literalSpinObservationFeature S Ω hΩ R θ) i y *
        conj (frameCoefficient b (literalSpinObservationFeature S Ω hΩ R θ) j y))
      (spinApertureMeasure A) := by
  let : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA
  let : IsFiniteMeasure (spinApertureMeasure A) := inferInstanceAs
    (IsFiniteMeasure ((Measure.count : Measure (Fin 3)).prod (volume.restrict A)))
  let e := literalSpinObservationFeature S Ω hΩ R θ
  let D := (Real.sqrt ((R / (2 * Real.pi)) ^ d))^2 * (probeMeasure S Ω).real Set.univ
  have sq (k : ι) (y : ApertureSite d) : ‖frameCoefficient b e k y‖ ^ 2 ≤ D := by
    simpa only [Finset.sum_singleton] using literal_spinCoefficient_sq_norm_sum_le S Ω hΩ R θ b
        {k} y
  refine Integrable.of_bound
    (((literal_spinCoefficient_continuous S Ω hΩ R θ b i).mul
      (Complex.continuous_conj.comp (literal_spinCoefficient_continuous S Ω hΩ R θ b
          j))).aestronglyMeasurable) D ?_
  exact Eventually.of_forall fun y => by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [sq i y, sq j y, sq_nonneg (‖frameCoefficient b e i y‖ - ‖frameCoefficient b e j y‖)]

end Physics

end C182Rank
