/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntranceWindows
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobEntranceTV
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Spaced Doob windows -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace PathLaws

/-- Bounded tests, even chosen separately at each spacing, converge on the
relative-clock window. This follows from `brownianChamberDoobPathLaw_suffix`
and `tendsto_brownianChamberDoobKernel_spaced_uniform` (DOV, Section
`SS:brownian`). -/
theorem tendsto_brownianChamberDoobPathLaw_spaced_window_uniform {n : ℕ}
    (a q : ℝ≥0) (ha : 0 < a)
    (f : {ε : ℝ // 0 < ε} → (Fin n → C(Set.Icc (0 : ℝ) q, ℝ)) → ℝ)
    (hf : ∀ ε, Measurable (f ε)) (hbound : ∀ ε X, ‖f ε X‖ ≤ 1) :
    (∀ ε, Integrable (f ε) (brownianChamberEntranceWindow n a q)) ∧
    (∀ ε, Integrable (f ε) ((brownianChamberDoobPathLaw (a + q)
      ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩).map
        (brownianChamberPathSuffix a q))) ∧
    Filter.Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      (∫ X, f ε X ∂((brownianChamberDoobPathLaw (a + q)
        ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩).map
          (brownianChamberPathSuffix a q))) -
      (∫ X, f ε X ∂brownianChamberEntranceWindow n a q))
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) (nhds 0) := by
  let K := brownianChamberDoobPathKernel n q
  let : IsMarkovKernel K := brownianChamberDoobPathKernel_isMarkov n q
  let : IsProbabilityMeasure (brownianChamberEntranceMeasure n a) :=
    brownianChamberEntranceMeasure_isProbabilityMeasure n a ha
  let : IsMarkovKernel (brownianChamberDoobKernel (n := n) a) :=
    brownianChamberDoobKernel_isMarkov a
  let g := fun ε y => ∫ X, f ε X ∂K y
  -- A Markov kernel sends bounded tests to bounded measurable endpoint tests.
  have hg : ∀ ε, Measurable (g ε) := fun ε =>
    ((hf ε).stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hgb : ∀ ε y, ‖g ε y‖ ≤ 1 := by
    intro ε y
    calc
      ‖g ε y‖ ≤ ∫ X, ‖f ε X‖ ∂K y := norm_integral_le_integral_norm _
      _ ≤ ∫ _X, (1 : ℝ) ∂K y := integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun X => norm_nonneg (f ε X))
        (integrable_const 1) (Filter.Eventually.of_forall (hbound ε))
      _ = 1 := by simp
  have hlim := tendsto_brownianChamberDoobKernel_spaced_uniform ha g hg hgb
  -- Both literal window laws are probability mixtures of the same kernel.
  have hint (ε) (μ : Measure (BrownianChamber n)) [IsProbabilityMeasure μ] :
      Integrable (f ε) (K ∘ₘ μ) :=
    Integrable.of_bound (hf ε).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (hbound ε))
  have heq (ε) (μ : Measure (BrownianChamber n)) [IsProbabilityMeasure μ] :
      (∫ X, f ε X ∂(K ∘ₘ μ)) = ∫ y, g ε y ∂μ := by
    rw [Measure.comp_eq_comp_const_apply]
    have hi : Integrable (f ε) ((K ∘ₖ Kernel.const Unit μ) ()) := hint ε μ
    rw [ProbabilityTheory.Kernel.integral_comp hi]
    rfl
  refine ⟨fun ε => hint ε _, fun ε => ?_, ?_⟩
  · rw [brownianChamberDoobPathLaw_suffix]
    exact hint ε _
  · have h := hlim.2.2
    convert h using 1
    ext ε
    rw [brownianChamberDoobPathLaw_suffix]
    change (∫ X, f ε X ∂(K ∘ₘ _)) - (∫ X, f ε X ∂(K ∘ₘ _)) = _
    rw [heq, heq]


/-- The density error from `brownianChamberDoobKernel_spaced_uniform_bound`
controls every bounded relative-clock window test, with an integrable error
and a bound tending to zero (DOV, Section `SS:brownian`). -/
theorem brownianChamberDoobPathLaw_spaced_window_uniform_bound {n : ℕ}
    (a q : ℝ≥0) (ha : 0 < a) :
    (∀ ε : {ε : ℝ // 0 < ε}, IntegrableOn (fun y : Fin n → ℝ =>
      |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε.val * (i : ℝ)) a (y j)).det *
          (Matrix.vandermonde y).det /
          (Matrix.vandermonde (fun i : Fin n => ε.val * (i : ℝ))).det -
        (∏ j : Fin n, gaussianPDFReal 0 a (y j)) * (Matrix.vandermonde y).det *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (y j - y i) / ((a : ℝ) * ((j : ℝ) - (i : ℝ))))|)
      {y | StrictMono y}) ∧
    Filter.Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      ∫ y in {y : Fin n → ℝ | StrictMono y},
      |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε.val * (i : ℝ)) a (y j)).det *
          (Matrix.vandermonde y).det /
          (Matrix.vandermonde (fun i : Fin n => ε.val * (i : ℝ))).det -
        (∏ j : Fin n, gaussianPDFReal 0 a (y j)) * (Matrix.vandermonde y).det *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (y j - y i) / ((a : ℝ) * ((j : ℝ) - (i : ℝ))))|)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) (nhds 0) ∧
    ∀ (ε : {ε : ℝ // 0 < ε}) (f : (Fin n → C(Set.Icc (0 : ℝ) q, ℝ)) → ℝ),
      Measurable f → (∀ X, ‖f X‖ ≤ 1) →
      Integrable f (brownianChamberEntranceWindow n a q) ∧
      Integrable f ((brownianChamberDoobPathLaw (a + q)
        ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩).map
          (brownianChamberPathSuffix a q)) ∧
      |(∫ X, f X ∂((brownianChamberDoobPathLaw (a + q)
        ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩).map
          (brownianChamberPathSuffix a q))) -
        (∫ X, f X ∂brownianChamberEntranceWindow n a q)| ≤
      ∫ y in {y : Fin n → ℝ | StrictMono y},
      |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε.val * (i : ℝ)) a (y j)).det *
          (Matrix.vandermonde y).det /
          (Matrix.vandermonde (fun i : Fin n => ε.val * (i : ℝ))).det -
        (∏ j : Fin n, gaussianPDFReal 0 a (y j)) * (Matrix.vandermonde y).det *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (y j - y i) / ((a : ℝ) * ((j : ℝ) - (i : ℝ))))| := by
  -- The common density error is integrable and converges to zero.
  refine ⟨fun ε => (gaussian_chamber_entrance_l1 (n := n) ha).2.2.2 ε.val ε.property, ?_, ?_⟩
  · exact (gaussian_chamber_entrance_l1 (n := n) ha).2.2.1.comp
      (Filter.tendsto_comap : Filter.Tendsto (Subtype.val : {ε : ℝ // 0 < ε} → ℝ)
        (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) (nhdsWithin 0 (Set.Ioi 0)))
  · intro ε f hf hbound
    let K := brownianChamberDoobPathKernel n q
    let : IsMarkovKernel K := brownianChamberDoobPathKernel_isMarkov n q
    let : IsProbabilityMeasure (brownianChamberEntranceMeasure n a) :=
      brownianChamberEntranceMeasure_isProbabilityMeasure n a ha
    let : IsMarkovKernel (brownianChamberDoobKernel (n := n) a) :=
      brownianChamberDoobKernel_isMarkov a
    let g := fun y => ∫ X, f X ∂K y
    -- Integrating a window test against the Markov kernel gives a bounded test.
    have hg : Measurable g := (hf.stronglyMeasurable.integral_kernel (κ := K)).measurable
    have hgb : ∀ y, ‖g y‖ ≤ 1 := by
      intro y
      calc
        ‖g y‖ ≤ ∫ X, ‖f X‖ ∂K y := norm_integral_le_integral_norm _
        _ ≤ ∫ _X, (1 : ℝ) ∂K y := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun X => norm_nonneg (f X))
          (integrable_const 1) (Filter.Eventually.of_forall hbound)
        _ = 1 := by simp
    have hb := brownianChamberDoobKernel_spaced_uniform_bound ha ε g hg hgb
    -- Transfer both integrals through their common kernel mixture.
    have hint (μ : Measure (BrownianChamber n)) [IsProbabilityMeasure μ] :
        Integrable f (K ∘ₘ μ) :=
      Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbound)
    have heq (μ : Measure (BrownianChamber n)) [IsProbabilityMeasure μ] :
        (∫ X, f X ∂(K ∘ₘ μ)) = ∫ y, g y ∂μ := by
      rw [Measure.comp_eq_comp_const_apply]
      have hi : Integrable f ((K ∘ₖ Kernel.const Unit μ) ()) := hint μ
      rw [ProbabilityTheory.Kernel.integral_comp hi]
      rfl
    refine ⟨hint _, ?_, ?_⟩
    · rw [brownianChamberDoobPathLaw_suffix]
      exact hint _
    · rw [brownianChamberDoobPathLaw_suffix]
      change |(∫ X, f X ∂(K ∘ₘ _)) - (∫ X, f X ∂(K ∘ₘ _))| ≤ _
      rw [heq, heq]
      exact hb.2.2.2

end PathLaws
