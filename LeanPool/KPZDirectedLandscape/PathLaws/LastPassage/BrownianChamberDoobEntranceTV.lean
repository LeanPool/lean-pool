/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobEntrance

/-! # Uniform comparison of Brownian chamber entrance laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace PathLaws

/-- The bounded-test comparison follows from the exact density maps
`brownianChamberDoobKernel_map`, `brownianChamberEntranceMeasure_map` and the
L¹ estimate `gaussian_chamber_entrance_l1`. -/
theorem brownianChamberDoobKernel_spaced_uniform_bound {n : ℕ} {t : ℝ≥0}
    (ht : 0 < t) (ε : {ε : ℝ // 0 < ε}) (f : BrownianChamber n → ℝ)
    (hf : Measurable f) (hbound : ∀ y, ‖f y‖ ≤ 1) :
    Integrable f (brownianChamberEntranceMeasure n t) ∧
    Integrable f (brownianChamberDoobKernel t
      ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩) ∧
    IntegrableOn (fun y : Fin n → ℝ =>
      |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε.val * (i : ℝ)) t (y j)).det *
          (Matrix.vandermonde y).det /
          (Matrix.vandermonde (fun i : Fin n => ε.val * (i : ℝ))).det -
        (∏ j : Fin n, gaussianPDFReal 0 t (y j)) * (Matrix.vandermonde y).det *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ))))|)
      {y | StrictMono y} ∧
    |(∫ y, f y ∂brownianChamberDoobKernel t
      ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩) -
      (∫ y, f y ∂brownianChamberEntranceMeasure n t)| ≤
      ∫ y in {y : Fin n → ℝ | StrictMono y},
      |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε.val * (i : ℝ)) t (y j)).det *
          (Matrix.vandermonde y).det /
          (Matrix.vandermonde (fun i : Fin n => ε.val * (i : ℝ))).det -
        (∏ j : Fin n, gaussianPDFReal 0 t (y j)) * (Matrix.vandermonde y).det *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ))))| := by
  let D := fun y : Fin n → ℝ =>
    (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε.val * (i : ℝ)) t (y j)).det *
      (Matrix.vandermonde y).det /
      (Matrix.vandermonde (fun i : Fin n => ε.val * (i : ℝ))).det
  let L := fun y : Fin n → ℝ =>
    (∏ j : Fin n, gaussianPDFReal 0 t (y j)) * (Matrix.vandermonde y).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ))))
  let μ := (volume : Measure (Fin n → ℝ)).restrict {y | StrictMono y}
  let P := brownianChamberDoobKernel t
    ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩
  let Q := brownianChamberEntranceMeasure n t
  let : IsProbabilityMeasure Q := brownianChamberEntranceMeasure_isProbabilityMeasure n t ht
  let : IsMarkovKernel (brownianChamberDoobKernel (n := n) t) :=
    brownianChamberDoobKernel_isMarkov t
  -- Extend the test to the ambient space, preserving its bound.
  let F : (Fin n → ℝ) → ℝ := Function.extend Subtype.val f (fun _ => 0)
  have hF : Measurable F :=
    (MeasurableEmbedding.subtypeVal (measurableSet_brownian_chamber n)).measurable_extend
      hf measurable_const
  have hFeq (x : BrownianChamber n) : F x.val = f x :=
    Subtype.val_injective.extend_apply f (fun _ => 0) x
  have hFb (y : Fin n → ℝ) : ‖F y‖ ≤ 1 := by
    by_cases hy : StrictMono y
    · rw [hFeq ⟨y, hy⟩]
      exact hbound ⟨y, hy⟩
    · dsimp only [F]
      rw [Function.extend_apply' f (fun _ => 0) y (by
        rintro ⟨x, hx⟩
        exact hy (hx ▸ x.property))]
      simp only [norm_zero, zero_le_one]
  have hD : Integrable D μ := (integral_spaced_gaussian_chamber_eq_one (n := n) ht ε.property).1
  have hL : Integrable L μ := (gaussian_chamber_entrance_l1 (n := n) ht).1
  have hFD : Integrable (fun y => F y * D y) μ :=
    hD.bdd_mul hF.aestronglyMeasurable (Filter.Eventually.of_forall hFb)
  have hFL : Integrable (fun y => F y * L y) μ :=
    hL.bdd_mul hF.aestronglyMeasurable (Filter.Eventually.of_forall hFb)
  have hP : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hbound)
  have hQ : Integrable f Q := Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hbound)
  refine ⟨hQ, hP, (gaussian_chamber_entrance_l1 (n := n) ht).2.2.2 ε.val ε.property, ?_⟩
  -- Transfer the two integrals to the same restricted ambient volume.
  have transfer (ν : Measure (BrownianChamber n)) (ρ : (Fin n → ℝ) → ℝ)
      (hρ : Integrable ρ μ) (hpos : ∀ y, StrictMono y → 0 ≤ ρ y)
      (hmap : ν.map Subtype.val =
        ((volume : Measure (Fin n → ℝ)).withDensity (fun y => ENNReal.ofReal (ρ y))).restrict
          {y | StrictMono y}) :
      (∫ x, f x ∂ν) = ∫ y, F y * ρ y ∂μ := by
    have heq : (∫ x, f x ∂ν) = ∫ x, F x.val ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => (hFeq x).symm)
    rw [heq, ← integral_map measurable_subtypeVal.aemeasurable hF.aestronglyMeasurable,
      hmap, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
        hρ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) F
        (measurableSet_brownian_chamber n)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_brownian_chamber n)] with y hy
    simp only [ENNReal.toReal_ofReal (hpos y hy), smul_eq_mul, mul_comm]
  have hPeq := transfer P D hD (fun y hy => spaced_gaussian_chamber_density_nonneg ht ε.property y
      hy)
    (brownianChamberDoobKernel_map t ht _)
  have hQeq := transfer Q L hL (gaussian_chamber_entrance_nonneg ht)
    (brownianChamberEntranceMeasure_map n t)
  -- Subtract the densities, then bound the error integral using |F| ≤ 1.
  rw [hPeq, hQeq, ← integral_sub hFD hFL]
  change |∫ y, (F y * D y - F y * L y) ∂μ| ≤ ∫ y, |D y - L y| ∂μ
  calc
    |∫ y, (F y * D y - F y * L y) ∂μ| ≤
        ∫ y, |F y * D y - F y * L y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, |D y - L y| ∂μ := by
      apply integral_mono_ae (hFD.sub hFL).abs
        ((gaussian_chamber_entrance_l1 (n := n) ht).2.2.2 ε.val ε.property)
      filter_upwards with y
      change |F y * D y - F y * L y| ≤ |D y - L y|
      rw [← mul_sub, abs_mul]
      calc
        |F y| * |D y - L y| ≤ 1 * |D y - L y| :=
          mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hFb y) (abs_nonneg _)
        _ = |D y - L y| := one_mul _

/-- The uniform bound from `brownianChamberDoobKernel_spaced_uniform_bound`
converges to zero even for tests chosen separately at each spacing, by
`gaussian_chamber_entrance_l1` (DOV, Section `SS:brownian`). -/
theorem tendsto_brownianChamberDoobKernel_spaced_uniform {n : ℕ} {t : ℝ≥0}
    (ht : 0 < t) (f : {ε : ℝ // 0 < ε} → BrownianChamber n → ℝ)
    (hf : ∀ ε, Measurable (f ε)) (hbound : ∀ ε y, ‖f ε y‖ ≤ 1) :
    (∀ ε, Integrable (f ε) (brownianChamberEntranceMeasure n t)) ∧
    (∀ ε, Integrable (f ε) (brownianChamberDoobKernel t
      ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩)) ∧
    Filter.Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
      (∫ y, f ε y ∂brownianChamberDoobKernel t
        ⟨fun i : Fin n => ε.val * (i : ℝ), strictMono_spaced_start ε.property⟩) -
      (∫ y, f ε y ∂brownianChamberEntranceMeasure n t))
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) (nhds 0) := by
  -- The uniform comparison supplies integrability for each test and law.
  refine ⟨fun ε => (brownianChamberDoobKernel_spaced_uniform_bound ht ε (f ε)
    (hf ε) (hbound ε)).1, fun ε => (brownianChamberDoobKernel_spaced_uniform_bound ht ε
    (f ε) (hf ε) (hbound ε)).2.1, ?_⟩
  -- The common L¹ error tends to zero along positive spacings.
  have hlim := (gaussian_chamber_entrance_l1 (n := n) ht).2.2.1.comp
    (Filter.tendsto_comap : Filter.Tendsto (Subtype.val : {ε : ℝ // 0 < ε} → ℝ)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) (nhdsWithin 0 (Set.Ioi 0)))
  -- Apply the same bound to each member of the varying family.
  apply squeeze_zero_norm (fun ε => ?_) hlim
  simpa only [Real.norm_eq_abs, Function.comp_def] using
    (brownianChamberDoobKernel_spaced_uniform_bound ht ε (f ε) (hf ε) (hbound ε)).2.2.2

end PathLaws
