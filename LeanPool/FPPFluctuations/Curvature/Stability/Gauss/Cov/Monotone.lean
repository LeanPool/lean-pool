/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Cov.TwoSample
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Lower bounds on covariance with the Gaussian coordinate for monotone functions. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem gaussian_covariance_two_sample (u : ℝ → ℝ) (hu : Monotone u) (A : ℝ)
    (huA : ∀ x, |u x| ≤ A) :
    (∫ x, u x * x ∂gaussianReal 0 1) =
      (1 / 2) * ∫ z : ℝ × ℝ, (u z.1 - u z.2) * (z.1 - z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
    Integrable (fun z : ℝ × ℝ => (u z.1 - u z.2) * (z.1 - z.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let μ := gaussianReal 0 1
  have hU : MemLp u 2 μ := MemLp.of_bound hu.measurable.aestronglyMeasurable A
    (Eventually.of_forall huA)
  have hX : MemLp id 2 μ := memLp_id_gaussianReal' 2 (by norm_num)
  constructor
  · have hcov := covariance_eq_half_integral_prod μ u id hU hX
    rw [covariance_eq_sub hU hX, show (∫ x, id x ∂μ) = 0 from integral_id_gaussianReal,
      mul_zero, sub_zero] at hcov
    exact hcov
  · exact ((hU.comp_fst μ).sub (hU.comp_snd μ)).integrable_mul
      ((hX.comp_fst μ).sub (hX.comp_snd μ))

private theorem monotone_difference_product_nonneg (u : ℝ → ℝ) (hu : Monotone u) (x y : ℝ) :
    0 ≤ (u x - u y) * (x - y) := by
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hu h)) (sub_nonpos.mpr h)
  · exact mul_nonneg (sub_nonneg.mpr (hu h)) (sub_nonneg.mpr h)

theorem integral_mul_id_gaussianReal_nonneg (u : ℝ → ℝ) (hu : Monotone u) (A : ℝ)
    (huA : ∀ x, |u x| ≤ A) :
    0 ≤ ∫ x, u x * x ∂gaussianReal 0 1 := by
  rw [(gaussian_covariance_two_sample u hu A huA).1]
  exact mul_nonneg (by norm_num) (integral_nonneg fun z =>
    monotone_difference_product_nonneg u hu z.1 z.2)

private theorem gaussian_tail_symm (M : ℝ) :
    (gaussianReal 0 1).real (Iic (-M)) = (gaussianReal 0 1).real (Ici M) := by
  have h := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero, Measure.ext_iff] at h
  have heq := h (Ici M) measurableSet_Ici
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici,
    show (fun x : ℝ => -x) ⁻¹' Ici M = Iic (-M) by
      ext x
      change M ≤ -x ↔ x ≤ -M
      constructor <;> intro hx <;> linarith only [hx]] at heq
  exact congrArg ENNReal.toReal heq

theorem le_integral_mul_id_gaussianReal (u : ℝ → ℝ) (hu : Monotone u) (A : ℝ)
    (huA : ∀ x, |u x| ≤ A) (M₀ : ℝ) (hM₀ : 0 ≤ M₀)
    (hup : ∀ x, M₀ ≤ x → 1 / 2 ≤ u x) (hlo : ∀ x, x ≤ -M₀ → u x ≤ -1 / 2) :
    2 * M₀ * ((gaussianReal 0 1).real (Set.Ici M₀)) ^ 2 ≤
      ∫ x, u x * x ∂gaussianReal 0 1 := by
  rcases hM₀.eq_or_lt with he | hp
  · simpa only [← he, mul_zero, zero_mul] using integral_mul_id_gaussianReal_nonneg u hu A huA
  let μ := gaussianReal 0 1
  let R := Ici M₀ ×ˢ Iic (-M₀)
  let T := Iic (-M₀) ×ˢ Ici M₀
  let f := fun z : ℝ × ℝ => (u z.1 - u z.2) * (z.1 - z.2)
  have hR : MeasurableSet R := measurableSet_Ici.prod measurableSet_Iic
  have hT : MeasurableSet T := measurableSet_Iic.prod measurableSet_Ici
  have hdis : Disjoint R T := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    have h₁ : M₀ ≤ z.1 := hz.1
    have h₂ : z.1 ≤ -M₀ := hz'.1
    linarith only [hp, h₁, h₂]
  have hbound {x y : ℝ} (hx : M₀ ≤ x) (hy : y ≤ -M₀) :
      2 * M₀ ≤ (u x - u y) * (x - y) := by
    have h₁ : 1 ≤ u x - u y := by linarith only [hup x hx, hlo y hy]
    have h₂ : 2 * M₀ ≤ x - y := by linarith only [hx, hy]
    calc
      2 * M₀ = 1 * (2 * M₀) := (one_mul _).symm
      _ ≤ (u x - u y) * (x - y) :=
        mul_le_mul h₁ h₂ (by positivity) (zero_le_one.trans h₁)
  have hle : (R ∪ T).indicator (fun _ => 2 * M₀) ≤ f := by
    intro z
    by_cases hz : z ∈ R ∪ T
    · rw [indicator_of_mem hz]
      rcases hz with hz | hz
      · exact hbound hz.1 hz.2
      · have hb := hbound hz.2 hz.1
        dsimp [f]
        convert hb using 1
        ring
    · rw [indicator_of_notMem hz]
      exact monotone_difference_product_nonneg u hu z.1 z.2
  obtain ⟨hcov, hf⟩ := gaussian_covariance_two_sample u hu A huA
  have hi := integral_mono ((integrable_const (2 * M₀)).indicator (hR.union hT)) hf hle
  rw [integral_indicator_const _ (hR.union hT), measureReal_union hdis hT] at hi
  change ((μ.prod μ).real (Ici M₀ ×ˢ Iic (-M₀)) +
    (μ.prod μ).real (Iic (-M₀) ×ˢ Ici M₀)) * (2 * M₀) ≤ ∫ z, f z ∂(μ.prod μ) at hi
  simp only [measureReal_prod_prod] at hi
  have hsym : μ.real (Iic (-M₀)) = μ.real (Ici M₀) := gaussian_tail_symm M₀
  rw [hsym] at hi
  rw [hcov]
  change 2 * M₀ * (μ.real (Ici M₀)) ^ 2 ≤ (1 / 2) * ∫ z, f z ∂(μ.prod μ)
  linarith only [hi]

end FPPCurvature
