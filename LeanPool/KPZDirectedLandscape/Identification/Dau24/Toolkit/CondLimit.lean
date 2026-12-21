/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Dau24 toolkit: conditioning under maps and increasing limits

* `dau24_cond_map`: conditioning commutes with a measurable map:
  `cond (μ.map Ψ) B = (cond μ (Ψ ⁻¹' B)).map Ψ`.
* `dau24_tendsto_cond_of_monotone`: for an increasing sequence of events of positive mass, the
  conditioned laws converge weakly to the law conditioned on the union.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace KPZIdentification.Dau24.Toolkit

/-- Conditioning commutes with a measurable map. -/
theorem dau24_cond_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    {Ψ : α → β} (hΨ : Measurable Ψ) {B : Set β} (hB : MeasurableSet B) :
    cond (μ.map Ψ) B = (cond μ (Ψ ⁻¹' B)).map Ψ := by
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul, Measure.restrict_map hΨ hB, Measure.map_apply hΨ hB]
  exact hΨ.aemeasurable

/-- The conditioned law `cond μ A` as a probability measure, for `μ` finite and `μ A ≠ 0`. -/
@[expose] noncomputable def dau24CondProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A : Set Ω) (h : μ A ≠ 0) : ProbabilityMeasure Ω :=
  ⟨cond μ A, cond_isProbabilityMeasure h⟩

theorem dau24CondProb_toMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A : Set Ω) (h : μ A ≠ 0) :
    (dau24CondProb μ A h : Measure Ω) = cond μ A := rfl

/-- Laws conditioned on an increasing sequence of events of positive mass converge weakly to the
law conditioned on the union. -/
theorem dau24_tendsto_cond_of_monotone {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (A : ℕ → Set Ω)
    (hA : ∀ k, MeasurableSet (A k)) (hmono : Monotone A) (hpos : ∀ k, μ (A k) ≠ 0)
    (hposU : μ (⋃ k, A k) ≠ 0) :
    Tendsto (fun k => dau24CondProb μ (A k) (hpos k)) atTop
      (𝓝 (dau24CondProb μ (⋃ k, A k) hposU)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro F
  change Tendsto (fun k => ∫ ω, F ω ∂(cond μ (A k))) atTop
    (𝓝 (∫ ω, F ω ∂(cond μ (⋃ k, A k))))
  have hform (B : Set Ω) : (∫ ω, F ω ∂(cond μ B)) = (μ B).toReal⁻¹ * ∫ ω in B, F ω ∂μ := by
    unfold ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  simp_rw [hform]
  apply Tendsto.mul
  · apply Tendsto.inv₀
    · exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
        (tendsto_measure_iUnion_atTop hmono)
    · exact ENNReal.toReal_ne_zero.2 ⟨hposU, measure_ne_top μ _⟩
  · exact tendsto_setIntegral_of_monotone hA hmono (F.integrable μ).integrableOn

end KPZIdentification.Dau24.Toolkit
