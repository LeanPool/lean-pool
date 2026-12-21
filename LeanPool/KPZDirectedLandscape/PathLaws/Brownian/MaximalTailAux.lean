/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.Provider.MaximumMoment
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Probability.GaussianAbsoluteMoments
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Probability.Moments.Basic

/-! # Auxiliary path-law and tail comparisons for BI-2.2 and BI-4.5 -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

/-- Coordinate almost-everywhere measurability gives path measurability;
the path-law adapter used in BI-2.2 and BI-4.5. -/
theorem brownian_continuousPath_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : Ω → C(ℝ≥0, ℝ))
    (hB : IsBrownianReal (fun u ω => B ω u) μ) : AEMeasurable B μ :=
  aemeasurable_continuousMap_of_eval fun u => hB.toIsPreBrownianReal.aemeasurable u

/-- Mapping a continuous Brownian process to path space preserves Brownian laws;
the reflection adapter in BI-2.2. -/
theorem brownian_continuousPath_map
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : Ω → C(ℝ≥0, ℝ))
    (hB : IsBrownianReal (fun u ω => B ω u) μ) :
    IsBrownianReal (fun u w => w u) (μ.map B) := by
  have hm := brownian_continuousPath_aemeasurable μ B hB
  refine ⟨⟨fun I => ?_⟩, Filter.Eventually.of_forall fun w => w.continuous⟩
  have hI : Measurable (fun w : C(ℝ≥0, ℝ) => I.restrict (fun u => w u)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval (i : ℝ≥0)
  refine ⟨hI.aemeasurable, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hI.aemeasurable hm]
  exact (hB.toIsPreBrownianReal.hasLaw I).map_eq

/-- Reflection for either sign bounds the absolute maximum tail by twice
the terminal absolute tail, as used in BI-2.2 and BI-4.5. -/
theorem brownian_abs_max_le_two_terminal
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → C(ℝ≥0, ℝ))
    (hB : IsBrownianReal (fun u ω => B ω u) μ)
    (T : ℝ≥0) (hT : 0 < T) (a : ℝ) (ha : 0 < a) :
    μ {ω | a ≤ ‖(B ω).restrict (Icc 0 T)‖} ≤
      2 * μ {ω | a ≤ |B ω T|} := by
  have hm := brownian_continuousPath_aemeasurable μ B hB
  let W : ProbabilityMeasure C(ℝ≥0, ℝ) := ⟨μ.map B, inferInstance⟩
  have hW := brownian_continuousPath_map μ B hB
  have hmneg : Measurable (fun w : C(ℝ≥0, ℝ) => -w) := by fun_prop
  let Wneg : ProbabilityMeasure C(ℝ≥0, ℝ) := W.map (fun w => -w)
  have hWneg : IsBrownianReal (fun u w => w u) (Wneg : Measure C(ℝ≥0, ℝ)) := by
    refine ⟨⟨fun I => ?_⟩, Filter.Eventually.of_forall fun w => w.continuous⟩
    have hI : Measurable (fun w : C(ℝ≥0, ℝ) => I.restrict (fun u => w u)) :=
      Measurable.of_eval fun i => ContinuousMap.measurable_eval (i : ℝ≥0)
    refine ⟨hI.aemeasurable, ?_⟩
    change ((W : Measure C(ℝ≥0, ℝ)).map (fun w => -w)).map _ = _
    rw [Measure.map_map hI hmneg]
    exact (hW.neg.toIsPreBrownianReal.hasLaw I).map_eq
  have hnegmap (A : Set C(ℝ≥0, ℝ)) :
      (Wneg : Measure C(ℝ≥0, ℝ)) A = (W : Measure C(ℝ≥0, ℝ))
        ((fun w : C(ℝ≥0, ℝ) => -w) ⁻¹' A) :=
    (Homeomorph.neg C(ℝ≥0, ℝ)).measurableEmbedding.map_apply _ A
  have hneg := brownian_reflection_principle_provider Wneg hWneg T hT a ha
  simp only [hnegmap, Set.preimage_ofPred_eq, ContinuousMap.neg_apply] at hneg
  have hevent : {w : C(ℝ≥0, ℝ) | a ≤ ‖w.restrict (Icc 0 T)‖} =
      {w | ∃ u ≤ T, a ≤ w u} ∪ {w | ∃ u ≤ T, a ≤ -w u} := by
    ext w
    exact continuousPath_abs_max_ge_iff w T a
  have hdis : Disjoint {w : C(ℝ≥0, ℝ) | a ≤ w T} {w | a ≤ -w T} := by
    rw [Set.disjoint_left]
    intro w hw hw'
    change a ≤ w T at hw
    change a ≤ -w T at hw'
    linarith only [hw, hw', ha]
  have hterminal : {w : C(ℝ≥0, ℝ) | a ≤ |w T|} =
      {w | a ≤ w T} ∪ {w | a ≤ -w T} := by
    ext w
    change a ≤ |w T| ↔ a ≤ w T ∨ a ≤ -w T
    exact le_abs
  have htail : (W : Measure C(ℝ≥0, ℝ)) {w | a ≤ ‖w.restrict (Icc 0 T)‖} ≤
      2 * (W : Measure C(ℝ≥0, ℝ)) {w | a ≤ |w T|} := by
    rw [hevent, hterminal, measure_union hdis
      (measurableSet_le measurable_const (ContinuousMap.measurable_eval T).neg)]
    calc
      _ ≤ (W : Measure C(ℝ≥0, ℝ)) {w | ∃ u ≤ T, a ≤ w u} +
          (W : Measure C(ℝ≥0, ℝ)) {w | ∃ u ≤ T, a ≤ -w u} := measure_union_le _ _
      _ = 2 * (W : Measure C(ℝ≥0, ℝ)) {w | a ≤ w T} +
          2 * (W : Measure C(ℝ≥0, ℝ)) {w | a ≤ -w T} := by
        rw [brownian_reflection_principle_provider W hW T hT a ha, hneg]
      _ = _ := (mul_add _ _ _).symm
  -- Pull the two measurable events back to the original probability space.
  change (μ.map B) _ ≤ 2 * (μ.map B) _ at htail
  rw [Measure.map_apply_of_aemeasurable hm
      (measurableSet_le measurable_const
        (ContinuousMap.continuous_restrict (Icc 0 T)).norm.measurable),
    Measure.map_apply_of_aemeasurable hm
      (measurableSet_le measurable_const (by simpa only [Real.norm_eq_abs] using
        (ContinuousMap.measurable_eval (Y := ℝ) T).norm))] at htail
  exact htail

/-- Gaussian endpoint absolute exponential moments used in BI-4.5. -/
theorem brownian_terminal_exp_abs
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : Ω → C(ℝ≥0, ℝ))
    (hB : IsBrownianReal (fun u ω => B ω u) μ) (T : ℝ≥0) (b : ℝ) :
    Integrable (fun ω => Real.exp (b * |B ω T|)) μ ∧
      (∫ ω, Real.exp (b * |B ω T|) ∂μ) ≤
        2 * Real.exp (b ^ 2 * (T : ℝ) / 2) := by
  -- Transfer the shared centered Gaussian bound through the endpoint law.
  have hl := hB.toIsPreBrownianReal.hasLaw_eval T
  have hg := GaussianAnalysis.integral_exp_mul_abs_gaussianReal_le T b
  refine ⟨hl.integrable_comp hg.1, ?_⟩
  have he := hl.integral_comp (f := fun z : ℝ => Real.exp (b * |z|)) (by fun_prop)
  change (∫ ω, Real.exp (b * |B ω T|) ∂μ) = _ at he
  rw [he]
  simpa only [mul_comm (T : ℝ) (b ^ 2)] using hg.2

/-- Layer cake transfers a factor-two tail bound to the integral;
the comparison step in BI-4.5. -/
theorem integrable_le_two_of_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (htail : ∀ a : ℝ, 0 < a → μ {ω | a ≤ f ω} ≤ 2 * μ {ω | a ≤ g ω})
    (hint : Integrable g μ) :
    Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ 2 * ∫ ω, g ω ∂μ := by
  have hlin : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≤
      2 * ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ := by
    rw [lintegral_eq_lintegral_meas_le μ (Filter.Eventually.of_forall hf0) hf,
      lintegral_eq_lintegral_meas_le μ (Filter.Eventually.of_forall hg0) hg,
      ← lintegral_const_mul' 2 _ (by norm_num)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact htail a ha
  have hfinite : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) < ∞ :=
    lt_of_le_of_lt hlin (ENNReal.mul_lt_top (by norm_num)
      ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hg0)).1 hint.2))
  have hfi : Integrable f μ := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0)).2 hfinite⟩
  refine ⟨hfi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf0),
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hg0),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (integral_nonneg hg0))).1 hlin

/-- Equal-weight Jensen bounds an exponential of a sum by an average;
the finite-coordinate moment step of BI-4.8. -/
theorem exp_sum_le_average {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) :
    Real.exp (∑ i, z i) ≤ (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, Real.exp ((Fintype.card ι : ℝ) * z i) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  have h := convexOn_exp.map_sum_le (t := Finset.univ)
    (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i => (Fintype.card ι : ℝ) * z i)
    (fun _ _ => inv_nonneg.mpr hn.le) hw (fun _ _ => mem_univ _)
  simpa only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul,
    ← Finset.mul_sum] using h

end PathLaws
