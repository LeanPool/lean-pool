/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoPositiveTime
public import LeanPool.C187.C187FreeHeatDensity
public import LeanPool.C187.C187PhysicalCutoffWeakBridge

/-! Integrability of the absolute physical pair field against a positive-time
free Gaussian, directly from the Kato condition. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace C187.PassB

theorem integrable_pairPotential_configFreeLaw {L : ℕ} {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (a : KatoConfiguration L) {s : ℝ} (hs : 0 < s) :
    Integrable (pairPotential w) (configFreeLaw a s.toNNReal) := by
  classical
  obtain ⟨B, hB, hbound⟩ := uniform_pairHeatAverage_at_positive_times hw hKato hs
  refine ⟨(measurable_pairPotential hw).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [Real.eNorm_eq_ofReal_abs]
  have hterm (p : Fin L × Fin L) (_hp : p ∈ labeledPairs L) :
      Measurable (fun x : KatoConfiguration L => ENNReal.ofReal |w (x p.1 - x p.2)|) :=
    (continuous_abs.measurable.comp (hw.comp ((measurable_pi_apply p.1).sub
      (measurable_pi_apply p.2)))).ennreal_ofReal
  calc
    _ ≤ ∫⁻ x, ∑ p ∈ labeledPairs L, ENNReal.ofReal |w (x p.1 - x p.2)|
        ∂configFreeLaw a s.toNNReal := by
      refine lintegral_mono fun x => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ p ∈ labeledPairs L, pairHeatAverage w s (a p.1 - a p.2) := by
      rw [lintegral_finsetSum _ hterm]
      refine Finset.sum_congr rfl fun p hp => ?_
      exact configFreeLaw_pairHeatAverage hw a hs (ne_of_lt (Finset.mem_filter.mp hp).2)
    _ ≤ ∑ _p ∈ labeledPairs L, B := Finset.sum_le_sum fun p _ => hbound s le_rfl _
    _ < ∞ := ENNReal.sum_lt_top.mpr fun _ _ => hB

end C187.PassB


namespace C187.PassB

open ProbabilityTheory

attribute [local irreducible] configFreeLaw configFreeDensity in
theorem integrable_centerFreeDensity_mul_abs_configurationPairWeight {N M : ℕ}
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun y : Configuration N M =>
      (configFreeDensity s 0 (labeledPositions y)).toReal * |configurationPairWeight w y|) := by
  let Z := KatoConfiguration (N + M)
  let d : Z → ℝ≥0∞ := configFreeDensity s 0
  have hparam : Measurable (fun a : Z => (s, ((0 : Z), a))) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hd : Measurable d :=
    (measurable_configFreeDensity (N + M)).comp hparam
  have hdt : ∀ᵐ y ∂(volume : Measure Z), d y < ∞ :=
    ae_of_all _ (fun _ => by unfold d configFreeDensity; exact ENNReal.ofReal_lt_top)
  have hi := integrable_pairPotential_configFreeLaw hw hKato (0 : Z) hs
  rw [configFreeLaw_eq_density _ hs] at hi
  have hDensity := ((integrable_withDensity_iff_integrable_smul' hd hdt).mp hi).abs
  have h := (measurePreserving_labeledPositions (N := N)
      (M := M)).integrable_comp_of_integrable hDensity
  simpa only [Function.comp_def, smul_eq_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
    configurationPairWeight, d] using h

end C187.PassB
