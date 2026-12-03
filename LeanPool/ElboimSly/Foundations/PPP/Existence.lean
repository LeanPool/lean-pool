/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Law
public import LeanPool.ElboimSly.Foundations.PPP.Finite

/-!
# Existence of Poisson point processes
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ElboimSly

universe u v

/-- Tau Ceti's Poisson random measure satisfies the extended-count formulation. -/
theorem IsPoissonPointProcess.of_poissonRandomMeasure {Ω : Type u} {S : Type v}
    [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {N : Ω → Measure S}
    {μ : Measure S} (h : TauCeti.Probability.IsPoissonRandomMeasure P N μ) :
    IsPoissonPointProcess N μ P := by
  let := h.isProbabilityMeasure
  refine ⟨h.measurable, ?_, ?_⟩
  · intro A hA
    by_cases hμ : μ A = ∞
    · simpa only [extPoissonMeasure, ite_eq_left hμ] using
        (hasLaw_dirac_of_ae_eq (h.ae_eq_top hA hμ)).map_eq
    · simpa only [extPoissonMeasure, ite_eq_right hμ] using
        (h.hasLaw hA (lt_top_iff_ne_top.mpr hμ)).map_eq
  · intro n A hA hd
    exact (h.hasLaw_eval_pi hA hd).map_eq

/-- Construct a Poisson point process with paths finite on the cells of the intensity partition. -/
theorem exists_isPoissonPointProcess {S : Type u} [MeasurableSpace S] (μ : Measure S)
    [SigmaFinite μ] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → Measure S),
      IsProbabilityMeasure P ∧ IsPoissonPointProcess N μ P ∧ ∀ ω, N ω ∈ lfSet μ := by
  let h := Measure.isPoissonRandomMeasure_poissonLaw μ
  exact ⟨Measure S, inferInstance, μ.poissonLaw, tau μ, h.isProbabilityMeasure,
    (IsPoissonPointProcess.of_poissonRandomMeasure h).tau_comp, tau_mem_lfSet μ⟩

end ElboimSly

end
