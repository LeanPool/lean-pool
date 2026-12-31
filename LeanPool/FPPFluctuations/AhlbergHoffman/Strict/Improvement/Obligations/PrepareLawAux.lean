/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Helpers for `prepare_law`

The mixed configuration `mixConfig E ω ω'` of two independent iid configurations has the iid law
again
(`measurePreserving_mixConfig`), and independently of a third coordinate the map
`(ω, (a, ω')) ↦ (mixConfig E ω ω', a)` is measure preserving
(`measurePreserving_mixConfig_prod`). The world law restricted to one label is handled by the
marginal map
`measurePreserving_eval_prod_infinitePi`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

theorem mixConfig_of_mem {E : Set Edge} {e : Edge} (h : e ∈ E) (ω ω' : Config) :
    mixConfig E ω ω' e = ω e := by
  simp [mixConfig, h]

theorem mixConfig_of_not_mem {E : Set Edge} {e : Edge} (h : e ∉ E) (ω ω' : Config) :
    mixConfig E ω ω' e = ω' e := by
  simp [mixConfig, h]

theorem measurable_mixConfig (E : Set Edge) :
    Measurable (fun q : Config × Config => mixConfig E q.1 q.2) := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases h : e ∈ E
  · simp only [mixConfig_of_mem h]
    exact (measurable_pi_apply e).comp measurable_fst
  · simp only [mixConfig_of_not_mem h]
    exact (measurable_pi_apply e).comp measurable_snd

/-- An iid configuration law is the infinite product of its one-edge law. -/
theorem eq_infinitePi_of_isIIDWeights {P : Measure Config}
    {F : Measure ℝ≥0} (hPF : IsIIDWeights P F) :
    P = Measure.infinitePi (fun _ : Edge => F) := by
  have h := hPF.1.hasLaw_infinitePi (μ := fun _ : Edge => F) hPF.2 measurable_id.aemeasurable
  simpa using h.map_eq

/-- The mixture of two independent iid configurations along a fixed edge set has the iid law. -/
theorem measurePreserving_mixConfig {P : Measure Config}
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (E : Set Edge) :
    MeasurePreserving (fun q : Config × Config => mixConfig E q.1 q.2) (P.prod P) P := by
  classical
  have hP := eq_infinitePi_of_isIIDWeights hPF
  refine ⟨measurable_mixConfig E, ?_⟩
  rw [hP]
  refine Measure.eq_infinitePi (fun _ : Edge => F) fun s t ht => ?_
  rw [Measure.map_apply (measurable_mixConfig E) (MeasurableSet.pi s.countable_toSet ht)]
  have hpre : (fun q : Config × Config => mixConfig E q.1 q.2) ⁻¹' (Set.pi (↑s) t) =
      (Set.pi (↑(s.filter (· ∈ E))) t) ×ˢ (Set.pi (↑(s.filter (· ∉ E))) t) := by
    ext ⟨ω, ω'⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_filter]
    constructor
    · intro h
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · simpa [mixConfig_of_mem he.2] using h e he.1
      · simpa [mixConfig_of_not_mem he.2] using h e he.1
    · rintro ⟨h1, h2⟩ e he
      by_cases hE : e ∈ E
      · rw [mixConfig_of_mem hE]
        exact h1 e ⟨he, hE⟩
      · rw [mixConfig_of_not_mem hE]
        exact h2 e ⟨he, hE⟩
  rw [hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ (s := s.filter (· ∈ E)) (fun i hi => ht i (Finset.mem_filter.mp hi).1),
    Measure.infinitePi_pi _ (s := s.filter (· ∉ E)) (fun i hi => ht i (Finset.mem_filter.mp hi).1)]
  exact Finset.prod_filter_mul_prod_filter_not s (· ∈ E) fun e => F (t e)

/-- Mixing the first configuration with an independent copy, independently of a third coordinate. -/
theorem measurePreserving_mixConfig_prod {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (E : Set Edge)
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun q : Config × (α × Config) => (mixConfig E q.1 q.2.2, q.2.1))
      (P.prod (ν.prod P)) (P.prod ν) := by
  have h1 : MeasurePreserving (fun q : Config × (α × Config) => (q.1, (q.2.2, q.2.1)))
      (P.prod (ν.prod P)) (P.prod (P.prod ν)) :=
    (MeasurePreserving.id P).prod Measure.measurePreserving_swap
  have h2 : MeasurePreserving (fun q : Config × (Config × α) => ((q.1, q.2.1), q.2.2))
      (P.prod (P.prod ν)) ((P.prod P).prod ν) :=
    (measurePreserving_prodAssoc P P ν).symm
  have h3 : MeasurePreserving (fun q : (Config × Config) × α => (mixConfig E q.1.1 q.1.2, q.2))
      ((P.prod P).prod ν) (P.prod ν) :=
    (measurePreserving_mixConfig hPF E).prod (MeasurePreserving.id ν)
  exact h3.comp (h2.comp h1)

/-- The marginal on one coordinate of a product of an independent first factor and an infinite
product.
-/
theorem measurePreserving_eval_prod_infinitePi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Λ : Type*} {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] (l : Λ) :
    MeasurePreserving (fun x : Ω × (Λ → β) => (x.1, x.2 l))
      (P.prod (Measure.infinitePi fun _ : Λ => ν)) (P.prod ν) :=
  (MeasurePreserving.id P).prod (measurePreserving_eval_infinitePi (fun _ : Λ => ν) l)

end AhlbergHoffman.Strict.Improvement
