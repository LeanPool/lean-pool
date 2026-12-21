/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-!
# Coordinate independence under joint weak limits

Finite dependent products preserve weak convergence of their factors.
When joint laws eventually factor into their coordinate marginals,
uniqueness of the weak limit gives the same factorization for the limit law.
-/

public section

namespace KPZDirectedLandscape.FieldProbability

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- Independent coordinates remain independent under a joint weak limit. -/
theorem iIndepFun_eval_of_probabilityMeasure_tendsto {ι : Type*} [Finite ι]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, TopologicalSpace.MetrizableSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X
      i)]
    {μ : ℕ → ProbabilityMeasure (∀ i, X i)} {ν : ProbabilityMeasure (∀ i, X i)}
    (hμ : Tendsto μ atTop (𝓝 ν))
    (hIndep : ∀ᶠ n in atTop,
      iIndepFun (fun i (x : ∀ i, X i) => x i) (μ n : Measure (∀ i, X i))) :
    iIndepFun (fun i (x : ∀ i, X i) => x i) (ν : Measure (∀ i, X i)) := by
  let : Fintype ι := Fintype.ofFinite ι
  let marginals (ρ : ProbabilityMeasure (∀ i, X i)) (i : ι) : ProbabilityMeasure (X i) :=
    ρ.map (fun x ↦ x i)
  have indep_iff (ρ : ProbabilityMeasure (∀ i, X i)) :
      iIndepFun (fun i (x : ∀ i, X i) ↦ x i) (ρ : Measure (∀ i, X i)) ↔
        ρ = ProbabilityMeasure.pi (marginals ρ) := by
    have hEval (i : ι) : AEMeasurable (fun x : ∀ j, X j ↦ x i) (ρ : Measure (∀ j, X j)) :=
      (measurable_pi_apply i).aemeasurable
    rw [iIndepFun_iff_map_fun_eq_pi_map hEval]
    change (ρ : Measure (∀ i, X i)).map id = _ ↔ _
    rw [Measure.map_id]
    constructor
    · intro h
      apply ProbabilityMeasure.toMeasure_injective
      simpa only [ProbabilityMeasure.toMeasure_pi, marginals, ProbabilityMeasure.toMeasure_map]
        using h
    · intro h
      simpa only [ProbabilityMeasure.toMeasure_pi, marginals, ProbabilityMeasure.toMeasure_map]
        using congrArg (fun η : ProbabilityMeasure (∀ i, X i) ↦ (η : Measure (∀ i, X i))) h
  have hMarginals : Tendsto (fun n ↦ marginals (μ n)) atTop (𝓝 (marginals ν)) :=
    tendsto_pi_nhds.mpr fun i ↦
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν hμ (continuous_apply i)
  have hProduct : Tendsto (fun n ↦ ProbabilityMeasure.pi (marginals (μ n))) atTop
      (𝓝 (ProbabilityMeasure.pi (marginals ν))) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp hMarginals
  have hEq : μ =ᶠ[atTop] fun n ↦ ProbabilityMeasure.pi (marginals (μ n)) :=
    hIndep.mono fun n hn ↦ (indep_iff (μ n)).mp hn
  exact (indep_iff ν).mpr (tendsto_nhds_unique (hμ.congr' hEq) hProduct)

end KPZDirectedLandscape.FieldProbability
