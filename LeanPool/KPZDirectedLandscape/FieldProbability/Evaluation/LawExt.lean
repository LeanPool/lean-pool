/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.FieldProbability.Evaluation.Marginal

import LeanPool.KPZDirectedLandscape.FieldProbability.Evaluation.DenseBorel
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! A continuous field's law is determined by finite evaluations on a dense set. -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZDirectedLandscape.FieldProbability

/-- Finite joint evaluation laws on a dense set determine the law of a continuous real field. -/
theorem eq_of_fieldMarginal_eq_on_dense {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] {D : Set X} (hD : Dense D)
    {μ ν : ProbabilityMeasure C(X, ℝ)}
    (h : ∀ (m : ℕ) (a : Fin m → D),
      fieldMarginal (fun i => (a i : X)) μ = fieldMarginal (fun i => (a i : X)) ν) :
    μ = ν := by
  classical
  obtain ⟨D₀, hSubset, _, _, hBorel⟩ := exists_countable_dense_field_eval_generators hD
  let restrict : C(X, ℝ) → (D₀ → ℝ) := fun f x => f x
  let cylinders := measurableCylinders (fun _ : D₀ => ℝ)
  have hGenerate : (inferInstance : MeasurableSpace C(X, ℝ)) =
      MeasurableSpace.generateFrom (preimage restrict '' cylinders) := by
    change borel C(X, ℝ) = _
    rw [hBorel, ← generateFrom_measurableCylinders,
      MeasurableSpace.comap_generateFrom]
  have hPi : IsPiSystem (preimage restrict '' cylinders) := by
    rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ _
    exact ⟨S ∩ T, inter_mem_measurableCylinders hS hT, preimage_inter⟩
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite _ hGenerate hPi ?_ (by simp)
  rintro _ ⟨T, hT, rfl⟩
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders T).mp hT
  let e := Fintype.equivFin (↥I)
  let a : Fin (Fintype.card (↥I)) → D := fun i =>
    ⟨(e.symm i : D₀), hSubset (e.symm i : D₀).property⟩
  let reorder : (Fin (Fintype.card (↥I)) → ℝ) → (I → ℝ) := fun v j => v (e j)
  have hBase : MeasurableSet (reorder ⁻¹' S) :=
    hS.preimage (Measurable.of_eval fun j => measurable_pi_apply (e j))
  have hCylinder : restrict ⁻¹' cylinder I S =
      (fun (f : C(X, ℝ)) i => f (a i : X)) ⁻¹' (reorder ⁻¹' S) := by
    ext f
    change (fun j : I => f (j : D₀)) ∈ S ↔ (fun j : I => f (a (e j) : X)) ∈ S
    simp only [a, Equiv.symm_apply_apply]
  rw [hCylinder, ← Measure.map_apply (measurable_fieldMarginal_eval _) hBase,
    ← Measure.map_apply (measurable_fieldMarginal_eval _) hBase,
    ← toMeasure_fieldMarginal, ← toMeasure_fieldMarginal, h _ a]

end KPZDirectedLandscape.FieldProbability
