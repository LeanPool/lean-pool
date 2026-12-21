/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! # Finite-dimensional laws determine the law of a tuple of continuous paths

Two probability measures on `Fin k → C(ℝ, ℝ)` with the same laws of
`(R_i (y_j))_{i < k, j < m}` for all finite families `y` are equal. -/

public section

open MeasureTheory Set

namespace KPZIdentification.StationaryHorizon

/-- The evaluation of a tuple of paths at finitely many times. -/
@[expose] def tupleEval {k m : ℕ} (y : Fin m → ℝ) (R : Fin k → C(ℝ, ℝ)) : Fin k → Fin m → ℝ :=
  fun i j => R i (y j)

theorem measurable_tupleEval {k m : ℕ} (y : Fin m → ℝ) :
    Measurable (tupleEval (k := k) y) :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
    (ContinuousMap.measurable_eval (y j)).comp (measurable_pi_apply i)

/-- **Finite-dimensional laws determine the law** of a tuple of continuous paths. -/
theorem tuple_measure_ext {k : ℕ} {μ ν : Measure (Fin k → C(ℝ, ℝ))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ (m : ℕ) (y : Fin m → ℝ), μ.map (tupleEval y) = ν.map (tupleEval y)) : μ = ν := by
  classical
  let Φ : (Fin k → C(ℝ, ℝ)) → (Fin k × ℝ → ℝ) := fun R p => R p.1 p.2
  let cyl := measurableCylinders (fun _ : Fin k × ℝ => ℝ)
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun p =>
    (ContinuousMap.measurable_eval p.2).comp (measurable_pi_apply p.1)
  have hgen : (inferInstance : MeasurableSpace (Fin k → C(ℝ, ℝ))) =
      MeasurableSpace.generateFrom (preimage Φ '' cyl) := by
    rw [← MeasurableSpace.comap_generateFrom, generateFrom_measurableCylinders]
    refine le_antisymm ?_ hΦ.comap_le
    change MeasurableSpace.pi ≤ _
    refine iSup_le fun i => ?_
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    refine iSup_le fun x => ?_
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap ((fun g : Fin k × ℝ → ℝ => g (i, x)) ∘ Φ) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (i, x)).comap_le
  have hpi : IsPiSystem (preimage Φ '' cyl) := by
    rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ _
    exact ⟨S ∩ T, inter_mem_measurableCylinders hS hT, preimage_inter⟩
  refine ext_of_generate_finite _ hgen hpi ?_ (by simp)
  rintro _ ⟨T, hT, rfl⟩
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders T).mp hT
  let e := Fintype.equivFin (↥I)
  let y : Fin (Fintype.card ↥I) → ℝ := fun j => (e.symm j : Fin k × ℝ).2
  let reorder : (Fin k → Fin (Fintype.card ↥I) → ℝ) → (I → ℝ) :=
    fun v p => v (p : Fin k × ℝ).1 (e p)
  have hre : Measurable reorder := measurable_pi_iff.2 fun p =>
    (measurable_pi_apply (e p)).comp (measurable_pi_apply (p : Fin k × ℝ).1)
  have hset : Φ ⁻¹' cylinder I S = tupleEval y ⁻¹' (reorder ⁻¹' S) := by
    ext R
    change (fun p : I => R (p : Fin k × ℝ).1 (p : Fin k × ℝ).2) ∈ S ↔
      (fun p : I => R (p : Fin k × ℝ).1 (y (e p))) ∈ S
    simp only [y, Equiv.symm_apply_apply]
  rw [hset, ← Measure.map_apply (measurable_tupleEval y) (hre hS),
    ← Measure.map_apply (measurable_tupleEval y) (hre hS), h]

end KPZIdentification.StationaryHorizon
