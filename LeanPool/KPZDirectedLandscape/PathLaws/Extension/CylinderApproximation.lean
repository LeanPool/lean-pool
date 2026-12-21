/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.MetricSpace.Polish

/-! # Cylinder approximation -/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace PathLaws

/-- In the compact-cylinder proof of Tao Notes 2, Theorem 10, every measurable
cylinder contains a compact-base cylinder with arbitrarily small content error. -/
theorem exists_compact_cylinder_content_approx
    {ι : Type*} {α : ι → Type*} [∀ i, TopologicalSpace (α i)]
    [∀ i, PolishSpace (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, BorelSpace (α i)]
    {P : ∀ F : Finset ι, Measure (∀ i : F, α i)}
    [∀ F, IsProbabilityMeasure (P F)] (hP : IsProjectiveMeasureFamily P)
    {E : Set (∀ i, α i)} (hE : E ∈ measurableCylinders α)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ (F : Finset ι) (K : Set (∀ i : F, α i)),
      IsCompact K ∧ cylinder F K ⊆ E ∧
      E \ cylinder F K ∈ measurableCylinders α ∧
      projectiveFamilyContent hP (E \ cylinder F K) < ε := by
  -- Work on the finite support of the measurable cylinder.
  obtain ⟨F, S, hS, rfl⟩ := (mem_measurableCylinders E).mp hE
  -- Inner regularity approximates the finite-dimensional base from within.
  obtain ⟨K, hKS, hK, herror⟩ :=
    hS.exists_isCompact_sdiff_lt (measure_ne_top (P F) S) hε.ne'
  have hdiff : MeasurableSet (S \ K) := hS.diff hK.isClosed.measurableSet
  refine ⟨F, K, hK, preimage_mono hKS, ?_, ?_⟩
  -- The error is a cylinder over the difference on the same support.
  · rw [sdiff_cylinder_same]
    exact cylinder_mem_measurableCylinders F (S \ K) hdiff
  · rw [sdiff_cylinder_same, projectiveFamilyContent_cylinder hP hdiff]
    exact herror

end PathLaws
