/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.ArclessDecomposableContinuum
public import LeanPool.TopologyByExample.Theorems.HahnMazurkiewicz

/-!
# Properties of the arcless hereditarily decomposable continuum

The actual compact metric inverse limit contains no arc, is decomposable,
and is neither locally connected nor biconnected. These results complete
the basic topological profile of the constructed representative.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.SineInsertionConstruction

/-- The constructed continuum is second countable. -/
theorem secondCountableTopology : SecondCountableTopology Space := by
  let := metrizableSpaceMetric Space
  infer_instance

/-- No continuous map of an interval into the construction is injective. -/
theorem no_arc : ¬∃ f : C(unitInterval, Space), Function.Injective f := by
  let : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
  rintro ⟨f, hf⟩
  exact zero_ne_one (hf (eq_of_joined ((PathConnectedSpace.joined 0 1).map f.continuous)))

/-- The constructed nondegenerate continuum is not indecomposable. -/
theorem not_indecomposable : ¬IndecomposableSpace Space := by
  intro hI
  let f : Space → (univ : Set Space) := fun x ↦ ⟨x, mem_univ x⟩
  have hf : Continuous f := continuous_id.subtype_mk _
  have hfs : Function.Surjective f := fun y ↦ ⟨y.val, rfl⟩
  have hfm : HasConnectedFibers f := by
    intro y
    have he : f ⁻¹' {y} = {y.val} := by
      ext z
      simp [f, Subtype.ext_iff]
    rw [he]
    exact isPreconnected_singleton
  have hsub := hereditarilyDecomposableSpace univ isCompact_univ isPreconnected_univ
    (hI.of_surjective_monotone hf hfs hfm)
  exact not_subsingleton Space ⟨fun x y ↦ hsub (mem_univ x) (mem_univ y)⟩

/-- There is an actual cover by two proper subcontinua. -/
theorem exists_decomposition : ∃ A B : Set Space,
    IsCompact A ∧ IsPreconnected A ∧ IsCompact B ∧ IsPreconnected B ∧
      A ∪ B = univ ∧ A ≠ univ ∧ B ≠ univ := by
  have h := not_indecomposable
  unfold IndecomposableSpace at h
  push Not at h
  exact h

/-- The nondegenerate arcless continuum is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace Space := by
  intro h
  let := metrizableSpaceMetric Space
  let : LocallyConnectedSpace Space := h
  let : LocallyPathConnectedSpace Space := LocallyConnectedPaths.locallyPathConnectedSpace
  let : PathConnectedSpace Space := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Space
  exact hxy (eq_of_joined (PathConnectedSpace.joined x y))

/-- Every nondegenerate compact metric continuum fails biconnectedness. -/
theorem not_biconnected : ¬BiconnectedSpace Space := by
  let := metrizableSpaceMetric Space
  exact not_biconnected_of_compact_metric

end TopologyByExample.SineInsertionConstruction
