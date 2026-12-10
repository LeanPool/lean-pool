/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
public import LeanPool.TopologyByExample.Theorems.Disconnectedness

/-!
# Scatteredness obstructs arcs

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

/-- An arc-connected scattered space has at most one point. -/
theorem subsingleton_of_arcConnectedSpace_of_scatteredSpace
    {X : Type*} [TopologicalSpace X] [ArcConnectedSpace X] [ScatteredSpace X] :
    Subsingleton X := by
  refine ⟨fun x y ↦ ?_⟩
  by_contra hxy
  obtain ⟨p, hp⟩ := ArcConnectedSpace.exists_injective_path x y hxy
  let : ScatteredSpace unitInterval := ScatteredSpace.of_injective hp p.continuous
  have : Subsingleton unitInterval := subsingleton_of_preconnected_totallyDisconnected
  exact zero_ne_one (Subsingleton.elim (0 : unitInterval) 1)

/-- A locally arc-connected scattered space is discrete. -/
theorem discreteTopology_of_locallyArcConnectedSpace_of_scatteredSpace
    {X : Type*} [TopologicalSpace X] [LocallyArcConnectedSpace X] [ScatteredSpace X] :
    DiscreteTopology X := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨V, hVo, hxV, _, hV⟩ :=
    LocallyArcConnectedSpace.exists_open x univ isOpen_univ (mem_univ x)
  let := hV
  let : ScatteredSpace V :=
    ScatteredSpace.of_injective Subtype.val_injective continuous_subtype_val
  let := subsingleton_of_arcConnectedSpace_of_scatteredSpace (X := V)
  have he : V = {x} := by
    ext y
    constructor
    · intro hy
      exact congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : V) ⟨x, hxV⟩)
    · rintro rfl
      exact hxV
  rwa [he] at hVo

end TopologyByExample
