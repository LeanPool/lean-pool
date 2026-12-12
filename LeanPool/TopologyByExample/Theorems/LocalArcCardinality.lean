/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ArcConnectedExamples
public import LeanPool.TopologyByExample.Theorems.ChartCardinality

/-!
# Cardinality obstruction to local arc connectedness

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Topology
namespace TopologyByExample

/-- An arc-connected set in a space smaller than continuum has at most one point. -/
theorem subsingleton_of_arcConnectedSpace_of_cardinalityLessThanContinuum
    {X : Type*} [TopologicalSpace X] [ArcConnectedSpace X]
    (h : CardinalityLessThanContinuum X) : Subsingleton X := by
  refine ⟨fun x y => ?_⟩
  by_contra hxy
  obtain ⟨p, hp⟩ := ArcConnectedSpace.exists_injective_path x y hxy
  have hc := Cardinal.lift_mk_le_lift_mk_of_injective hp
  rw [Cardinal.mk_unitInterval, Cardinal.lift_continuum, Cardinal.lift_uzero] at hc
  exact (not_le_of_gt h) hc

/-- A locally arc-connected space smaller than continuum is discrete. -/
theorem discreteTopology_of_locallyArcConnectedSpace_of_cardinalityLessThanContinuum
    {X : Type*} [TopologicalSpace X] [LocallyArcConnectedSpace X]
    (h : CardinalityLessThanContinuum X) : DiscreteTopology X := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨V, hVo, hxV, _, hV⟩ :=
    LocallyArcConnectedSpace.exists_open x univ isOpen_univ (mem_univ x)
  let := hV
  have hs : CardinalityLessThanContinuum V := (Cardinal.mk_set_le V).trans_lt h
  let := subsingleton_of_arcConnectedSpace_of_cardinalityLessThanContinuum hs
  have he : V = {x} := by
    ext y
    constructor
    · intro hy
      exact congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : V) ⟨x, hxV⟩)
    · rintro rfl
      exact hxV
  rwa [he] at hVo

end TopologyByExample
