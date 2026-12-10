/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.ErdosNonSigmaCompact
public import LeanPool.TopologyByExample.Spaces.ErdosDimension
public import LeanPool.TopologyByExample.Spaces.ErdosClosure
public import LeanPool.TopologyByExample.Spaces.ErdosSquare
public import LeanPool.TopologyByExample.Spaces.CompleteErdosTruncation
public import LeanPool.TopologyByExample.Theorems.CardinalityBounds
public import Mathlib.Topology.MetricSpace.Perfect

/-!
# The property profile of complete Erdős space

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section
open Set Cardinal Topology TopologicalSpace

namespace TopologyByExample.CompleteErdos

/-- The coordinate map into the product of the coordinate alphabet. -/
def coordinateMap (x : CompleteErdos) : ℕ → coordinates := fun i ↦ ⟨x.val i, x.property i⟩

/-- The coordinate map is continuous, though it does not induce the norm topology. -/
theorem continuous_coordinateMap : Continuous coordinateMap :=
  continuous_pi fun i ↦ (continuous_coordinate i).subtype_mk _

/-- The coordinate map is injective. -/
theorem coordinateMap_injective : Function.Injective coordinateMap := by
  intro x y h
  apply Subtype.ext
  apply lp.ext
  funext i
  exact congrArg Subtype.val (congrFun h i)

instance : TotallySeparatedSpace CompleteErdos := by
  have : ZeroDimensionalSpace coordinates := countable_coordinates.zeroDimensionalSpace
  exact totallySeparatedSpace_of_injective continuous_coordinateMap coordinateMap_injective

/-- Complete Erdős space has cardinality continuum. -/
theorem cardinal_mk : #CompleteErdos = 𝔠 := by
  apply le_antisymm cardinal_mk_le_continuum_of_secondCountable_t0
  obtain ⟨f, _, _, hf⟩ := (PerfectSpace.univ_perfect (α := CompleteErdos)).exists_nat_bool_injection
    (show (univ : Set CompleteErdos).Nonempty from Set.univ_nonempty)
  have h := Cardinal.mk_le_of_injective hf
  simpa [Cardinal.mk_arrow] using h

/-- Complete Erdős space has no isolated points. -/
theorem not_hasIsolatedPoint : ¬HasIsolatedPoint CompleteErdos := by
  intro h
  obtain ⟨x, hx⟩ := h.exists_isOpen_singleton
  exact not_isOpen_singleton x hx

end TopologyByExample.CompleteErdos
